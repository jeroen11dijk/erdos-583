//! Path decompositions for Erdős #583 (Gallai's conjecture), fast version of gallai.py.
//!
//!   geng -cq 9 | gallai verify     # stronger form: floor(n/2) paths unless odd semi-clique
//!   geng -cq 7 | gallai exact      # exact path number of every graph
//!
//! Same search as gallai.py (counting lower bounds, branch on paths that start at a vertex
//! where some path must end, memo of failed edge sets), plus:
//!   - the degree bound p >= ceil(deg(v)/2) in the lower bound,
//!   - the end-capacity rule (see `end_capacity`): low-degree vertices in dense graphs are
//!     forced path ends ("end stations"),
//!   - edge sets as 256-bit masks (n <= 22), paths stored as edge masks,
//!   - paths generated lazily (memory O(n)), randomized restarts with a doubling node budget.
//! Every decomposition is rechecked by `check`, which shares no code with the search.

use std::collections::HashMap;
use std::io::{self, BufRead, BufWriter, Write};
use std::ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign, Not};

/// Words per edge mask: 64·W edges. W = 4 covers K22 (231 edges).
/// The `wide` feature (separate build, for large-graph probes) allows 5,120 edges and
/// up to 128 vertices; it is slower per node.
#[cfg(not(feature = "wide"))]
const W: usize = 4;
#[cfg(feature = "wide")]
const W: usize = 80;
/// Vertex sets.
#[cfg(not(feature = "wide"))]
type VSet = u64;
#[cfg(feature = "wide")]
type VSet = u128;
/// Most vertices a graph can have.
const VMAX: usize = VSet::BITS as usize;
/// Clear the failed-subproblem memo above this many entries (each key is 8·W bytes).
const MEMO_MAX: usize = if W > 4 { 50_000 } else { 1_000_000 };

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Mask([u64; W]);

impl Mask {
    const ZERO: Mask = Mask([0; W]);
    fn bit(e: usize) -> Mask {
        let mut b = Mask::ZERO;
        b.0[e >> 6] = 1 << (e & 63);
        b
    }
    /// The lowest m bits set.
    fn low(m: usize) -> Mask {
        let mut b = Mask::ZERO;
        for i in 0..W {
            let lo = 64 * i;
            b.0[i] = if m >= lo + 64 { !0 } else if m > lo { (1u64 << (m - lo)) - 1 } else { 0 };
        }
        b
    }
    fn from_vset(x: VSet) -> Mask {
        let mut b = Mask::ZERO;
        #[allow(clippy::unnecessary_cast)]
        let x = x as u128;
        b.0[0] = x as u64;
        if W > 1 {
            b.0[1] = (x >> 64) as u64;
        }
        b
    }
    fn has(&self, e: usize) -> bool {
        self.0[e >> 6] >> (e & 63) & 1 == 1
    }
    fn is_zero(&self) -> bool {
        self.0.iter().all(|&x| x == 0)
    }
    fn count_ones(&self) -> u32 {
        self.0.iter().map(|x| x.count_ones()).sum()
    }
    fn trailing_zeros(&self) -> usize {
        for i in 0..W {
            if self.0[i] != 0 {
                return 64 * i + self.0[i].trailing_zeros() as usize;
            }
        }
        64 * W
    }
}

impl BitAnd for Mask {
    type Output = Mask;
    fn bitand(self, o: Mask) -> Mask {
        let mut r = self;
        r &= o;
        r
    }
}
impl BitOr for Mask {
    type Output = Mask;
    fn bitor(self, o: Mask) -> Mask {
        let mut r = self;
        r |= o;
        r
    }
}
impl BitAndAssign for Mask {
    fn bitand_assign(&mut self, o: Mask) {
        for i in 0..W {
            self.0[i] &= o.0[i];
        }
    }
}
impl BitOrAssign for Mask {
    fn bitor_assign(&mut self, o: Mask) {
        for i in 0..W {
            self.0[i] |= o.0[i];
        }
    }
}
impl Not for Mask {
    type Output = Mask;
    fn not(self) -> Mask {
        let mut r = self;
        for x in r.0.iter_mut() {
            *x = !*x;
        }
        r
    }
}

struct Graph {
    n: usize,
    m: usize,
    ea: Vec<usize>,
    eb: Vec<usize>,
    inc: Vec<Vec<(usize, usize)>>, // vertex -> (edge, neighbour)
    vmask: Vec<Mask>,              // vertex -> edges at that vertex
}

fn parse_g6(s: &str) -> (usize, Vec<(usize, usize)>) {
    let b = s.trim().as_bytes();
    // n < 63: one byte; 63 <= n <= 258047: '~' then 3 bytes of 6 bits
    let (n, start) = if b[0] == b'~' {
        let n = ((b[1] - 63) as usize) << 12 | ((b[2] - 63) as usize) << 6 | (b[3] - 63) as usize;
        (n, 4)
    } else {
        ((b[0] - 63) as usize, 1)
    };
    let mut bits = Vec::with_capacity(6 * b.len());
    for &ch in &b[start..] {
        let v = ch - 63;
        for k in (0..6).rev() {
            bits.push((v >> k) & 1);
        }
    }
    let mut edges = Vec::new();
    let mut k = 0;
    for j in 1..n {
        for i in 0..j {
            if bits[k] == 1 {
                edges.push((i, j));
            }
            k += 1;
        }
    }
    (n, edges)
}

fn to_g6(n: usize, edges: &[(usize, usize)]) -> String {
    let mut bits = vec![0u8; n * (n - 1) / 2];
    for &(a, b) in edges {
        let (i, j) = if a < b { (a, b) } else { (b, a) };
        bits[j * (j - 1) / 2 + i] = 1;
    }
    let mut s = String::with_capacity(1 + bits.len() / 6 + 1);
    s.push((n as u8 + 63) as char);
    for chunk in bits.chunks(6) {
        let mut v = 0u8;
        for k in 0..6 {
            v = (v << 1) | chunk.get(k).copied().unwrap_or(0);
        }
        s.push((v + 63) as char);
    }
    s
}

/// Eulerian graphs on n+1 vertices from all graphs H on n vertices: add a vertex v joined to
/// every odd vertex of H. Every connected Eulerian G arises this way (H = G - v, for any v).
/// To cut duplicates, keep G only if v has maximum degree in G; some duplicates remain when G
/// has several non-equivalent max-degree vertices. Keeps only connected G.
/// Prints graph6 of each G; a histogram by max degree goes to stderr.
fn euler_mode() {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = BufWriter::new(stdout.lock());
    let mut hist: HashMap<usize, u64> = HashMap::new();
    let (mut seen, mut kept) = (0u64, 0u64);
    for line in stdin.lock().lines() {
        let line = line.unwrap();
        if line.trim().is_empty() {
            continue;
        }
        seen += 1;
        let (n, mut edges) = parse_g6(&line);
        let mut deg = vec![0usize; n];
        for &(a, b) in &edges {
            deg[a] += 1;
            deg[b] += 1;
        }
        let odd: Vec<usize> = (0..n).filter(|&u| deg[u] % 2 == 1).collect();
        if odd.is_empty() {
            continue;
        }
        // degrees in G: odd vertices of H gain the edge to v
        let maxh = (0..n).map(|u| deg[u] + deg[u] % 2).max().unwrap();
        if odd.len() < maxh {
            continue;
        }
        // connected iff every component of H contains an odd vertex
        let mut parent: Vec<usize> = (0..n).collect();
        fn find(p: &mut Vec<usize>, x: usize) -> usize {
            let mut r = x;
            while p[r] != r {
                r = p[r];
            }
            let mut y = x;
            while p[y] != r {
                let nx = p[y];
                p[y] = r;
                y = nx;
            }
            r
        }
        for &(a, b) in &edges {
            let (ra, rb) = (find(&mut parent, a), find(&mut parent, b));
            parent[ra] = rb;
        }
        let mut has_odd = vec![false; n];
        for &u in &odd {
            let r = find(&mut parent, u);
            has_odd[r] = true;
        }
        if (0..n).any(|u| find(&mut parent, u) == u && !has_odd[u]) {
            continue;
        }
        for &u in &odd {
            edges.push((u, n));
        }
        kept += 1;
        *hist.entry(odd.len()).or_insert(0) += 1;
        writeln!(out, "{}", to_g6(n + 1, &edges)).unwrap();
    }
    out.flush().unwrap();
    let mut keys: Vec<_> = hist.keys().copied().collect();
    keys.sort();
    for k in keys {
        eprintln!("EULER_HIST\tmaxdeg={k}\t{}", hist[&k]);
    }
    eprintln!("EULER_SUMMARY\tinput={seen}\tkept={kept}");
}

/// Large-graph probe. Input lines: graph6 [TAB label]. For each graph, look for a split into
/// at most floor(n/2) paths (ceil for odd semi-cliques): random greedy first (--greedy tries),
/// then exhaustive search capped at --cap nodes. Also tries greedy at the counting bound.
/// Output: PROBE label n m odd lb k status paths nodes ms best ms_total
///   best: fewest paths greedy then managed (an upper bound on the path number)
///   status: greedy | search | IMPOSSIBLE (search proved no split within k) | GAVEUP (cap hit)
fn probe_mode() {
    let args: Vec<String> = std::env::args().collect();
    let num = |flag: &str, def: u64| -> u64 {
        args.iter().position(|a| a == flag).map(|i| args[i + 1].parse().expect("number")).unwrap_or(def)
    };
    let tries = num("--greedy", 200) as u32;
    let cap = num("--cap", 20_000_000);
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = BufWriter::new(stdout.lock());
    for (idx, line) in stdin.lock().lines().enumerate() {
        let line = line.unwrap();
        if line.trim().is_empty() {
            continue;
        }
        let mut parts = line.splitn(2, '\t');
        let g6 = parts.next().unwrap().trim();
        let label = parts.next().unwrap_or(g6).trim().to_string();
        let (n, edges) = parse_g6(g6);
        let g = Graph::new(n, &edges);
        let sc = is_odd_semi_clique(n, edges.len());
        let k = if sc { (n + 1) / 2 } else { n / 2 } as u32;
        let lb = g.lower_bound(g.full());
        let odd = (0..n).filter(|&v| g.deg(v, g.full()) & 1 == 1).count();
        let t0 = std::time::Instant::now();
        let mut s = Search::new(&g, 0x9e3779b97f4a7c15 ^ (idx as u64 + 1).wrapping_mul(0xbf58476d1ce4e5b9));
        let (status, res, nodes) = match s.greedy(k, tries) {
            Some(d) => ("greedy", Some(d), 0),
            None => match s.solve_capped(k, cap) {
                (Some(Some(d)), used, _) => ("search", Some(d), used),
                (Some(None), used, _) => ("IMPOSSIBLE", None, used),
                (None, used, _) => ("GAVEUP", None, used),
            },
        };
        let ms = t0.elapsed().as_millis();
        let mut npaths = 0;
        if let Some(d) = &res {
            let paths: Vec<Vec<usize>> = d.iter().map(|&m| g.walk(m)).collect();
            assert!(check(n, &edges, &paths, k as usize), "certificate failed for {label}");
            npaths = d.len();
        }
        // push the number of paths down with greedy alone (cheap, one-sided: "best" is an
        // upper bound on the path number; best == lb means counting was exact)
        let mut best = npaths as u32;
        while best > lb.max(1) {
            match s.greedy(best - 1, tries) {
                Some(d) => {
                    let paths: Vec<Vec<usize>> = d.iter().map(|&m| g.walk(m)).collect();
                    assert!(check(n, &edges, &paths, d.len()), "certificate failed for {label}");
                    best = d.len() as u32;
                }
                None => break,
            }
        }
        let ms_total = t0.elapsed().as_millis();
        writeln!(
            out,
            "PROBE\t{label}\t{n}\t{}\t{odd}\t{lb}\t{k}\t{status}\t{npaths}\t{nodes}\t{ms}\t{best}\t{ms_total}",
            edges.len()
        )
        .unwrap();
        out.flush().unwrap();
    }
}

/// Near-cliques K_{2k+1} minus a set F of k edges (zero spare: k paths of 2k edges each, so
/// every path is Hamiltonian). Input lines: graph6 [TAB label]. Method: take Walecki's
/// decomposition of K_{2k+1} into k Hamiltonian cycles and search (local search with random
/// restarts) for a vertex relabelling sigma under which every cycle contains exactly one edge
/// of F; deleting that edge from each cycle leaves k edge-disjoint Hamiltonian paths of G.
/// The result is rechecked by `check` (which knows nothing about cycles).
/// Output: HAMPATH label n m k status paths restarts moves ms
///   status: found | NOTNEARCLIQUE (input is not K_{2k+1} minus k edges) | NOTFOUND (gave up)
fn hampath_mode() {
    let args: Vec<String> = std::env::args().collect();
    let num = |flag: &str, def: u64| -> u64 {
        args.iter().position(|a| a == flag).map(|i| args[i + 1].parse().expect("number")).unwrap_or(def)
    };
    let max_restarts = num("--restarts", 10_000);
    let max_moves = num("--moves", 200_000);
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = BufWriter::new(stdout.lock());
    for (idx, line) in stdin.lock().lines().enumerate() {
        let line = line.unwrap();
        if line.trim().is_empty() {
            continue;
        }
        let mut parts = line.splitn(2, '\t');
        let g6 = parts.next().unwrap().trim();
        let label = parts.next().unwrap_or(g6).trim().to_string();
        let (n, edges) = parse_g6(g6);
        let t0 = std::time::Instant::now();
        let k = n / 2;
        let mut adj = vec![vec![false; n]; n];
        for &(a, b) in &edges {
            adj[a][b] = true;
            adj[b][a] = true;
        }
        let f: Vec<(usize, usize)> =
            (0..n).flat_map(|i| (i + 1..n).map(move |j| (i, j))).filter(|&(i, j)| !adj[i][j]).collect();
        if n % 2 == 0 || n < 3 || f.len() != k {
            writeln!(out, "HAMPATH\t{label}\t{n}\t{}\t{k}\tNOTNEARCLIQUE\t0\t0\t0\t0", edges.len()).unwrap();
            continue;
        }
        // Walecki: labels 0..2k-1 on a circle plus infinity = 2k. Cycle i:
        // inf, i, i+1, i-1, i+2, i-2, ..., i+k (mod 2k), inf.
        let m2 = 2 * k;
        let cycles: Vec<Vec<usize>> = (0..k)
            .map(|i| {
                let mut c = vec![m2, i];
                for t in 1..=k {
                    c.push((i + t) % m2);
                    if t < k {
                        c.push((i + m2 - t) % m2);
                    }
                }
                c
            })
            .collect();
        let mut cyc_of = vec![vec![usize::MAX; n]; n];
        for (ci, c) in cycles.iter().enumerate() {
            assert_eq!(c.len(), n);
            for t in 0..n {
                let (a, b) = (c[t], c[(t + 1) % n]);
                assert_eq!(cyc_of[a][b], usize::MAX, "Walecki cycles overlap");
                cyc_of[a][b] = ci;
                cyc_of[b][a] = ci;
            }
        }
        // local search over sigma (graph vertex -> Walecki label); cost = sum over cycles of
        // cnt^2, minimum k exactly when every cycle holds one F edge.
        let mut rng: u64 = 0x9e3779b97f4a7c15 ^ (idx as u64 + 1).wrapping_mul(0xbf58476d1ce4e5b9) | 1;
        let mut rand = move || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };
        let fv: Vec<usize> = {
            let mut v: Vec<usize> = f.iter().flat_map(|&(a, b)| [a, b]).collect();
            v.sort();
            v.dedup();
            v
        };
        let cost = |s: &[usize]| -> u64 {
            let mut cnt = vec![0u64; k];
            for &(a, b) in &f {
                cnt[cyc_of[s[a]][s[b]]] += 1;
            }
            cnt.iter().map(|c| c * c).sum()
        };
        let mut found: Option<Vec<usize>> = None;
        let (mut restarts, mut moves) = (0u64, 0u64);
        'outer: while restarts < max_restarts {
            restarts += 1;
            let mut s: Vec<usize> = (0..n).collect();
            for i in (1..n).rev() {
                let j = (rand() % (i as u64 + 1)) as usize;
                s.swap(i, j);
            }
            let mut c = cost(&s);
            let mut stall = 0u64;
            for _ in 0..max_moves {
                if c == k as u64 {
                    found = Some(s);
                    break 'outer;
                }
                moves += 1;
                // swap the labels of an F-vertex and any vertex
                let a = fv[(rand() % fv.len() as u64) as usize];
                let b = (rand() % n as u64) as usize;
                if a == b {
                    continue;
                }
                s.swap(a, b);
                let c2 = cost(&s);
                // accept improvements, sideways moves, and rare uphill moves
                if c2 <= c || rand() % 1000 < 5 {
                    if c2 < c {
                        stall = 0;
                    } else {
                        stall += 1;
                    }
                    c = c2;
                } else {
                    s.swap(a, b);
                    stall += 1;
                }
                if stall > 20_000 {
                    break;
                }
            }
        }
        let ms_search = t0.elapsed().as_millis();
        let (status, npaths) = match &found {
            Some(s) => {
                let mut inv = vec![0usize; n];
                for v in 0..n {
                    inv[s[v]] = v;
                }
                let mut paths: Vec<Vec<usize>> = Vec::new();
                for c in &cycles {
                    let gc: Vec<usize> = c.iter().map(|&l| inv[l]).collect();
                    // the single missing edge: cut the cycle there
                    let t = (0..n).find(|&t| !adj[gc[t]][gc[(t + 1) % n]]).unwrap();
                    paths.push((0..n).map(|i| gc[(t + 1 + i) % n]).collect());
                }
                assert!(check(n, &edges, &paths, k), "certificate failed for {label}");
                if args.iter().any(|a| a == "--print") {
                    for p in &paths {
                        let ps: Vec<String> = p.iter().map(|v| v.to_string()).collect();
                        writeln!(out, "PATH\t{label}\t{}", ps.join(" ")).unwrap();
                    }
                }
                ("found", paths.len())
            }
            None => ("NOTFOUND", 0),
        };
        writeln!(
            out,
            "HAMPATH\t{label}\t{n}\t{}\t{k}\t{status}\t{npaths}\t{restarts}\t{moves}\t{ms_search}",
            edges.len()
        )
        .unwrap();
        out.flush().unwrap();
    }
}

impl Graph {
    fn new(n: usize, edges: &[(usize, usize)]) -> Graph {
        assert!(edges.len() <= 64 * W, "more than {} edges needs a wider mask (raise W)", 64 * W);
        assert!(n <= VSet::BITS as usize, "too many vertices for VSet (use the `wide` build)");
        let mut inc = vec![Vec::new(); n];
        let mut vmask = vec![Mask::ZERO; n];
        for (i, &(a, b)) in edges.iter().enumerate() {
            inc[a].push((i, b));
            inc[b].push((i, a));
            vmask[a] |= Mask::bit(i);
            vmask[b] |= Mask::bit(i);
        }
        Graph {
            n,
            m: edges.len(),
            ea: edges.iter().map(|e| e.0).collect(),
            eb: edges.iter().map(|e| e.1).collect(),
            inc,
            vmask,
        }
    }

    fn full(&self) -> Mask {
        Mask::low(self.m)
    }

    fn deg(&self, v: usize, mask: Mask) -> u32 {
        (mask & self.vmask[v]).count_ones()
    }

    /// Paths needed for the edges in `mask`, per connected component:
    /// max(1, odd/2, ceil(edges/(verts-1)), ceil(maxdeg/2)). This is the "counting bound"
    /// that the records and the beats-counting lists refer to; the end-capacity rule is
    /// used only inside the search.
    fn lower_bound(&self, mask: Mask) -> u32 {
        let n = self.n;
        let mut parent = [0usize; VMAX];
        for v in 0..n {
            parent[v] = v;
        }
        fn find(p: &mut [usize; VMAX], mut x: usize) -> usize {
            while p[x] != x {
                p[x] = p[p[x]];
                x = p[x];
            }
            x
        }
        let mut mm = mask;
        while !mm.is_zero() {
            let e = mm.trailing_zeros();
            mm &= !Mask::bit(e);
            let (ra, rb) = (find(&mut parent, self.ea[e]), find(&mut parent, self.eb[e]));
            if ra != rb {
                parent[ra] = rb;
            }
        }
        let mut verts = [0u32; VMAX];
        let mut dsum = [0u32; VMAX];
        let mut odd = [0u32; VMAX];
        let mut maxd = [0u32; VMAX];
        for v in 0..n {
            let d = self.deg(v, mask);
            if d > 0 {
                let r = find(&mut parent, v);
                verts[r] += 1;
                dsum[r] += d;
                odd[r] += d & 1;
                maxd[r] = maxd[r].max(d);
            }
        }
        let mut total = 0;
        for r in 0..n {
            if verts[r] > 0 {
                let e = dsum[r] / 2;
                let b = 1u32
                    .max(odd[r] / 2)
                    .max((e + verts[r] - 2) / (verts[r] - 1))
                    .max((maxd[r] + 1) / 2);
                total += b;
            }
        }
        total
    }

    /// End-capacity rule for exactly j paths. A path visits a vertex at most once, so a vertex
    /// of degree d with e path ends on it lies on (d + e)/2 <= j paths: e <= cap = min(d, 2j - d)
    /// (cap has the parity of d, as e must). The 2j ends must fit: sum of caps >= 2j.
    /// Returns the spare end capacity (sum of caps - 2j), or None if j paths cannot work.
    /// With spare s, every vertex needs at least cap - s ends: if that is positive the vertex
    /// is a forced path end even when its degree is even (an "end station").
    fn end_capacity(&self, mask: Mask, j: u32) -> Option<u32> {
        let (mut sum, mut odd) = (0u32, 0u32);
        for v in 0..self.n {
            let d = self.deg(v, mask);
            if d > 2 * j {
                return None;
            }
            sum += d.min(2 * j - d);
            odd += d & 1;
        }
        if odd > 2 * j || sum < 2 * j {
            None
        } else {
            Some(sum - 2 * j)
        }
    }

    /// Turn a path given as an edge mask back into its vertex sequence.
    fn walk(&self, path: Mask) -> Vec<usize> {
        let start = (0..self.n).find(|&v| self.deg(v, path) == 1).expect("path has an end");
        let mut seq = vec![start];
        let mut left = path;
        let mut cur = start;
        while !left.is_zero() {
            let (e, w) = *self.inc[cur].iter().find(|&&(e, _)| left.has(e)).unwrap();
            left &= !Mask::bit(e);
            seq.push(w);
            cur = w;
        }
        seq
    }
}

enum R {
    Found(Vec<Mask>),
    Fail,
    Abort,
}

struct Search<'a> {
    g: &'a Graph,
    failed: HashMap<Mask, u32>, // edge set -> largest k shown impossible
    nodes: u64,
    budget: u64,
    rng: u64,
}

impl<'a> Search<'a> {
    fn new(g: &'a Graph, seed: u64) -> Self {
        Search { g, failed: HashMap::new(), nodes: 0, budget: u64::MAX, rng: seed | 1 }
    }

    fn rand(&mut self) -> u64 {
        self.rng ^= self.rng << 13;
        self.rng ^= self.rng >> 7;
        self.rng ^= self.rng << 17;
        self.rng
    }

    /// At most k paths covering exactly `mask`. Abort means the node budget ran out:
    /// nothing is learned, and failures below an abort are not memoized.
    fn search(&mut self, mask: Mask, k: u32) -> R {
        if mask.is_zero() {
            return R::Found(Vec::new());
        }
        if k == 0 {
            return R::Fail;
        }
        self.nodes += 1;
        if self.nodes > self.budget {
            return R::Abort;
        }
        let lb = self.g.lower_bound(mask);
        if lb > k || self.failed.get(&mask).map_or(false, |&f| f >= k) {
            return R::Fail;
        }
        let g = self.g;
        // fewest paths the end-capacity rule allows
        let Some(jmin) = (lb..=k).find(|&j| g.end_capacity(mask, j).is_some()) else {
            return R::Fail;
        };
        // The other k-1 paths hold at most (k-1)(n-1) edges, so this path needs the rest.
        let minlen = (mask.count_ones() as i64 - (k as i64 - 1) * (g.n as i64 - 1)).max(1) as u32;
        // A vertex where some path must end: odd degree, or (when exactly k paths are needed)
        // an end station whose capacity exceeds the spare. Take the smallest degree.
        let spare = if jmin == k { g.end_capacity(mask, k) } else { None };
        let forced = (0..g.n)
            .filter(|&v| {
                let d = g.deg(v, mask);
                d & 1 == 1 || spare.map_or(false, |s| d > 0 && d.min(2 * k - d) > s)
            })
            .min_by_key(|&v| g.deg(v, mask));
        // Paths are generated lazily, depth first (longest first along each branch), so
        // memory stays O(n) even in near-complete graphs with millions of paths.
        let r = match forced {
            Some(v) => self.grow(mask, k, minlen, v, Mask::ZERO, 1 << v, None),
            None => {
                // no forced end: take the smallest-degree vertex, its lowest edge
                let v = (0..g.n)
                    .filter(|&v| g.deg(v, mask) > 0)
                    .min_by_key(|&v| g.deg(v, mask))
                    .unwrap();
                let e = (mask & g.vmask[v]).trailing_zeros();
                let (a, b) = (g.ea[e], g.eb[e]);
                self.grow(mask, k, minlen, b, Mask::bit(e), (1 as VSet) << a | (1 as VSet) << b, Some(a))
            }
        };
        match r {
            R::Fail => {}
            other => return other,
        }
        if self.failed.len() > MEMO_MAX {
            // ~100 MB per process; 16 in parallel must stay well under the 16 GB of RAM
            self.failed.clear();
        }
        let f = self.failed.entry(mask).or_insert(0);
        *f = (*f).max(k);
        R::Fail
    }

    /// Try every path that extends `used` at end `u` (and then at end `back`, if given),
    /// deeper extensions first, each followed by a search for the rest with k-1 paths.
    #[allow(clippy::too_many_arguments)]
    fn grow(&mut self, mask: Mask, k: u32, minlen: u32, u: usize, used: Mask, seen: VSet, back: Option<usize>) -> R {
        self.nodes += 1;
        if self.nodes > self.budget {
            return R::Abort;
        }
        let g = self.g;
        let mut cand: Vec<(usize, usize)> = g.inc[u]
            .iter()
            .copied()
            .filter(|&(e, w)| mask.has(e) && !used.has(e) && seen >> w & 1 == 0)
            .collect();
        for i in (1..cand.len()).rev() {
            let j = (self.rand() % (i as u64 + 1)) as usize;
            cand.swap(i, j);
        }
        for (e, w) in cand {
            match self.grow(mask, k, minlen, w, used | Mask::bit(e), seen | 1 << w, back) {
                R::Fail => {}
                other => return other,
            }
        }
        if let Some(a) = back {
            return self.grow(mask, k, minlen, a, used, seen, None);
        }
        if used.is_zero() || used.count_ones() < minlen {
            return R::Fail;
        }
        match self.search(mask & !used, k - 1) {
            R::Found(mut rest) => {
                rest.push(used);
                R::Found(rest)
            }
            other => other,
        }
    }

    /// Number of decompositions of `mask` into at most k paths (as unordered sets of paths).
    /// Branches on the path containing one fixed edge, so each decomposition is counted
    /// exactly once. Counts are memoized per (edge set, k); `self.nodes` still counts work.
    fn count(&mut self, mask: Mask, k: u32, memo: &mut HashMap<(Mask, u32), u128>) -> u128 {
        if mask.is_zero() {
            return 1;
        }
        if k == 0 {
            return 0;
        }
        self.nodes += 1;
        let g = self.g;
        let lb = g.lower_bound(mask);
        if lb > k || !(lb..=k).any(|j| g.end_capacity(mask, j).is_some()) {
            return 0;
        }
        if let Some(&c) = memo.get(&(mask, k)) {
            return c;
        }
        let minlen = (mask.count_ones() as i64 - (k as i64 - 1) * (g.n as i64 - 1)).max(1) as u32;
        let v = (0..g.n)
            .filter(|&v| g.deg(v, mask) > 0)
            .min_by_key(|&v| g.deg(v, mask))
            .unwrap();
        let e = (mask & g.vmask[v]).trailing_zeros();
        let (a, b) = (g.ea[e], g.eb[e]);
        let c = self.count_grow(mask, k, minlen, b, Mask::bit(e), (1 as VSet) << a | (1 as VSet) << b, Some(a), memo);
        if memo.len() > 2_000_000 {
            memo.clear(); // bounded memory; only costs time
        }
        memo.insert((mask, k), c);
        c
    }

    #[allow(clippy::too_many_arguments)]
    fn count_grow(
        &mut self,
        mask: Mask,
        k: u32,
        minlen: u32,
        u: usize,
        used: Mask,
        seen: VSet,
        back: Option<usize>,
        memo: &mut HashMap<(Mask, u32), u128>,
    ) -> u128 {
        let g = self.g;
        let mut total = 0u128;
        for &(e, w) in &g.inc[u] {
            if mask.has(e) && !used.has(e) && seen >> w & 1 == 0 {
                total += self.count_grow(mask, k, minlen, w, used | Mask::bit(e), seen | 1 << w, back, memo);
            }
        }
        if let Some(a) = back {
            total += self.count_grow(mask, k, minlen, a, used, seen, None, memo);
        } else if used.count_ones() >= minlen {
            total += self.count(mask & !used, k - 1, memo);
        }
        total
    }

    /// One Knuth probe of the `count` tree: walk down choosing uniformly among the children
    /// and return the product of the branching factors (0 at a dead end). The mean over many
    /// probes is an unbiased estimate of `count(mask, k)`.
    fn probe(&mut self, mask: Mask, k: u32) -> f64 {
        if mask.is_zero() {
            return 1.0;
        }
        if k == 0 {
            return 0.0;
        }
        let g = self.g;
        let lb = g.lower_bound(mask);
        if lb > k || !(lb..=k).any(|j| g.end_capacity(mask, j).is_some()) {
            return 0.0;
        }
        let minlen = (mask.count_ones() as i64 - (k as i64 - 1) * (g.n as i64 - 1)).max(1) as u32;
        let v = (0..g.n)
            .filter(|&v| g.deg(v, mask) > 0)
            .min_by_key(|&v| g.deg(v, mask))
            .unwrap();
        let e = (mask & g.vmask[v]).trailing_zeros();
        let (a, b) = (g.ea[e], g.eb[e]);
        let (mut u, mut used, mut seen, mut back) = (b, Mask::bit(e), (1 as VSet) << a | (1 as VSet) << b, Some(a));
        let mut weight = 1.0;
        loop {
            // children: each extension at u, plus "switch to the other end" or "stop here"
            let ext: Vec<(usize, usize)> = g.inc[u]
                .iter()
                .copied()
                .filter(|&(e, w)| mask.has(e) && !used.has(e) && seen >> w & 1 == 0)
                .collect();
            let can_finish = back.is_some() || used.count_ones() >= minlen;
            let options = ext.len() + can_finish as usize;
            if options == 0 {
                return 0.0;
            }
            weight *= options as f64;
            let i = (self.rand() % options as u64) as usize;
            if i < ext.len() {
                let (e, w) = ext[i];
                used |= Mask::bit(e);
                seen |= 1 << w;
                u = w;
            } else if let Some(a2) = back {
                u = a2;
                back = None;
            } else {
                return weight * self.probe(mask & !used, k - 1);
            }
        }
    }

    /// Cheap randomized construction: grow paths by random walks, extending at both ends,
    /// starting from odd vertices (which must be path ends) when there are any.
    /// Returns a decomposition into at most k paths, or None after `tries` attempts.
    fn greedy(&mut self, k: u32, tries: u32) -> Option<Vec<Mask>> {
        let g = self.g;
        for _ in 0..tries {
            let mut rem = g.full();
            let mut paths = Vec::new();
            while !rem.is_zero() && (paths.len() as u32) < k {
                let odd: VSet = (0..g.n).filter(|&v| g.deg(v, rem) & 1 == 1).fold(0, |a, v| a | 1 << v);
                let pool: VSet = if odd != 0 {
                    odd
                } else {
                    (0..g.n).filter(|&v| g.deg(v, rem) > 0).fold(0, |a, v| a | 1 << v)
                };
                let start = self.pick(Mask::from_vset(pool));
                let mut used = Mask::ZERO;
                let mut seen: VSet = 1 << start;
                let mut ends = [start, start];
                for side in 0..2 {
                    loop {
                        let u = ends[side];
                        // candidate edges: unused, to an unvisited vertex
                        let mut cand = Mask::ZERO;
                        for &(e, w) in &g.inc[u] {
                            if rem.has(e) && !used.has(e) && seen >> w & 1 == 0 {
                                cand |= Mask::bit(e);
                            }
                        }
                        if cand.is_zero() {
                            break;
                        }
                        let e = self.pick(cand);
                        let w = if g.ea[e] == u { g.eb[e] } else { g.ea[e] };
                        used |= Mask::bit(e);
                        seen |= 1 << w;
                        ends[side] = w;
                    }
                    if odd != 0 && side == 0 {
                        break; // started at an odd vertex: keep it as an end
                    }
                }
                if used.is_zero() {
                    break;
                }
                rem &= !used;
                paths.push(used);
            }
            if rem.is_zero() {
                return Some(paths);
            }
        }
        None
    }

    fn pick(&mut self, set: Mask) -> usize {
        let c = set.count_ones() as u64;
        let mut i = self.rand() % c;
        let mut s = set;
        loop {
            let b = s.trailing_zeros();
            if i == 0 {
                return b;
            }
            i -= 1;
            s &= !Mask::bit(b);
        }
    }

    /// Restarts with a doubling budget until the search finishes either way.
    /// Returns the decomposition (or None if impossible) and nodes used.
    fn solve(&mut self, k: u32) -> (Option<Vec<Mask>>, u64, u32) {
        match self.solve_capped(k, u64::MAX) {
            (Some(r), used, restarts) => (r, used, restarts),
            (None, _, _) => unreachable!("uncapped search always finishes"),
        }
    }

    /// Like solve, but gives up after about `cap` nodes in total: outer None = undecided.
    fn solve_capped(&mut self, k: u32, cap: u64) -> (Option<Option<Vec<Mask>>>, u64, u32) {
        let mut budget = 256u64;
        let mut total = 0u64;
        let mut restarts = 0;
        loop {
            if total >= cap {
                return (None, total, restarts);
            }
            self.nodes = 0;
            self.budget = budget;
            let full = self.g.full();
            let r = self.search(full, k);
            total += self.nodes;
            match r {
                R::Found(d) => return (Some(Some(d)), total, restarts),
                R::Fail => return (Some(None), total, restarts),
                R::Abort => {
                    budget = budget.saturating_mul(2);
                    restarts += 1;
                    self.rand();
                }
            }
        }
    }
}

/// Independent check: each piece a path in G, every edge used exactly once, <= limit pieces.
fn check(n: usize, edges: &[(usize, usize)], paths: &[Vec<usize>], limit: usize) -> bool {
    let mut adj = vec![vec![0u8; n]; n];
    for &(a, b) in edges {
        adj[a][b] = 1;
        adj[b][a] = 1;
    }
    let mut used = 0;
    for p in paths {
        if p.len() < 2 {
            return false;
        }
        let mut seen = vec![false; n];
        for &v in p {
            if seen[v] {
                return false;
            }
            seen[v] = true;
        }
        for w in p.windows(2) {
            if adj[w[0]][w[1]] != 1 {
                return false; // not an edge, or already used
            }
            adj[w[0]][w[1]] = 2;
            adj[w[1]][w[0]] = 2;
            used += 1;
        }
    }
    used == edges.len() && paths.len() <= limit
}

fn is_odd_semi_clique(n: usize, m: usize) -> bool {
    n % 2 == 1 && m + (n - 1) / 2 >= n * (n - 1) / 2 + 1
}

fn exact(g: &Graph) -> (u32, Vec<Mask>) {
    let mut s = Search::new(g, 0x9e3779b97f4a7c15);
    let mut k = if g.m == 0 { 0 } else { g.lower_bound(g.full()) };
    loop {
        if let (Some(d), _, _) = s.solve(k) {
            return (k, d);
        }
        k += 1;
    }
}

fn main() {
    let mode = std::env::args().nth(1).unwrap_or_else(|| "verify".into());
    if mode == "euler" {
        euler_mode();
        return;
    }
    if mode == "probe" {
        probe_mode();
        return;
    }
    if mode == "hampath" {
        hampath_mode();
        return;
    }
    let stats = std::env::args().any(|a| a == "--stats");
    // --slow N: log only graphs whose search took at least N nodes
    let args: Vec<String> = std::env::args().collect();
    let slow: u64 = args
        .iter()
        .position(|a| a == "--slow")
        .map(|i| args[i + 1].parse().expect("--slow takes a number"))
        .unwrap_or(0);
    let stdin = io::stdin();
    let out = io::stdout();
    let mut out = BufWriter::new(out.lock());
    let (mut graphs, mut ok, mut semi, mut fails) = (0u64, 0u64, 0u64, 0u64);
    let (mut nodes, mut maxnodes, mut maxg6) = (0u64, 0u64, String::new());
    let mut hist: HashMap<(usize, u32), u64> = HashMap::new();
    let beats_flag = args.iter().any(|a| a == "--beats");
    // --records FILE: 4 bytes per graph, in input (geng) order:
    //   [edges, odd vertices, counting bound, flags]
    //   flags bits 0-2: paths in the decomposition found (not necessarily minimal)
    //         bit 3: beats counting (counting bound is NOT enough; only with --beats)
    //         bit 4: needed the exhaustive fallback   bit 5: odd semi-clique   bit 6: failure
    //         bit 7: beats-counting check undecided (hit --beats-cap; listed as UNDECIDED)
    //   Without bit 3 and with --beats, the exact path number equals the counting bound.
    let mut records = args
        .iter()
        .position(|a| a == "--records")
        .map(|i| BufWriter::new(std::fs::File::create(&args[i + 1]).expect("cannot create records file")));
    let (mut beats, mut greedy_hits, mut undecided) = (0u64, 0u64, 0u64);
    // --beats-cap N: search nodes allowed for one "beats counting" proof (default 200k)
    let beats_cap: u64 = args
        .iter()
        .position(|a| a == "--beats-cap")
        .map(|i| args[i + 1].parse().expect("--beats-cap takes a number"))
        .unwrap_or(200_000);
    for line in stdin.lock().lines() {
        let line = line.unwrap();
        let g6 = line.trim();
        if g6.is_empty() {
            continue;
        }
        let (n, edges) = parse_g6(g6);
        let g = Graph::new(n, &edges);
        graphs += 1;
        if mode == "beats" {
            // graphs whose path number exceeds every counting bound
            let lb = g.lower_bound(g.full());
            let mut s = Search::new(&g, 0x9e3779b97f4a7c15);
            if s.solve(lb).0.is_none() {
                let (p, d) = exact(&g);
                let paths: Vec<Vec<usize>> = d.iter().map(|&m| g.walk(m)).collect();
                assert!(check(n, &edges, &paths, p as usize), "certificate failed for {g6}");
                writeln!(out, "BEATS\t{g6}\tm={}\tlb={lb}\tp={p}\t{paths:?}", edges.len()).unwrap();
                fails += 1;
            } else {
                ok += 1;
            }
            continue;
        }
        if mode == "count" {
            // decompositions into at most floor(n/2) paths (ceil for odd semi-cliques)
            let k = if is_odd_semi_clique(n, edges.len()) { (n + 1) / 2 } else { n / 2 };
            let mut s = Search::new(&g, 1);
            let mut memo = HashMap::new();
            let c = s.count(g.full(), k as u32, &mut memo);
            writeln!(out, "COUNT\t{g6}\t{}\t{k}\t{c}\t{}", edges.len(), s.nodes).unwrap();
            out.flush().unwrap();
            continue;
        }
        if mode == "estimate" {
            // Knuth estimate of `count`; --samples N probes (default 100k)
            let samples: u64 = args
                .iter()
                .position(|a| a == "--samples")
                .map(|i| args[i + 1].parse().expect("--samples takes a number"))
                .unwrap_or(100_000);
            let k = if is_odd_semi_clique(n, edges.len()) { (n + 1) / 2 } else { n / 2 };
            let mut s = Search::new(&g, 0x9e3779b97f4a7c15 ^ graphs);
            let (mut sum, mut sq, mut hits) = (0f64, 0f64, 0u64);
            for _ in 0..samples {
                let x = s.probe(g.full(), k as u32);
                sum += x;
                sq += x * x;
                hits += (x > 0.0) as u64;
            }
            let mean = sum / samples as f64;
            let se = ((sq / samples as f64 - mean * mean).max(0.0) / samples as f64).sqrt();
            writeln!(out, "EST\t{g6}\t{}\t{k}\t{mean:.6e}\t{se:.3e}\t{hits}", edges.len()).unwrap();
            out.flush().unwrap();
            continue;
        }
        if mode == "exact" {
            let (p, d) = exact(&g);
            let paths: Vec<Vec<usize>> = d.iter().map(|&m| g.walk(m)).collect();
            assert!(check(n, &edges, &paths, p as usize), "certificate failed for {g6}");
            *hist.entry((n, p)).or_insert(0) += 1;
            if stats {
                writeln!(out, "{g6}\t{}\t{p}", edges.len()).unwrap();
            }
            continue;
        }
        let sc = is_odd_semi_clique(n, edges.len());
        let limit = if sc { (n + 1) / 2 } else { n / 2 };
        let seed = 0x9e3779b97f4a7c15 ^ (graphs.wrapping_mul(0xbf58476d1ce4e5b9));
        let mut s = Search::new(&g, seed);
        let lb = g.lower_bound(g.full());
        let odd = (0..n).filter(|&v| g.deg(v, g.full()) & 1 == 1).count();
        *hist.entry((edges.len() * 1000 + odd, lb)).or_insert(0) += 1;
        let mut flags: u8 = if sc { 1 << 5 } else { 0 };
        // A decomposition with exactly lb paths settles both questions at once.
        let mut at_lb = s.greedy(lb, 64);
        if beats_flag && at_lb.is_none() {
            // does the counting bound itself suffice? capped exhaustive search decides;
            // past the cap the graph goes on the UNDECIDED list for a separate run
            match s.solve_capped(lb, beats_cap).0 {
                Some(Some(d)) => at_lb = Some(d),
                Some(None) => {
                    beats += 1;
                    flags |= 1 << 3;
                    writeln!(out, "BEATS\t{g6}\t{}\t{lb}", edges.len()).unwrap();
                }
                None => {
                    undecided += 1;
                    flags |= 1 << 7;
                    writeln!(out, "UNDECIDED\t{g6}\t{}\t{lb}", edges.len()).unwrap();
                }
            }
            s.failed.clear();
        }
        let (res, used, restarts) = match at_lb.or_else(|| s.greedy(limit as u32, 64)) {
            Some(d) if d.len() <= limit => {
                greedy_hits += 1;
                (Some(d), 0, 0)
            }
            _ => {
                flags |= 1 << 4;
                let r = s.solve(limit as u32);
                writeln!(out, "FALLBACK\t{g6}\t{}\t{}", edges.len(), r.1).unwrap();
                r
            }
        };
        if let Some(d) = &res {
            flags |= d.len().min(7) as u8;
        } else {
            flags |= 1 << 6;
        }
        if let Some(r) = records.as_mut() {
            r.write_all(&[edges.len() as u8, odd as u8, lb as u8, flags]).unwrap();
        }
        nodes += used;
        if used > maxnodes {
            maxnodes = used;
            maxg6 = g6.to_string();
        }
        if stats && used >= slow {
            writeln!(out, "STAT\t{g6}\t{}\t{used}\t{restarts}", edges.len()).unwrap();
        }
        match res {
            Some(d) => {
                let paths: Vec<Vec<usize>> = d.iter().map(|&m| g.walk(m)).collect();
                if check(n, &edges, &paths, limit) {
                    if sc { semi += 1 } else { ok += 1 }
                } else {
                    fails += 1;
                    writeln!(out, "CERT-FAIL\t{g6}\t{paths:?}").unwrap();
                }
            }
            None => {
                fails += 1;
                let (p, d) = exact(&g);
                let paths: Vec<Vec<usize>> = d.iter().map(|&m| g.walk(m)).collect();
                let kind = if p as usize <= (n + 1) / 2 { "BP-FAIL" } else { "GALLAI-FAIL" };
                writeln!(out, "{kind}\t{g6}\tp={p}\t{paths:?}").unwrap();
            }
        }
    }
    let mut keys: Vec<_> = hist.keys().copied().collect();
    keys.sort();
    for k in keys {
        if mode == "exact" {
            writeln!(out, "HIST\tn={}\tp={}\t{}", k.0, k.1, hist[&k]).unwrap();
        } else {
            // edges, odd vertices, counting bound -> number of graphs
            writeln!(out, "HIST\tm={}\todd={}\tlb={}\t{}", k.0 / 1000, k.0 % 1000, k.1, hist[&k]).unwrap();
        }
    }
    writeln!(
        out,
        "SUMMARY\tgraphs={graphs}\tok={ok}\tsemi={semi}\tfail={fails}\tnodes={nodes}\tmaxnodes={maxnodes}\tmaxg6={maxg6}\tgreedy={greedy_hits}\tbeats={beats}\tundecided={undecided}"
    )
    .unwrap();
}
