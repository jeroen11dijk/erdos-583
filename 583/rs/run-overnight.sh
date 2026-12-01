#!/usr/bin/env bash
# Overnight 2026-11-22: all Eulerian graphs on 12 vertices, then as many 13-vertex slices as time
# allows (the systemd unit stops it after 19 h; rerun to resume).
set -euo pipefail
cd "$(dirname "$0")"
./run-euler.sh 12 256
./run-euler.sh 13 4096
