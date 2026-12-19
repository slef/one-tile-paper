#!/usr/bin/env bash
# Run from a Linux session with a systemd user manager and cgroup v2.
# One named scope prevents two copies of this build from overlapping.
set -eu
cd "$(dirname "$0")/.."
exec systemd-run --user --scope --unit=one-tile-proof --quiet \
  --property=MemoryHigh=2560M --property=MemoryMax=3G \
  --property=MemorySwapMax=256M --property=CPUQuota=100% \
  -- env LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0 nice -n 10 bash -eu -c '
    group=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
    test "$(cat "$group/memory.max")" = 3221225472
    test "$(cat "$group/memory.swap.max")" = 268435456
    echo "Verified build limits of 3 GiB of RAM and 256 MiB of swap"
    python3 scripts/straight_source.py
    lake --packages=.lake/straight/packages.json build OneTile.Hardness OneTile.Abstract
    lake --packages=.lake/straight/packages.json env lean AuditHardness.lean
  '
