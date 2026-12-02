#!/bin/sh
# Runs `lean` under an external `time` (/usr/bin/time, or CHISEL_TIME) and writes "<user+sys seconds>" to $LEAN_CPU_FILE, so the benchmark can report the CPU time of the Lean
# child as well as the wall clock (the wall clock moves with the load of the machine, the CPU time much less).
exec "${CHISEL_TIME:-/usr/bin/time}" -p -o "$LEAN_CPU_FILE.raw" "${CHISEL_LEAN_REAL:?set CHISEL_LEAN_REAL to the lean executable}" "$@"
