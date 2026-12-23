#!/usr/bin/env bash
# The FPGA top (clock divider included) through its JTAG pins. Output stays in build/board
set -euo pipefail
T=$(cd "$(dirname "$0")" && pwd); W=$T/../build/board
"$T/build_sim.sh" board_tb "$W" "$T/../src/top.sv" "$T/board_tb.sv"
timeout 100 "$W/sim" | tee "$W/result"; grep -q '^PASS' "$W/result"
