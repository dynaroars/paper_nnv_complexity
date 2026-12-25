#!/usr/bin/env bash
# Reproducible external kernel verification of all 32 audited theorems using
# lean4export, lean4lean (Lean 4 kernel), and nanoda (Rust kernel).
#
# Usage:
#   cd lean && ./check_external.sh
# Optional: set CACHE_DIR to reuse cloned/built checkers across runs.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CACHE_DIR="${CACHE_DIR:-/tmp/nnv_complexity_ext_checkers}"

LEAN4LEAN_REPO="https://github.com/digama0/lean4lean.git"
LEAN4LEAN_BRANCH="arena-v4.36.0"
LEAN4LEAN_REV="932afa1419f8c9f21717cb01578cdd4d709df6be"
# lean4export v4.36.0-rc1 (df81913eee5519d5a88ae5b0fd701b5298cc29ab) is fetched by lean4lean.

NANODA_REPO="https://github.com/ammkrn/nanoda_lib.git"
NANODA_REV="7aa17cf6d5aca6a298db935f5a317076db2d1e25"

THEOREMS=(
  NNVComplexity.tentSum_le_zero_iff
  NNVComplexity.tent_integer
  NNVComplexity.single_output_collapse
  NNVComplexity.singleNNV_size
  NNVComplexity.singleNNV_iff
  NNVComplexity.reduce3SAT_correct
  NNVComplexity.reduce3SAT_size
  NNVComplexity.reduce3SATSingle_correct
  NNVComplexity.reduce3SATSingle_size
  NNVComplexity.reduceILP_correct
  NNVComplexity.reduceILP_size
  NNVComplexity.reduceILPSingle_correct
  NNVComplexity.reduceILPSingle_size
  NNVComplexity.reduceVC_correct
  NNVComplexity.reduceVC_size
  NNVComplexity.reduceVC_weights_bounded
  NNVComplexity.reduceVCSingle_correct
  NNVComplexity.reduceVCSingle_size
  NNVComplexity.reduceVCSingle_weights_bounded
  NNVComplexity.sat_is_ilp
  NNVComplexity.sat_single_is_ilp
  NNVComplexity.vc_is_ilp
  NNVComplexity.vc_multi_is_ilp
  NNVComplexity.reluplexGadget_journal_iff
  NNVComplexity.reluplex_accepts_every_formula
  NNVComplexity.reluplex2017_unsound
  NNVComplexity.journal_sound
  NNVComplexity.journal_needs_small_eps
  NNVComplexity.ex1_feasible
  NNVComplexity.ex2_feasible
  NNVComplexity.ex3_feasible_k2
  NNVComplexity.ex3_infeasible_k1
)

mkdir -p "$CACHE_DIR"

echo "=== 1. Building NNVComplexity with Lean 4 ==="
cd "$SCRIPT_DIR"
lake build

if [[ ! -x "$CACHE_DIR/lean4lean/.lake/build/bin/lean4lean" ]]; then
  echo "=== 2. Building lean4lean ($LEAN4LEAN_BRANCH @ ${LEAN4LEAN_REV:0:8}) & lean4export ==="
  if [[ ! -d "$CACHE_DIR/lean4lean" ]]; then
    git clone --filter=blob:none -b "$LEAN4LEAN_BRANCH" "$LEAN4LEAN_REPO" "$CACHE_DIR/lean4lean"
    git -C "$CACHE_DIR/lean4lean" checkout "$LEAN4LEAN_REV"
  fi
  (cd "$CACHE_DIR/lean4lean" && lake build lean4lean lean4export)
fi

if [[ ! -x "$CACHE_DIR/nanoda_lib/target/release/nanoda_bin" ]]; then
  echo "=== 3. Building nanoda_lib (@ ${NANODA_REV:0:8}) ==="
  if [[ ! -d "$CACHE_DIR/nanoda_lib" ]]; then
    git clone "$NANODA_REPO" "$CACHE_DIR/nanoda_lib"
    git -C "$CACHE_DIR/nanoda_lib" checkout "$NANODA_REV"
  fi
  (cd "$CACHE_DIR/nanoda_lib" && cargo build --release)
fi

L4L="$CACHE_DIR/lean4lean/.lake/build/bin/lean4lean"
L4E="$CACHE_DIR/lean4lean/.lake/packages/lean4export/.lake/build/bin/lean4export"
NANODA="$CACHE_DIR/nanoda_lib/target/release/nanoda_bin"

EXPORT_FILE="$CACHE_DIR/nnv.export"
NANODA_CFG="$CACHE_DIR/nanoda_config.json"

echo "=== 4. Exporting all ${#THEOREMS[@]} audited theorems via lean4export ==="
lake env "$L4E" NNVComplexity -- "${THEOREMS[@]}" > "$EXPORT_FILE"
ls -lh "$EXPORT_FILE"

echo "=== 5. Checking export with lean4lean ==="
time "$L4L" --import "$EXPORT_FILE"

cat > "$NANODA_CFG" <<EOF
{
    "export_file_path": "$EXPORT_FILE",
    "use_stdin": false,
    "num_threads": 4,
    "permitted_axioms": [
        "propext",
        "Classical.choice",
        "Quot.sound"
    ],
    "unpermitted_axiom_hard_error": true,
    "nat_extension": true,
    "string_extension": true,
    "print_success_message": true
}
EOF

echo "=== 6. Checking export with nanoda (Rust) ==="
time "$NANODA" "$NANODA_CFG"
