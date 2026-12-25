# Understanding the NP-Completeness of ReLU Neural Network Verification: Unified Reductions and Lean 4 Formalization

The paper proves NP-completeness of ReLU network verification and presents reductions from 3-SAT, 0-1 ILP, and VertexCover into 1-hidden-layer networks using a tent penalty to force binary inputs.
In the single-output collapse, sharing one sum neuron `ReLU(x_1 + ... + x_n)` reduces the width to `n + m + 1` ReLUs (`n + k + 1` for 3-SAT).

Lean 4 (1,328 lines, 63 theorems, zero `sorry`, zero external dependencies) proves the feasibility equivalence and exact dimensions for both multi-output and single-output networks in each reduction, proves that the 3-SAT and VertexCover constructions are instances of the 0-1 ILP reduction, and checks the 2017 and 2022 Reluplex discretization constraints.
The formal model uses exact rational arithmetic, unit-box inputs, and nonpositive output constraints.
The paper gives the NP-membership, bit-size, and running-time arguments and explains why rational witnesses suffice for real feasibility.

## Structure

- `paper.tex`, `paper.bib`, and `paper.pdf` contain the manuscript, bibliography, and compiled paper.
- `lean/` contains the zero-dependency Lean 4 (`v4.36.0`) formalization:
  - `NNVComplexity/ReLUNNV.lean` defines the 1-hidden-layer model and proves the tent lemma, the integer identity (`tent_integer`), and the compact `(n + m + 1)`-ReLU single-output construction (`singleNNV_size`, `singleNNV_iff`).
  - `NNVComplexity/ThreeSAT.lean` proves `reduce3SAT_correct`, `reduce3SAT_size`, `reduce3SATSingle_correct`, and `reduce3SATSingle_size`.
  - `NNVComplexity/ZeroOneILP.lean` proves `reduceILP_correct`, `reduceILP_size`, `reduceILPSingle_correct`, and `reduceILPSingle_size`.
  - `NNVComplexity/VertexCover.lean` proves `reduceVC_correct`, `reduceVC_size`, `reduceVCSingle_correct`, `reduceVCSingle_size`, and constant weight bounds for both networks.
  - `NNVComplexity/Reluplex.lean` proves `reluplex2017_unsound` (using the all-`1/2` input and an unsatisfiable eight-clause formula), `reluplexGadget_journal_iff`, `journal_sound` (under `ε (k + 3) < 1`), and `journal_needs_small_eps`.
  - `NNVComplexity.lean` imports all modules, proves `sat_is_ilp`, `sat_single_is_ilp`, `vc_multi_is_ilp`, and `vc_is_ilp`, and prints the axioms used by all 32 audited theorems and examples.
  - `check_external.sh` exports all 32 audited theorems via `lean4export` and re-checks them with pinned revisions of `lean4lean` and `nanoda`.

## Build & Verify

```bash
# Build paper PDF (or `make arxiv` for arxiv-submission.tar.gz)
make

# Verify all Lean 4 proofs and print axioms
cd lean && lake build

# Re-check all 32 audited theorems with lean4lean and nanoda
cd lean && ./check_external.sh
```
