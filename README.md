# Understanding the NP-Completeness of ReLU Neural Network Verification

The paper proves NP-completeness of ReLU network verification and gives reductions from 3-SAT, 0-1 ILP, and VertexCover.
Each reduction uses a tent penalty to force binary inputs in a network with one hidden layer.

Lean proves the feasibility equivalence for both the multi-output and single-output networks in each reduction.
The formal model uses exact rational arithmetic, unit-box inputs, and nonpositive output constraints.
The paper gives the bit-size and running-time arguments and explains why rational witnesses suffice for real feasibility.

## Structure

- `paper.tex`, `paper.bib`, and `paper.pdf` contain the manuscript, bibliography, and compiled paper.
- `lean/` contains the Lean 4 proofs with no external dependencies.
  - `NNVComplexity/ReLUNNV.lean` defines the network model and proves the tent lemma, the integer identity (`tent_integer`), and the single-output construction (`singleNNV_iff`).
  - `NNVComplexity/ThreeSAT.lean` proves `reduce3SAT_correct` and `reduce3SATSingle_correct`.
  - `NNVComplexity/ZeroOneILP.lean` proves `reduceILP_correct` and `reduceILPSingle_correct`.
  - `NNVComplexity/VertexCover.lean` proves `reduceVC_correct`, `reduceVCSingle_correct`, and weight bounds for both networks.
  - `NNVComplexity/Reluplex.lean` checks the 2017 and journal-version constraints of Katz et al. over the rationals for `0 < ε < 1/2` (`reluplex_accepts_every_formula`, `reluplexGadget_journal_iff`), without formalizing their full reduction.
  - `NNVComplexity.lean` imports the modules and prints the axioms used by the main theorems.

## Build & Verify

```bash
# Build paper PDF
make

# Verify all Lean 4 proofs and print axioms
cd lean && lake build
```
