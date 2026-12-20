# Understanding the NP-Completeness of ReLU Neural Network Verification

LaTeX paper and zero-dependency Lean 4 formalization of three polynomial-time NP-hardness reductions into 1-hidden-layer feedforward ReLU networks (`3-SAT`, `0-1 ILP`, and `VertexCover`) unified by a single 1-ReLU tent discretization gadget.

## Structure

- `paper.tex`, `paper.bib`, `paper.pdf`: 14-page manuscript with TikZ diagrams, worked examples, and Lean 4 mechanization section.
- `lean/`: Pure Lean 4 (`v4.36.0`) formalization (914 LOC, 37 theorems, zero `sorry`, zero external dependencies):
  - `NNVComplexity/ReLUNNV.lean` — ReLU-NNV model, tent discretization lemma, shared hidden-layer evaluators, single-output collapse.
  - `NNVComplexity/ThreeSAT.lean` — `3-SAT` reduction (`reduce3SAT_correct`).
  - `NNVComplexity/ZeroOneILP.lean` — `0-1 ILP` reduction (`reduceILP_correct`).
  - `NNVComplexity/VertexCover.lean` — `VertexCover` reduction (`reduceVC_correct`, `reduceVC_weights_bounded`).
  - `NNVComplexity.lean` — Root import and `#print axioms` audit.

## Build & Verify

```bash
# Build paper PDF
make

# Verify all Lean 4 proofs and print axioms (~1.4s clean build)
cd lean && lake build
```
