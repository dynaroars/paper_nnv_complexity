import NNVComplexity.ReLUNNV
import NNVComplexity.ThreeSAT
import NNVComplexity.ZeroOneILP
import NNVComplexity.VertexCover
import NNVComplexity.Reluplex

/-!
# NNVComplexity — Root Module and Axiom Audit

Imports the ReLU-NNV formalization and all three polynomial-time NP-hardness
reductions (`3-SAT`, `0-1 ILP`, `VertexCover`) and prints the exact axioms
used by every main theorem.
-/

#print axioms NNVComplexity.tentSum_le_zero_iff
#print axioms NNVComplexity.single_output_collapse
#print axioms NNVComplexity.reduce3SAT_correct
#print axioms NNVComplexity.reduceILP_correct
#print axioms NNVComplexity.reduceVC_correct
#print axioms NNVComplexity.reduceVC_weights_bounded
#print axioms NNVComplexity.reduce3SATSingle_correct
#print axioms NNVComplexity.reduceILPSingle_correct
#print axioms NNVComplexity.reduceVCSingle_correct
#print axioms NNVComplexity.reduceVCSingle_weights_bounded
#print axioms NNVComplexity.reluplexGadget_journal_iff
#print axioms NNVComplexity.reluplex_accepts_every_formula
