import NNVComplexity.ReLUNNV
import NNVComplexity.ThreeSAT
import NNVComplexity.ZeroOneILP
import NNVComplexity.VertexCover
import NNVComplexity.Reluplex

/-!
# NNVComplexity — Root Module, Unification Equalities, and Axiom Audit

Imports the ReLU-NNV formalization and all three polynomial-time NP-hardness
reductions (`3-SAT`, `0-1 ILP`, `VertexCover`), proves that the `3-SAT` and
`VertexCover` constructions are exact instances of the `0-1 ILP` reduction,
and prints the exact axioms used by all main theorems and worked examples.
-/

namespace NNVComplexity

/-- The 3-SAT network is literally the 0-1 ILP network of its clause inequalities. -/
theorem sat_is_ilp {n k : Nat} (Φ : Formula3SAT n k) :
    reduce3SAT Φ = reduceILP ⟨fun j => clauseCoeff (Φ j), fun j => -clauseBias (Φ j)⟩ := by
  have hb : satB2 Φ = ilpB2 ⟨fun j => clauseCoeff (Φ j), fun j => -clauseBias (Φ j)⟩ := by
    funext o; unfold satB2 ilpB2; split <;> simp [Rat.neg_neg]
  have hw : satW2 Φ = ilpW2 ⟨fun j => clauseCoeff (Φ j), fun j => -clauseBias (Φ j)⟩ := rfl
  simp only [reduce3SAT, reduceILP, hb, hw]

/-- The single-output 3-SAT network is the single-output 0-1 ILP network of its clause inequalities. -/
theorem sat_single_is_ilp {n k : Nat} (Φ : Formula3SAT n k) :
    reduce3SATSingle Φ = reduceILPSingle ⟨fun j => clauseCoeff (Φ j), fun j => -clauseBias (Φ j)⟩ := by
  simp [reduce3SATSingle, reduceILPSingle, Rat.neg_neg]

/-- The single-output VertexCover network is the single-output 0-1 ILP network of its cover rows. -/
theorem vc_is_ilp {n m : Nat} (G : Graph n m) (k : Nat) :
    reduceVCSingle G k = reduceILPSingle
      ⟨Fin.cases (fun _ => 1) (fun e => edgeCoeff (G.edges e)), Fin.cases (k : Rat) (fun _ => -1)⟩ := by
  unfold reduceVCSingle reduceILPSingle
  congr 1
  funext r
  refine Fin.cases rfl (fun _ => ?_) r
  simp [Rat.neg_neg]

/-- The multi-output VertexCover network is the multi-output 0-1 ILP network of its cover rows. -/
theorem vc_multi_is_ilp {n m : Nat} (G : Graph n m) (k : Nat) :
    reduceVC G k = reduceILP
      ⟨Fin.cases (fun _ => 1) (fun e => edgeCoeff (G.edges e)), Fin.cases (k : Rat) (fun _ => -1)⟩ := by
  have hw : vcW2 G = ilpW2 (m := m + 1)
      ⟨Fin.cases (fun _ => 1) (fun e => edgeCoeff (G.edges e)), Fin.cases (k : Rat) (fun _ => -1)⟩ := by
    funext o
    refine Fin.cases rfl (fun r => ?_) o
    refine Fin.cases rfl (fun _ => rfl) r
  have hb : vcB2 (m := m) k = ilpB2 (n := n) (m := m + 1)
      ⟨Fin.cases (fun _ => 1) (fun e => edgeCoeff (G.edges e)), Fin.cases (k : Rat) (fun _ => -1)⟩ := by
    funext o
    refine Fin.cases rfl (fun r => ?_) o
    refine Fin.cases rfl (fun _ => ?_) r
    show (1 : Rat) = -(-1)
    simp [Rat.neg_neg]
  simp only [reduceVC, reduceILP, hw, hb]

end NNVComplexity

#print axioms NNVComplexity.tentSum_le_zero_iff
#print axioms NNVComplexity.tent_integer
#print axioms NNVComplexity.single_output_collapse
#print axioms NNVComplexity.singleNNV_size
#print axioms NNVComplexity.singleNNV_iff
#print axioms NNVComplexity.reduce3SAT_correct
#print axioms NNVComplexity.reduce3SAT_size
#print axioms NNVComplexity.reduce3SATSingle_correct
#print axioms NNVComplexity.reduce3SATSingle_size
#print axioms NNVComplexity.reduceILP_correct
#print axioms NNVComplexity.reduceILP_size
#print axioms NNVComplexity.reduceILPSingle_correct
#print axioms NNVComplexity.reduceILPSingle_size
#print axioms NNVComplexity.reduceVC_correct
#print axioms NNVComplexity.reduceVC_size
#print axioms NNVComplexity.reduceVC_weights_bounded
#print axioms NNVComplexity.reduceVCSingle_correct
#print axioms NNVComplexity.reduceVCSingle_size
#print axioms NNVComplexity.reduceVCSingle_weights_bounded
#print axioms NNVComplexity.sat_is_ilp
#print axioms NNVComplexity.sat_single_is_ilp
#print axioms NNVComplexity.vc_is_ilp
#print axioms NNVComplexity.vc_multi_is_ilp
#print axioms NNVComplexity.reluplexGadget_journal_iff
#print axioms NNVComplexity.reluplex_accepts_every_formula
#print axioms NNVComplexity.reluplex2017_unsound
#print axioms NNVComplexity.journal_sound
#print axioms NNVComplexity.journal_needs_small_eps
#print axioms NNVComplexity.ex1_feasible
#print axioms NNVComplexity.ex2_feasible
#print axioms NNVComplexity.ex3_feasible_k2
#print axioms NNVComplexity.ex3_infeasible_k1
