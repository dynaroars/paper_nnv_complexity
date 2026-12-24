import NNVComplexity.ThreeSAT

/-!
# The variable gadget of Katz et al. (2017)

Checks two statements from the paper's review of earlier `3-SAT` reductions:
the 2017 constraints accept the all-`1/2` input for every formula, and the
constraint of the 2022 journal version forces each input close to `0` or `1`.
-/

namespace NNVComplexity

/-- The variable gadget `relu(ε - x) + relu(x - 1 + ε)`. -/
def reluplexGadget (e x : Rat) : Rat :=
  relu (e - x) + relu (x - 1 + e)

/-- The clause gadget `1 - relu(1 - (l̂_1 + l̂_2 + l̂_3))`. -/
def reluplexClause {n : Nat} (x : Fin n → Rat) (c : Clause3 n) : Rat :=
  1 - relu (1 - (litVal c.l1 x + litVal c.l2 x + litVal c.l3 x))

/-- The 2017 constraints: every variable gadget is in `[0, ε]` and the sum of the `k`
clause gadgets is in `[k (1 - ε), k]`. -/
def ReluplexAccepts {n k : Nat} (Φ : Formula3SAT n k) (e : Rat) (x : Fin n → Rat) : Prop :=
  InUnitBox x ∧ (∀ i, 0 ≤ reluplexGadget e (x i) ∧ reluplexGadget e (x i) ≤ e) ∧
  k * (1 - e) ≤ finSum (fun j => reluplexClause x (Φ j)) ∧
  finSum (fun j => reluplexClause x (Φ j)) ≤ k

/-- The range `[0, ε]` used in 2017 admits every input in `[0, 1]`. -/
theorem reluplexGadget_accepts_box {e x : Rat} (he : 0 < e) (hs : e < 1 / 2)
    (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ reluplexGadget e x ∧ reluplexGadget e x ≤ e := by
  unfold reluplexGadget relu
  split <;> split <;> grind

/-- The range `[ε/2, ε]` used in the journal version admits only inputs within `ε/2` of `0` or `1`. -/
theorem reluplexGadget_journal_iff {e x : Rat} (he : 0 < e) (hs : e < 1 / 2)
    (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (e / 2 ≤ reluplexGadget e x ∧ reluplexGadget e x ≤ e) ↔ (x ≤ e / 2 ∨ 1 - e / 2 ≤ x) := by
  unfold reluplexGadget relu
  split <;> split <;> grind

theorem finSum_one : ∀ k : Nat, finSum (fun _ : Fin k => (1 : Rat)) = k
  | 0 => by simp [finSum]
  | k + 1 => by simp only [finSum]; rw [finSum_one k]; grind

/-- The 2017 constraints accept the all-`1/2` input for every 3-CNF formula, satisfiable or not. -/
theorem reluplex_accepts_every_formula {n k : Nat} (Φ : Formula3SAT n k) {e : Rat}
    (he : 0 < e) (hs : e < 1 / 2) : ReluplexAccepts Φ e (fun _ => 1 / 2) := by
  have hc : ∀ j, reluplexClause (fun _ => (1 / 2 : Rat)) (Φ j) = 1 := by
    intro j
    unfold reluplexClause litVal relu
    split <;> split <;> split <;> split <;> grind
  have hsum : finSum (fun j => reluplexClause (fun _ => (1 / 2 : Rat)) (Φ j)) = k := by
    simp only [hc]; exact finSum_one k
  have hk : (0 : Rat) ≤ k := by exact_mod_cast Nat.zero_le k
  refine ⟨fun _ => ⟨by grind, by grind⟩,
    fun _ => reluplexGadget_accepts_box he hs (by grind) (by grind), ?_, ?_⟩
  · rw [hsum]
    have := Rat.mul_nonneg hk (Rat.le_of_lt he)
    grind
  · rw [hsum]; exact Rat.le_refl

end NNVComplexity
