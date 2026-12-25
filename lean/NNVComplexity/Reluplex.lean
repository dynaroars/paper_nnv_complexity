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

/-- All eight 3-clauses over three variables (unsatisfiable). -/
def allClauses : Formula3SAT 3 8 := fun j =>
  ⟨⟨0, j.val % 2 = 0⟩, ⟨1, j.val / 2 % 2 = 0⟩, ⟨2, j.val / 4 = 0⟩⟩

theorem allClauses_unsat : ¬ Satisfiable3SAT allClauses := by
  rintro ⟨a, h⟩
  have key := h ⟨(if a 0 then 1 else 0) + (if a 1 then 2 else 0) + (if a 2 then 4 else 0), by
    split <;> split <;> split <;> omega⟩
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [allClauses, evalClause, evalLit, h0, h1, h2] at key

/-- The 2017 constraints are unsound for every `0 < ε < 1/2`. -/
theorem reluplex2017_unsound {e : Rat} (he : 0 < e) (hs : e < 1 / 2) :
    ¬ ∀ (n k : Nat) (Φ : Formula3SAT n k), (∃ x, ReluplexAccepts Φ e x) → Satisfiable3SAT Φ :=
  fun h => allClauses_unsat (h 3 8 allClauses ⟨_, reluplex_accepts_every_formula allClauses he hs⟩)

/-- Constraints using the journal variable-gadget range `[ε/2, ε]` alongside the
2017 clause-sum range `[k (1 - ε), k]`. -/
def JournalAccepts {n k : Nat} (Φ : Formula3SAT n k) (e : Rat) (x : Fin n → Rat) : Prop :=
  InUnitBox x ∧ (∀ i, e / 2 ≤ reluplexGadget e (x i) ∧ reluplexGadget e (x i) ≤ e) ∧
  k * (1 - e) ≤ finSum (fun j => reluplexClause x (Φ j)) ∧
  finSum (fun j => reluplexClause x (Φ j)) ≤ k

theorem finSum_le_of_le_one : ∀ {k : Nat} (f : Fin k → Rat) (_ : ∀ j, f j ≤ 1) (j : Fin k),
    finSum f ≤ (k : Rat) - 1 + f j
  | 0, _, _, j => j.elim0
  | k + 1, f, h, j => by
    have hall : ∀ {m : Nat} (g : Fin m → Rat), (∀ i, g i ≤ 1) → finSum g ≤ (m : Rat) := by
      intro m g hg
      induction m with
      | zero => simp [finSum]
      | succ m ih =>
        simp only [finSum]
        have h1 := ih (fun i => g i.castSucc) (fun i => hg _)
        have h2 := hg (Fin.last m)
        grind
    simp only [finSum]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have := hall (fun i => f i.castSucc) (fun i => h _); grind
    · have := finSum_le_of_le_one (fun i => f i.castSucc) (fun i => h _) i
      have h2 := h (Fin.last k)
      grind

/-- With `ε (k + 3) < 1`, the repaired journal gadget plus `[k(1 - ε), k]` clause sum is sound. -/
theorem journal_sound {n k : Nat} (Φ : Formula3SAT n k) {e : Rat} (he : 0 < e) (hs : e < 1 / 2)
    (hk : e * (k + 3) < 1) (h : ∃ x, JournalAccepts Φ e x) : Satisfiable3SAT Φ := by
  obtain ⟨x, hbox, hg, hlo, -⟩ := h
  refine ⟨fun i => decide (1 / 2 < x i), fun j => ?_⟩
  have hnear : ∀ i, x i ≤ e / 2 ∨ 1 - e / 2 ≤ x i := fun i =>
    (reluplexGadget_journal_iff he hs (hbox i).1 (hbox i).2).mp (hg i)
  have hle1 : ∀ j, reluplexClause x (Φ j) ≤ 1 := by
    intro j
    unfold reluplexClause
    have := relu_nonneg (1 - (litVal (Φ j).l1 x + litVal (Φ j).l2 x + litVal (Φ j).l3 x))
    grind
  have hsum := finSum_le_of_le_one (fun j => reluplexClause x (Φ j)) hle1 j
  have hlit : ∀ l : Literal n, evalLit (fun i => decide (1 / 2 < x i)) l = false →
      litVal l x ≤ e / 2 := by
    intro l hl
    unfold evalLit at hl; unfold litVal
    rcases hnear l.var with h | h <;> cases hp : l.pos <;> simp [hp] at hl ⊢ <;> grind
  cases hc : evalClause (fun i => decide (1 / 2 < x i)) (Φ j) with
  | true => rfl
  | false =>
    exfalso
    unfold evalClause at hc
    simp only [Bool.or_eq_false_iff] at hc
    have h1 := hlit _ hc.1.1; have h2 := hlit _ hc.1.2; have h3 := hlit _ hc.2
    have hcl : reluplexClause x (Φ j) ≤ 3 * e / 2 := by
      unfold reluplexClause relu; split <;> grind
    grind

/-- Without a small bound on `ε`, the journal gadget range alone is insufficient:
`ε = 2/5` accepts the unsatisfiable formula `allClauses` at the exact binary input `0`. -/
theorem journal_needs_small_eps : ∃ x, JournalAccepts allClauses (2 / 5) x := by
  refine ⟨fun _ => 0, fun _ => ⟨by grind, by grind⟩, fun _ => ?_, ?_, ?_⟩
  · unfold reluplexGadget relu; constructor <;> grind
  · simp [finSum, reluplexClause, allClauses, litVal, relu]; grind
  · simp [finSum, reluplexClause, allClauses, litVal, relu]; grind

end NNVComplexity
