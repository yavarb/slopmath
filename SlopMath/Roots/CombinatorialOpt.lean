import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SlopMath.Roots.CombinatorialOpt

open scoped BigOperators

/-- Compact branch-and-bound certificate: no feasible solution in a pruned branch strictly
beats the incumbent. -/
theorem bnb_branch_dominated {α : Type*} (obj : α → ℝ) (feasible branch : α → Prop)
    (incumbent : α) (ub : ℝ)
    (hvalid_ub : ∀ x, feasible x → branch x → obj x ≤ ub)
    (hprune : ub ≤ obj incumbent) :
    ∀ y, feasible y → branch y → obj y ≤ obj incumbent :=
  fun y hy hby => le_trans (hvalid_ub y hy hby) hprune

/-- Lagrangian weak duality for maximization with inequality constraints `g k x ≤ 0`. -/
theorem lagrangian_weak_duality {α κ : Type*} (constraints : Finset κ)
    (obj : α → ℝ) (g : κ → α → ℝ) (lam : κ → ℝ) (x : α)
    (hfeas : ∀ k ∈ constraints, g k x ≤ 0)
    (hlam : ∀ k ∈ constraints, 0 ≤ lam k) :
    obj x ≤ obj x - ∑ k ∈ constraints, lam k * g k x := by
  have hsum_nonpos : ∑ k ∈ constraints, lam k * g k x ≤ 0 := by
    refine Finset.sum_nonpos ?_
    intro k hk
    exact mul_nonpos_of_nonneg_of_nonpos (hlam k hk) (hfeas k hk)
  linarith

/-- Marginal gain of adding element `e` to finite set `S`. -/
def marginalGain {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (S : Finset α) (e : α) : ℝ :=
  f (insert e S) - f S

/-- Diminishing-returns definition of submodularity on finite sets. -/
def Submodular {α : Type*} [DecidableEq α] (f : Finset α → ℝ) : Prop :=
  ∀ ⦃A B : Finset α⦄, A ⊆ B → ∀ e, e ∉ B → marginalGain f B e ≤ marginalGain f A e

/-- Monotonicity of a set function. -/
def MonotoneSetFn {α : Type*} (f : Finset α → ℝ) : Prop :=
  ∀ ⦃A B : Finset α⦄, A ⊆ B → f A ≤ f B

/-- Telescoping upper bound for submodular set functions: the gap `f(A ∪ B) - f(A)` is
bounded above by the sum of individual marginal gains over elements of `B \ A`. -/
theorem submodular_union_gap_le_sum {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hsub : Submodular f) (A B : Finset α) :
    f (A ∪ B) - f A ≤ ∑ e ∈ B \ A, marginalGain f A e := by
  induction B using Finset.induction_on with
  | empty =>
    simp
  | @insert b B hb ih =>
    by_cases hbA : b ∈ A
    · have h1 : A ∪ insert b B = A ∪ B := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (hx | rfl | hx)
          · exact Or.inl hx
          · exact Or.inl hbA
          · exact Or.inr hx
        · rintro (hx | hx)
          · exact Or.inl hx
          · exact Or.inr (Or.inr hx)
      have h2 : insert b B \ A = B \ A := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxA⟩
          · exact (hxA hbA).elim
          · exact ⟨hx, hxA⟩
        · rintro ⟨hx, hxA⟩
          exact ⟨Or.inr hx, hxA⟩
      rw [h1, h2]
      exact ih
    · have hb_not_union : b ∉ A ∪ B := by
        simp [Finset.mem_union, hbA, hb]
      have h1 : A ∪ insert b B = insert b (A ∪ B) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (hx | rfl | hx)
          · exact Or.inr (Or.inl hx)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hx)
        · rintro (rfl | hx | hx)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hx
          · exact Or.inr (Or.inr hx)
      have h2 : insert b B \ A = insert b (B \ A) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxA⟩
          · left; rfl
          · right; exact ⟨hx, hxA⟩
        · rintro (rfl | ⟨hx, hxA⟩)
          · exact ⟨Or.inl rfl, hbA⟩
          · exact ⟨Or.inr hx, hxA⟩
      have hb_not_sdiff : b ∉ B \ A := fun h => hb (Finset.mem_sdiff.mp h).1
      have hstep : f (insert b (A ∪ B)) - f (A ∪ B) ≤ marginalGain f A b :=
        hsub Finset.subset_union_left b hb_not_union
      rw [h1, h2, Finset.sum_insert hb_not_sdiff]
      linarith

/-- One-step greedy progress bound for monotone submodular functions: if `eStar` maximizes
marginal gain over `OPT`, then one greedy step closes at least `1 / |OPT|` of `f OPT - f S`. -/
theorem greedy_one_step_gap {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hmono : MonotoneSetFn f) (hsub : Submodular f)
    (S OPT : Finset α) {eStar : α}
    (hgreedy : ∀ e ∈ OPT, marginalGain f S e ≤ marginalGain f S eStar) :
    f OPT - f S ≤ (OPT.card : ℝ) * marginalGain f S eStar := by
  by_cases hne : OPT.Nonempty
  · have h1 : f OPT ≤ f (S ∪ OPT) := hmono Finset.subset_union_right
    have h2 : f (S ∪ OPT) - f S ≤ ∑ e ∈ OPT \ S, marginalGain f S e :=
      submodular_union_gap_le_sum hsub S OPT
    rcases hne with ⟨e0, he0⟩
    have hmg_nonneg : 0 ≤ marginalGain f S eStar := by
      have h0 : 0 ≤ marginalGain f S e0 := by
        unfold marginalGain
        have := hmono (Finset.subset_insert e0 S)
        linarith
      exact le_trans h0 (hgreedy e0 he0)
    have h3 : ∑ e ∈ OPT \ S, marginalGain f S e ≤ ∑ _e ∈ OPT \ S, marginalGain f S eStar :=
      Finset.sum_le_sum (fun e he => hgreedy e (Finset.mem_sdiff.mp he).1)
    have h4 : ∑ _e ∈ OPT \ S, marginalGain f S eStar = ((OPT \ S).card : ℝ) * marginalGain f S eStar := by
      simp
    have hcard : ((OPT \ S).card : ℝ) ≤ (OPT.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    have h5 : ((OPT \ S).card : ℝ) * marginalGain f S eStar ≤ (OPT.card : ℝ) * marginalGain f S eStar :=
      mul_le_mul_of_nonneg_right hcard hmg_nonneg
    linarith
  · have hemp : OPT = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hemp
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    have := hmono (Finset.empty_subset S)
    linarith

/-- External regret is bounded above by swap regret: any constant action `a` corresponds to
the constant swap map `fun _ => a`. -/
theorem external_regret_le_swap_regret {Act : Type*} {T : ℕ}
    (u : Fin T → Act → ℝ) (play : Fin T → Act) (a : Act)
    (swapBound : ℝ)
    (hswap : ∀ φ : Act → Act, ∑ t : Fin T, (u t (φ (play t)) - u t (play t)) ≤ swapBound) :
    ∑ t : Fin T, (u t a - u t (play t)) ≤ swapBound :=
  hswap (fun _ => a)

end SlopMath.Roots.CombinatorialOpt
