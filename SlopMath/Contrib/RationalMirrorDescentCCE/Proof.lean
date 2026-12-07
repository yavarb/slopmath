import SlopMath.Contrib.RationalMirrorDescentCCE.Statement
import SlopMath.Contrib.OnlineVertexRegret.Proof
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace SlopMath.Contrib.RationalMirrorDescentCCE
open SlopMath.Roots.OnlineOpt

private theorem trajectory_length {σ : Type} (step : σ → σ) (t : ℕ) (s : σ) :
    (trajectory step t s).length = t := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp [trajectory, ih]

private theorem bounded_gain {ι : Type} (xs : List ι) (p f : ι → Rat) (B : Rat)
    (hp : OnSimplex xs p) (hf : ∀ i ∈ xs, -B ≤ f i ∧ f i ≤ B) :
    -B ≤ linearGain xs p f ∧ linearGain xs p f ≤ B := by
  have lo := tally_mono xs (f := fun i => (-B)*p i) (g := fun i => p i*f i)
    (fun i hi => by rw [mul_comm (-B)]; exact mul_le_mul_of_nonneg_left (hf i hi).1 (hp.1 i hi))
  have hi := tally_mono xs (f := fun i => p i*f i) (g := fun i => B*p i)
    (fun i h => by rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hf i h).2 (hp.1 i h))
  simpa only [tally_scale, hp.2, mul_one, linearGain] using And.intro lo hi

private theorem player_bound {σ ι : Type} [DecidableEq ι] (xs : List ι) (ne : xs ≠ [])
    (nd : xs.Nodup) (T : ℕ) (pos : 0 < T) (B : Rat) (s : σ) (step : σ → σ)
    (dist gain : σ → ι → Rat) (initial : OnSimplex xs (dist s))
    (update : ∀ z, dist (step z) = omdStep xs (1/(T.sqrt.succ : Rat)) (dist z) (gain z))
    (bounds : ∀ z ∈ trajectory step T s, ∀ i ∈ xs, -B ≤ gain z i ∧ gain z i ≤ B)
    (a : ι) (ha : a ∈ xs) :
    tally (trajectory step T s) (fun z => gain z a - linearGain xs (dist z) (gain z)) / T ≤
      (T.sqrt.succ : Rat) * (2 + (xs.length : Rat)*B*B) / (2*T) := by
  let rounds := trajectory step T s
  let gs := rounds.map gain
  let η : Rat := 1/(T.sqrt.succ : Rat)
  have len : gs.length = T := by simp [gs, rounds, trajectory_length]
  have same (t : ℕ) (z : σ) :
      onlineGain xs η (dist z) ((trajectory step t z).map gain) =
      tally (trajectory step t z) (fun w => linearGain xs (dist w) (gain w)) := by
    induction t generalizing z with
    | zero => rfl
    | succ t ih =>
      change linearGain xs (dist z) (gain z) + onlineGain xs η _ _ = _ + _
      rw [← update z, ih]
      rfl
  have hb : ∀ g ∈ gs, ∀ i ∈ xs, -B ≤ g i ∧ g i ≤ B := by
    intro g hg
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hg
    exact bounds z hz
  have h := SlopMath.Contrib.OnlineVertexRegret.omd_best_pure_action_regret xs ne nd B
    (dist s) initial gs hb a ha
  dsimp only at h
  rw [len] at h
  change tally gs (fun g => g a) - onlineGain xs η (dist s) (rounds.map gain) ≤ _ at h
  rw [same T s] at h
  have fixed : tally gs (fun g => g a) = tally rounds (fun z => gain z a) := by simp [gs,tally,List.map_map,Function.comp_def]
  rw [fixed, ← tally_sub] at h
  have tp : (0 : Rat) < T := by exact_mod_cast pos
  rw [← div_div]
  exact div_le_div_of_nonneg_right h tp.le

theorem main : stmt_main := by
  intro α β _ _ xs ys U V B T p q nx ny dx dy pos hp hq bounded n row col step rounds
  have valid (t : ℕ) (z : (α → Rat) × (β → Rat)) (hz : OnSimplex xs z.1 ∧ OnSimplex ys z.2) :
      ∀ w ∈ trajectory step t z, OnSimplex xs w.1 ∧ OnSimplex ys w.2 := by
    induction t generalizing z with
    | zero => simp [trajectory]
    | succ t ih =>
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hz
      · exact ih (step z) ⟨projectSimplex_valid xs nx _, projectSimplex_valid ys ny _⟩ w hw
  have laws := valid T (p,q) ⟨hp,hq⟩
  refine ⟨laws, ?_, ?_⟩
  · apply player_bound xs nx dx T pos B (p,q) step Prod.fst row hp (fun _ => rfl)
    intro z hz i hi
    exact bounded_gain ys z.2 (U i) B (laws z hz).2 (fun j hj => (bounded i hi j hj).1)
  · apply player_bound ys ny dy T pos B (p,q) step Prod.snd col hq (fun _ => rfl)
    intro z hz j hj
    exact bounded_gain xs z.1 (fun i => V i j) B (laws z hz).1 (fun i hi => (bounded i hi j hj).2)
end SlopMath.Contrib.RationalMirrorDescentCCE
