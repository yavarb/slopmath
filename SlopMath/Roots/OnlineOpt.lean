namespace SlopMath.Roots.OnlineOpt

universe u

/-!
# Computable Rational Simplex Projection & Online Mirror Descent

Pure, dependency-free computable rational algorithms and exact regret bounds for
Euclidean projection onto the probability simplex and online linear optimization.
Adapted as a domain-agnostic foundation for online learning and game-theoretic equilibrium.
-/

/-- Exact sum of a rational function over a list of indices. -/
def tally {ι : Type u} (xs : List ι) (f : ι → Rat) : Rat :=
  (xs.map f).sum

theorem tally_const {ι : Type u} (xs : List ι) (c : Rat) :
    tally xs (fun _ => c) = (xs.length : Rat) * c := by
  induction xs with
  | nil => simp [tally]
  | cons _ is ih =>
    change c + tally is (fun _ => c) = ((is.length + 1 : Nat) : Rat) * c
    rw [ih]
    have hlen : ((is.length + 1 : Nat) : Rat) = (is.length : Rat) + 1 := by simp
    rw [hlen]; grind only

theorem tally_add {ι : Type u} (xs : List ι) (f g : ι → Rat) :
    tally xs (fun i => f i + g i) = tally xs f + tally xs g := by
  induction xs with
  | nil => simp [tally]; decide +kernel
  | cons i is ih =>
    change (f i + g i) + tally is (fun j => f j + g j) = (f i + tally is f) + (g i + tally is g)
    rw [ih]; grind only

theorem tally_sub {ι : Type u} (xs : List ι) (f g : ι → Rat) :
    tally xs (fun i => f i - g i) = tally xs f - tally xs g := by
  induction xs with
  | nil => simp [tally]; decide +kernel
  | cons i is ih =>
    change (f i - g i) + tally is (fun j => f j - g j) = (f i + tally is f) - (g i + tally is g)
    rw [ih]; grind only

theorem tally_scale {ι : Type u} (xs : List ι) (c : Rat) (f : ι → Rat) :
    tally xs (fun i => c * f i) = c * tally xs f := by
  induction xs with
  | nil => simp [tally]
  | cons i is ih =>
    change c * f i + tally is (fun j => c * f j) = c * (f i + tally is f)
    rw [ih]; grind only

theorem tally_mono {ι : Type u} (xs : List ι) {f g : ι → Rat}
    (h : ∀ i ∈ xs, f i ≤ g i) : tally xs f ≤ tally xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons i is ih =>
    change f i + tally is f ≤ g i + tally is g
    have hi := h i (by simp)
    have his := ih (fun j hj => h j (by simp [hj]))
    grind only

theorem tally_congr {ι : Type u} (xs : List ι) {f g : ι → Rat}
    (h : ∀ i ∈ xs, f i = g i) : tally xs f = tally xs g :=
  congrArg List.sum (List.map_congr_left h)

private def averageLevel {ι : Type u} (xs : List ι) (y : ι → Rat) : Rat :=
  (tally xs y - 1) / xs.length

private def above {ι : Type u} (xs : List ι) (y : ι → Rat) (t : Rat) : List ι :=
  xs.filter (fun i => t < y i)

private def clip {ι : Type u} (y : ι → Rat) (t : Rat) (i : ι) : Rat :=
  max 0 (y i - t)

/-- Computable water-filling threshold for Euclidean projection onto the probability simplex.
Every recursive step strictly shrinks the active index set. -/
def waterLevel {ι : Type u} (y : ι → Rat) (xs : List ι) : Rat :=
  let t := averageLevel xs y
  let active := above xs y t
  if _h : active.length < xs.length then waterLevel y active else t
termination_by xs.length

/-- Exact computable Euclidean projection onto the simplex supported on `xs`. -/
def projectSimplex {ι : Type u} (xs : List ι) (y : ι → Rat) : ι → Rat :=
  clip y (waterLevel y xs)

/-- Membership in the rational probability simplex over `xs`. -/
def OnSimplex {ι : Type u} (xs : List ι) (x : ι → Rat) : Prop :=
  (∀ i ∈ xs, 0 ≤ x i) ∧ tally xs x = 1

private theorem level_mul {ι : Type u} (xs : List ι) (ne : xs ≠ []) (y : ι → Rat) :
    averageLevel xs y * xs.length = tally xs y - 1 :=
  Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (List.length_pos_iff.mpr ne)))

private theorem trim {ι : Type u} (xs : List ι) (y : ι → Rat) (a t : Rat) (le : a ≤ t) :
    tally xs (clip y t) = tally (above xs y a) (clip y t) := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    change clip y t i + tally is _ = _
    by_cases h : a < y i
    · simp only [above, List.filter_cons, decide_eq_true h, if_true] at *; rw [ih]; rfl
    · have z : clip y t i = 0 := by unfold clip; rw [Rat.max_def]; split <;> grind
      simp only [above, List.filter_cons, decide_eq_false h, Bool.false_eq_true, if_false] at *
      rw [z, Rat.zero_add, ih]

private theorem point_clip {ι : Type u} (y : ι → Rat) (t : Rat) (i : ι) : y i - t ≤ clip y t i := by
  unfold clip; rw [Rat.max_def]; split <;> grind

private theorem on_active {ι : Type u} (xs : List ι) (y : ι → Rat) (t : Rat) :
    tally (above xs y t) (clip y t) = tally (above xs y t) y - (above xs y t).length * t := by
  rw [← tally_const, ← tally_sub]
  apply tally_congr; intro i hi
  have lt := of_decide_eq_true (List.mem_filter.mp hi).2
  unfold clip; rw [Rat.max_def, if_pos (by grind)]

private theorem water_spec {ι : Type u} (y : ι → Rat) (xs : List ι) (ne : xs ≠ []) :
    averageLevel xs y ≤ waterLevel y xs ∧ tally xs (projectSimplex xs y) = 1 := by
  let t := averageLevel xs y
  let as := above xs y t
  have sum := level_mul xs ne y
  change t * xs.length = _ at sum
  have pos : 1 ≤ tally xs (clip y t) := by
    have h := tally_mono xs (fun i _ => point_clip y t i)
    rw [tally_sub, tally_const] at h; grind only
  have activeSum := (trim xs y t t (Rat.le_refl)).trans (on_active xs y t)
  change tally xs (clip y t) = tally as y - as.length * t at activeSum
  have nonempty : as ≠ [] := by
    intro e; rw [e] at activeSum; change _ = (0 : Rat) - 0 * t at activeSum; grind only
  have lower : t ≤ averageLevel as y := by
    apply Rat.le_of_mul_le_mul_right (hc := Rat.natCast_pos.mpr (List.length_pos_iff.mpr nonempty))
    rw [level_mul as nonempty y]; grind only
  change t ≤ waterLevel y xs ∧ tally xs (clip y (waterLevel y xs)) = 1
  rw [waterLevel]
  by_cases shrinks : as.length < xs.length
  · rw [dif_pos shrinks]
    have ih := water_spec y as nonempty
    have le := Rat.le_trans lower ih.1
    exact ⟨le, (trim xs y t _ le).trans ih.2⟩
  · rw [dif_neg shrinks]
    have same : as = xs := (show as.Sublist xs from List.filter_sublist ..).eq_of_length_le (by omega)
    exact ⟨Rat.le_refl, by rw [same] at activeSum; change tally xs (clip y t) = 1; grind only⟩
termination_by xs.length

/-- Soundness of computable Euclidean simplex projection. -/
theorem projectSimplex_valid {ι : Type u} (xs : List ι) (ne : xs ≠ []) (y : ι → Rat) :
    OnSimplex xs (projectSimplex xs y) :=
  ⟨fun i _ => by unfold projectSimplex clip; rw [Rat.max_def]; split <;> grind, (water_spec y xs ne).2⟩

/-- Squared Euclidean distance over coordinates `xs`. -/
def distanceSq {ι : Type u} (xs : List ι) (x u : ι → Rat) : Rat :=
  tally xs (fun i => (x i - u i) * (x i - u i))

/-- Linear inner-product gain over coordinates `xs`. -/
def linearGain {ι : Type u} (xs : List ι) (x g : ι → Rat) : Rat :=
  tally xs (fun i => x i * g i)

private theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind); grind only

/-- Non-expansiveness (Pythagorean inequality) of simplex projection against any simplex point `u`. -/
theorem projection_distance_le {ι : Type u} (xs : List ι) (ne : xs ≠ []) (y u : ι → Rat)
    (hu : OnSimplex xs u) :
    distanceSq xs (projectSimplex xs y) u ≤ distanceSq xs y u := by
  let t := waterLevel y xs
  let p := projectSimplex xs y
  have row (i) (hi : i ∈ xs) :
      (p i - u i) * (p i - u i) + (2 * t) * (p i - u i) ≤ (y i - u i) * (y i - u i) := by
    have sq := sq_nonneg (y i - p i)
    have support : 0 ≤ (y i - p i - t) * (p i - u i) := by
      change 0 ≤ (y i - max 0 (y i - t) - t) * (max 0 (y i - t) - u i)
      rw [Rat.max_def]; split
      · grind only
      · have := Rat.mul_nonneg (show 0 ≤ t - y i by grind) (hu.1 i hi); grind only
    grind only
  have h := tally_mono xs row
  rw [tally_add, tally_scale, tally_sub, hu.2, (projectSimplex_valid xs ne y).2] at h
  change distanceSq xs p u + 2 * t * (1 - 1) ≤ _ at h
  simpa only [distanceSq, p, Rat.sub_self, Rat.mul_zero, Rat.add_zero] using h

/-- One step of projected online gradient ascent / Euclidean mirror descent on the simplex. -/
def omdStep {ι : Type u} (xs : List ι) (η : Rat) (x g : ι → Rat) : ι → Rat :=
  projectSimplex xs (fun i => x i + η * g i)

/-- Cumulative gain of online mirror descent over a sequence of payoff vectors `gs`. -/
def onlineGain {ι : Type u} (xs : List ι) (η : Rat) (x : ι → Rat) : List (ι → Rat) → Rat
  | [] => 0
  | g :: gs => linearGain xs x g + onlineGain xs η (omdStep xs η x g) gs

/-- Cumulative gain of a fixed comparator `u` over `rounds`. -/
def fixedGain {ι : Type u} (xs : List ι) (u : ι → Rat) (rounds : List (ι → Rat)) : Rat :=
  tally rounds (linearGain xs u)

private theorem one_step_energy {ι : Type u} (xs : List ι) (ne : xs ≠ []) (η B : Rat)
    (x u g : ι → Rat) (hu : OnSimplex xs u) (bounded : ∀ i ∈ xs, -B ≤ g i ∧ g i ≤ B) :
    2 * η * (linearGain xs u g - linearGain xs x g) + distanceSq xs (omdStep xs η x g) u ≤
      distanceSq xs x u + η * η * ((xs.length : Rat) * B * B) := by
  let y := fun i => x i + η * g i
  have proj := projection_distance_le xs ne y u hu
  have row (i) (hi : i ∈ xs) :
      (y i - u i) * (y i - u i) ≤
        ((x i - u i) * (x i - u i) + (2 * η) * (x i * g i - u i * g i)) + η * η * (B * B) := by
    have h := bounded i hi
    have := Rat.mul_nonneg (show 0 ≤ B - g i by grind) (show 0 ≤ B + g i by grind)
    have := Rat.mul_nonneg (sq_nonneg η) (show 0 ≤ B * B - g i * g i by grind only)
    dsimp only [y]; grind only
  have h := tally_mono xs row
  rw [tally_add, tally_add, tally_scale, tally_sub, tally_const] at h
  change distanceSq xs y u ≤ distanceSq xs x u + (2 * η) * (linearGain xs x g - linearGain xs u g) + _ at h
  change distanceSq xs (omdStep xs η x g) u ≤ distanceSq xs y u at proj
  grind only

private theorem regret_energy {ι : Type u} (xs : List ι) (ne : xs ≠ []) (η B : Rat)
    (u : ι → Rat) (hu : OnSimplex xs u) (gs : List (ι → Rat)) (x : ι → Rat)
    (bounded : ∀ g ∈ gs, ∀ i ∈ xs, -B ≤ g i ∧ g i ≤ B) :
    2 * η * (fixedGain xs u gs - onlineGain xs η x gs) ≤
      distanceSq xs x u + gs.length * (η * η * ((xs.length : Rat) * B * B)) := by
  induction gs generalizing x with
  | nil =>
    have h := tally_mono xs (f := fun _ => 0) (fun i _ => sq_nonneg (x i - u i))
    rw [tally_const, Rat.mul_zero] at h
    change 2 * η * (0 - 0) ≤ distanceSq xs x u + 0 * _
    simpa only [distanceSq, Rat.sub_self, Rat.mul_zero, Rat.zero_mul, Rat.add_zero] using h
  | cons g gs ih =>
    have a := one_step_energy xs ne η B x u g hu (bounded g (by simp))
    have b := ih (omdStep xs η x g) (fun f hf => bounded f (by simp [hf]))
    simp only [fixedGain, tally, List.map_cons, List.sum_cons, onlineGain, List.length_cons,
      show ((gs.length + 1 : Nat) : Rat) = (gs.length : Rat) + 1 by simp] at *
    grind only

private theorem coord_le_tally {ι : Type u} (xs : List ι) (x : ι → Rat) (hx : ∀ i ∈ xs, 0 ≤ x i) :
    ∀ i ∈ xs, x i ≤ tally xs x := by
  induction xs with
  | nil => simp
  | cons j js ih =>
    have nn := tally_mono js (f := fun _ => 0) (g := x) (fun i hi => hx i (by simp [hi]))
    rw [tally_const, Rat.mul_zero] at nn
    intro i hi
    change x i ≤ x j + tally js x
    rcases List.mem_cons.mp hi with rfl | h
    · grind only
    · have := ih (fun k hk => hx k (by simp [hk])) i h; have := hx j (by simp); grind only

private theorem simplex_diameter_sq {ι : Type u} (xs : List ι) (x u : ι → Rat)
    (hx : OnSimplex xs x) (hu : OnSimplex xs u) :
    distanceSq xs x u ≤ 2 := by
  have row (i) (hi : i ∈ xs) : (x i - u i) * (x i - u i) ≤ x i + u i := by
    have a := coord_le_tally xs x hx.1 i hi; rw [hx.2] at a
    have b := coord_le_tally xs u hu.1 i hi; rw [hu.2] at b
    have := Rat.mul_nonneg (hx.1 i hi) (show 0 ≤ 1 - x i by grind)
    have := Rat.mul_nonneg (hu.1 i hi) (show 0 ≤ 1 - u i by grind)
    have := Rat.mul_nonneg (hx.1 i hi) (hu.1 i hi)
    grind only
  have h := tally_mono xs row
  rw [tally_add, hx.2, hu.2] at h
  change distanceSq xs x u ≤ (1 : Rat) + 1 at h
  exact Rat.le_trans h (by decide +kernel)

/-- Exact computable rational regret bound for Euclidean online mirror descent on the simplex. -/
theorem omd_regret_bound {ι : Type u} (xs : List ι) (ne : xs ≠ []) (η B : Rat) (hη : 0 < η)
    (x u : ι → Rat) (hx : OnSimplex xs x) (hu : OnSimplex xs u) (gs : List (ι → Rat))
    (bounded : ∀ g ∈ gs, ∀ i ∈ xs, -B ≤ g i ∧ g i ≤ B) :
    fixedGain xs u gs - onlineGain xs η x gs ≤
      (2 + gs.length * (η * η * ((xs.length : Rat) * B * B))) / (2 * η) := by
  have h := regret_energy xs ne η B u hu gs x bounded
  have d := simplex_diameter_sq xs x u hx hu
  have pos : 0 < 2 * η := by grind only
  rw [← Rat.not_lt, Rat.div_lt_iff pos, Rat.not_lt]
  grind only

/-- `O(√T)` computable regret guarantee using integer square-root step size `η = 1 / (⌊√T⌋ + 1)`. -/
theorem omd_sqrt_regret {ι : Type u} (xs : List ι) (ne : xs ≠ []) (B : Rat)
    (x u : ι → Rat) (hx : OnSimplex xs x) (hu : OnSimplex xs u) (gs : List (ι → Rat))
    (bounded : ∀ g ∈ gs, ∀ i ∈ xs, -B ≤ g i ∧ g i ≤ B) :
    let n : Rat := gs.length.sqrt.succ
    fixedGain xs u gs - onlineGain xs (1 / n) x gs ≤ n * (2 + (xs.length : Rat) * B * B) / 2 := by
  intro n
  have np : 0 < n := Rat.natCast_pos.mpr (Nat.zero_lt_succ _)
  let η : Rat := 1 / n
  have cancel : η * n = 1 := Rat.div_mul_cancel (Rat.ne_of_gt np)
  have d := simplex_diameter_sq xs x u hx hu
  have h := regret_energy xs ne η B u hu gs x bounded
  let r := fixedGain xs u gs - onlineGain xs η x gs
  let k := (xs.length : Rat) * B * B
  have kp : 0 ≤ k := by
    have nn : 0 ≤ (xs.length : Rat) := Rat.natCast_nonneg
    have := Rat.mul_nonneg nn (sq_nonneg B); dsimp [k]; grind only
  have step : 0 ≤ η * η * k := Rat.mul_nonneg (sq_nonneg η) kp
  have size : (gs.length : Rat) ≤ n * n := by
    have sz := Rat.natCast_le_natCast.mpr (Nat.le_of_lt (Nat.lt_succ_sqrt gs.length))
    rwa [Rat.natCast_mul] at sz
  have b := Rat.mul_le_mul_of_nonneg_right size step
  have simpSq : (n * n) * (η * η * k) = k := by
    rw [show n * n * (η * η * k) = (η * n) * (η * n) * k by grind only, cancel]; grind only
  rw [simpSq] at b
  change 2 * η * r ≤ distanceSq xs x u + gs.length * (η * η * k) at h
  have h1 := Rat.mul_le_mul_of_nonneg_right (show 2 * η * r ≤ 2 + k by grind only) (Rat.le_of_lt np)
  rw [show 2 * η * r * n = 2 * r * (η * n) by grind only, cancel] at h1
  change r ≤ n * (2 + k) / 2
  rw [← Rat.not_lt, Rat.div_lt_iff (by decide +kernel), Rat.not_lt]; grind only

end SlopMath.Roots.OnlineOpt
