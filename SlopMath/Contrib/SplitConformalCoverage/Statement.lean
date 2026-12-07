import SlopMath.Roots.OnlineOpt

namespace SlopMath.Contrib.SplitConformalCoverage

open SlopMath.Roots.OnlineOpt

/-- The `(r + 1)`-st order statistic of a list of rational nonconformity scores (`none` = `+∞`). -/
def quantile (calibration : List Rat) (r : Nat) : Option Rat :=
  (calibration.mergeSort (· ≤ ·))[r]?

/-- Whether score `y` is covered by the conformal quantile threshold `q`. -/
def covered (q : Option Rat) (y : Rat) : Bool :=
  match q with
  | none => true
  | some z => decide (y ≤ z)

/-- Exact finite-sample leave-one-out split conformal coverage rate over exchangeable scores `s`. -/
def splitCoverage (s : List Rat) (r : Nat) : Rat :=
  tally (List.finRange s.length)
    (fun i => if covered (quantile (s.eraseIdx i.val) r) s[i] then 1 else 0) / s.length

/-- Statement: Distribution-free finite-sample split conformal coverage is at least `(r + 1) / n`
for every rank `r < s.length`. -/
def stmt_split_conformal_coverage : Prop :=
  ∀ (s : List Rat) (r : Nat),
    r < s.length →
    ((r + 1 : Nat) : Rat) / s.length ≤ splitCoverage s r

end SlopMath.Contrib.SplitConformalCoverage
