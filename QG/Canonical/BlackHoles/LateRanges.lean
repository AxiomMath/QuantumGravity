import QG.ScalarModel.BlackHoles.Placement
import QG.Canonical.BlackHoles.HighClock

/-! Volume V, `Two frequencies of the translating field`, `A digit with a recoiling
carrier` and `A place for the unused states`. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Classical

namespace QG.Canonical.LateRanges
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}
variable {b : Radius} {p : Body.Calibration b}

/-- Both signs on the whole joined block, in the translated coordinates.
The original mass read uses an additional projection on the other leg. -/
def lateBlock (d : BH.HighClock x f J) (j : ℕ) (v : x.H.E) : x.H.E :=
  if d.s.floor ≤ j then
    let P := d.line.X.P {z | 3 * Δ d.s j < |z|}
    let u := (d.put j).toContinuousLinearMap.adjoint (f.placement (f.binding v))
    f.binding.symm (f.placement.symm (d.put j ((d.join j).right.pull P u)))
  else 0

/-- A translated input supported past the cutoff of either signed
contraction in Volume V. The line coordinate is `x = λ u`. -/
def pastTrim (d : BH.HighClock x f J) (j : ℕ) (v : x.H.E) : Prop :=
  let P := d.line.X.P {z | clockSpeed d.s j * (r j)^4 ≤ |z|}
  let u := (d.put j).toContinuousLinearMap.adjoint (f.placement (f.binding v))
  (d.join j).right.pull P u = u

/-- `image` is the pullback of the full late projection by `X_b`.
The good term is obtained by `M.moving`, and the old defect lives
on five- or six-scalar strips of ordinary energy of order `r^(5/3)`. -/
structure OldImage (M : Body.Assignment f p) (Q : ℕ → Op x.H) where
  image : Op x.H
  projection : Body.project image
  original : ∀ v, HasSum (fun j => Q j v) (f.occupied (image (f.occupied.symm v)))
  disjointFixed : M.fixed * image = 0
  good : M.P true * image = M.moving * image
  lower : ℕ → ℝ
  price : ∃ C > (0:ℝ), ∀ j,
    |lower j - (Body.kappa p true)^(-8/3:ℝ) * (r j)^(5/3:ℝ) / 25| ≤ C
  defect : ∀ j v, ScalarModel.BH.IdleLaw.copyRange x (lower j)
    ((1-M.moving) (f.occupied.symm (Q j v)))

variable {M : Body.Assignment f p} {Q : ℕ → Op x.H} (D : OldImage M Q)

theorem OldImage.onBlock (late : ∀ j, Body.project (Q j))
    (apart : Pairwise (fun i j => Q i * Q j = 0)) (j : ℕ) (v : x.H.E) :
    D.image (f.occupied.symm (Q j v)) = f.occupied.symm (Q j v) := by
  have hh : HasSum (fun i => Q i (Q j v)) (Q j (Q j v)) := by
    apply hasSum_single j
    intro i hn
    simpa only [mul_apply_eq_comp, Function.comp_apply, zero_apply] using
      congrArg (fun P : Op x.H => P v) (apart hn)
  have same := (D.original (Q j v)).unique hh
  apply f.occupied.injective
  rw [same, LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (fun P : Op x.H => P v) (late j).2

end QG.Canonical.LateRanges
