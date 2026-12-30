import QG.Scalar.Geometry.Normalization.PriorGaussianWickMean
import QG.Scalar.Geometry.Normalization.RecenterShear
import QG.Boson.Difference

/-! The commuting cut correction uses the same signed covariance contraction
as the recentering displacement. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration

variable {c : Constants} {p : Prior} {n : ℕ} {S₀ : Tangent}

/-- The cut Wick contraction and the prescribed recentering use the
same signed covariance directions at the same physical dilation. -/
theorem calibration_wickContraction_eq (x : Realized c) (E : Shear c)
    (hcut : E.cut = x.θ.boundary.cut.cut) (D : Difference p n S₀)
    {R : ℝ} (hL : 0 < length c R) {f : Amp} (hf : Annular f) :
    let d := shift (dilate (length c R) f)
    (∑ i, D.weight i *
      (E.form d).B (shift (dilate (length c R) (D.dir i)))
        (shift (dilate (length c R) (D.dir i)))) = D.contract (fun v => shearPair x R v f) := by
  intro d
  unfold Difference.contract
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [shearPair_eq_trilinear x E hcut hL (D.regular i).1 hf.1, E.form_B]
  let u := shift (dilate (length c R) (D.dir i))
  rw [E.swap₁ d u u, E.swap₂ u d u]

/-- The limits of the physical cut cylinder means identify the exact
recentered signal. The macroscopic amplitude is held fixed and the
white-coordinate prefix tends to infinity on the same ordinary state. -/
theorem calibration_wickRecentering (x : Realized c) (E : Shear c)
    (hcut : E.cut = x.θ.boundary.cut.cut) (F : Sectors x.H) (b : WhiteBasis)
    (D : Difference p n S₀) (ρ : State x.H) {R : ℝ} (hL : 0 < length c R)
    (hρ : ∀ f, Amplitude f →
      ρ.read (unitaryOp (F.displacement (dilate (length c R) f))) =
        Complex.exp (-(gaussian p n S₀ f / 2 : ℝ) : ℂ))
    {s f : Amp} (hs : recentered D x R s) (hf : Annular f) :
    let d := shift (dilate (length c R) f)
    Tendsto (fun k =>
      (∫ z, (E.form d).poly b k z ∂QG.Witness.stateLaw ρ (F.joint b k)) / c.hbar)
      atTop (𝓝 (signal s f + (E.form d).r / c.hbar)) := by
  intro d
  have h := (PriorGaussian.white_prior_wickMean_tendsto F D ρ hL b hρ (E.form d)).div_const c.hbar
  rw [calibration_wickContraction_eq x E hcut D hL hf, add_div, ← hs.2.2 f hf] at h
  exact h

end QG.Scalar.Geometry
