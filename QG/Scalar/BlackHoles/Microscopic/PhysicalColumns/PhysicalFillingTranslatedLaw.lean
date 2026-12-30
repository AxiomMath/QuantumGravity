import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingMomentumLaw

/-! The measured pairing of two independent restorations of one masked band product. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Spectral
open QG.Recognition hiding cut
open scoped InnerProductSpace MeasureTheory

namespace QG.Scalar.Microscopic.PhysicalFillingMomentumLaw

open BandFockProduct (InRegion join)
open PhysicalFillingCentreCut (cut symbol symbol_bb unitMask norm_unitMask_le)
open QG.Scalar.Binding.PressureFillingFinalWindow (bodySpatial)
open private bodySpatial_measurable planar_character from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingMomentumLaw
open private restoreMultiplier_borel from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonResidualSupport

variable {c : Constants} {x : Realized c}

def phasedMask (σ : ℝ) (X p : Space3) : ℂ := cis (-⟪X, p⟫_ℝ) * unitMask (σ⁻¹ • p)

def crossWeight (σ : ℝ) (X Y p : Space3) : ℂ := star (phasedMask σ X p) * phasedMask σ Y p

theorem phasedMask_borel (σ : ℝ) (X : Space3) : IsBoundedBorel (phasedMask σ X) := by
  refine ⟨?_, 1, ?_⟩
  · unfold phasedMask cis
    have hphase : Continuous (fun p : Space3 => Complex.exp (Complex.I * ↑(-⟪X, p⟫_ℝ))) := by
      fun_prop
    have hs : Continuous (fun p : Space3 => σ⁻¹ • p) :=
      (continuous_id : Continuous (id : Space3 → Space3)).const_smul (σ⁻¹)
    exact hphase.measurable.mul
      (PhysicalFillingCentreCut.unitMask_smooth.continuous.comp hs).measurable
  · intro p
    rw [phasedMask, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]
    exact norm_unitMask_le _

theorem crossWeight_borel (σ : ℝ) (X Y : Space3) : IsBoundedBorel (crossWeight σ X Y) :=
  bbMul (bbStar (phasedMask_borel σ X)) (phasedMask_borel σ Y)

theorem norm_crossWeight_le (σ : ℝ) (X Y p : Space3) : ‖crossWeight σ X Y p‖ ≤ 1 := by
  rw [crossWeight, norm_mul, norm_star]
  have hZ (Z : Space3) : ‖phasedMask σ Z p‖ ≤ 1 := by
    rw [phasedMask, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]
    exact norm_unitMask_le _
  simpa only [one_mul] using mul_le_mul (hZ X) (hZ Y) (norm_nonneg _) zero_le_one

theorem crossWeight_support {σ : ℝ} (hσ : 0 < σ) (X Y : Space3) {p : Space3}
    (h : crossWeight σ X Y p ≠ 0) : ‖p‖ ≤ σ := by
  have hMask : unitMask (σ⁻¹ • p) ≠ 0 := by
    intro hz
    exact h (by simp [crossWeight, phasedMask, hz])
  have hp := PhysicalFillingCentreCut.unitMask_support hMask
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le),
    ← div_eq_inv_mul, div_lt_iff₀ hσ, one_mul] at hp
  exact hp.le

def cutRestore (σ : ℝ) (X : Space3) : Op x.H := restore x 0 X * cut x σ

private theorem cutRestore_bounded (σ : ℝ) (X : Space3) (v : x.H.E) :
    cutRestore (x := x) σ X v = x.F.charge.bounded (phasedMask σ X ∘ bodySpatial c) v := by
  change x.F.charge.bounded _ (x.F.charge.bounded (symbol c σ) v) = _
  rw [boundedMul _ (restoreMultiplier_borel (c := c) 0 X) (symbol_bb c σ)]
  congr 2
  funext q
  have h := planar_character (c := c) (-X) q
  rw [neg_neg, inner_neg_right, real_inner_comm X (bodySpatial c q)] at h
  change (forward 1 0 (q.1 / c.mass) * cis (-⟪X, q.2⟫_ℝ / c.mass)) *
    unitMask (σ⁻¹ • bodySpatial c q) =
      cis (-⟪X, bodySpatial c q⟫_ℝ) * unitMask (σ⁻¹ • bodySpatial c q)
  rw [← h, cis, mul_comm Complex.I]

/-- The cross pairing measures both phases on the same total momentum. -/
theorem cutRestore_diag (σ : ℝ) (X Y : Space3) (v : x.H.E) :
    ⟪cutRestore (x := x) σ X v, cutRestore (x := x) σ Y v⟫_ℂ =
      ∫ p, crossWeight σ X Y p ∂momentumLaw v := by
  have hTest (Z : Space3) : IsBoundedBorel (phasedMask σ Z ∘ bodySpatial c) := by
    obtain ⟨hm, C, hC⟩ := phasedMask_borel σ Z
    exact ⟨hm.comp (bodySpatial_measurable c), C, fun p => hC _⟩
  rw [cutRestore_bounded, cutRestore_bounded, boundedPair _ (hTest X) (hTest Y),
    boundedDiag _ (bbMul (bbStar (hTest X)) (hTest Y)), momentumLaw,
    integral_map (bodySpatial_measurable c).aemeasurable (crossWeight_borel σ X Y).1.aestronglyMeasurable]
  rfl

theorem cutRestore_join_diag {V : Set Space3} (hV : MeasurableSet V) {f T : x.H.E}
    (hf : InRegion x Vᶜ f) (hT : InRegion x V T) (σ : ℝ) (X Y : Space3) :
    ⟪cutRestore (x := x) σ X (join hV hf hT), cutRestore (x := x) σ Y (join hV hf hT)⟫_ℂ =
      ∫ p, ∫ a, crossWeight σ X Y (p + a) ∂momentumLaw T ∂momentumLaw f := by
  rw [cutRestore_diag, join_momentumLaw hV hf hT]
  exact integral_conv ((integrable_const (1 : ℝ)).mono
    (crossWeight_borel σ X Y).1.aestronglyMeasurable
    (ae_of_all _ fun p => by simpa only [norm_one] using norm_crossWeight_le σ X Y p))

end QG.Scalar.Microscopic.PhysicalFillingMomentumLaw
