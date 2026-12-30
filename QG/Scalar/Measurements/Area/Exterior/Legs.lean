import QG.Scalar.Measurements.Area.Exterior.LegProfile
import QG.Scalar.Measurements.Area.LowBlock.Support

/-! Real-frame packets for the physical first and second shell windows. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Boson.TensorTests
open QG.Scalar.Measurements.Area.LowBlock QG.Scalar.Binding.ReceiptWickExteriorSlice

namespace QG.Scalar.Measurements.Area.Exterior

open private dilate_congr_amp dilate_real_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private legProfile_realSection from QG.Scalar.Measurements.Area.Exterior.LegProfile

variable {t : ℝ} {d : ℕ}

/-- Pull the unit-scale profile to radius t by the white-frame isometry. -/
def shellLeg (ht : 0 < t) (o : Option Component) (m : CartIndex d) : realFrameSpace :=
  dilationFrame (inv_pos.mpr ht) (legAtOne o m)

private theorem shell_normalization (ht : 0 < t) :
    t⁻¹ ^ (3/2 : ℝ) = (t * Real.sqrt t)⁻¹ := by
  rw [Real.inv_rpow ht.le, Real.sqrt_eq_rpow,
    show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add ht, Real.rpow_one]

/-- The Fourier representative with its three-dimensional L² normalization. -/
theorem shellLeg_frameRep (ht : 0 < t) (o : Option Component) (m : CartIndex d) :
    frameRep (shellLeg ht o m) =ᵐ[volume] fun x i =>
      ((t * Real.sqrt t)⁻¹ : ℝ) * legProfile o m (t⁻¹ • x) i := by
  refine (dilationFrame_rep _ _).trans
    ((dilate_congr_amp (inv_pos.mpr ht) (legAtOne_frameRep o m)).trans ?_)
  exact ae_of_all _ fun x => by funext i; rw [dilate, shell_normalization ht]

theorem shellLeg_realSection (ht : 0 < t) (o : Option Component) (m : CartIndex d) :
    RealSection (fun x i => ((t * Real.sqrt t)⁻¹ : ℝ) * legProfile o m (t⁻¹ • x) i) := by
  have h : dilate t⁻¹ (legProfile o m) = fun x i =>
      ((t * Real.sqrt t)⁻¹ : ℝ) * legProfile o m (t⁻¹ • x) i := by
    funext x i
    rw [dilate, shell_normalization ht]
  rw [← h]
  exact dilate_real_amp (inv_pos.mpr ht) (legProfile_realSection o m)

theorem shellLeg_inBand (ht : 0 < t) (o : Option Component) (m : CartIndex d) :
    InBand t (shellLeg ht o m) := by
  filter_upwards [shellLeg_frameRep ht o m] with x hx hne
  have hprofile : legProfile o m (t⁻¹ • x) ≠ 0 := by
    intro hz
    apply hne
    rw [hx, hz]
    funext i
    simp
  have hb := bandCore_smul ht (legProfile_memBand hprofile)
  simpa only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] using hb

theorem shellLeg_markedBand (ht : 0 < t) (m : CartIndex d) :
    MarkedBand t (shellLeg ht none m) := by
  refine ⟨?_, shellLeg_inBand ht none m⟩
  filter_upwards [shellLeg_frameRep ht none m] with x hx i j
  rw [hx]
  simp [legProfile, screenCoordinate, sc, tt]

theorem shellLeg_norm (ht : 0 < t) (o : Option Component) (m : CartIndex d) :
    ‖shellLeg ht o m‖ = ‖legAtOne o m‖ :=
  (dilationFrame (inv_pos.mpr ht)).norm_map _

theorem shellLeg_undoDilation (ht : 0 < t) (o : Option Component) (m : CartIndex d) :
    dilationFrame ht (shellLeg ht o m) = legAtOne o m := by
  apply Subtype.ext
  apply frameRep_ext
  refine (dilationFrame_rep ht _).trans
    ((dilate_congr_amp ht (dilationFrame_rep (inv_pos.mpr ht) _)).trans ?_)
  rw [dilate_compose ht (inv_pos.mpr ht), mul_inv_cancel₀ ht.ne']
  exact ae_of_all _ fun x => by
    funext i
    simp only [dilate, Real.one_rpow, Complex.ofReal_one, one_smul, one_mul]

theorem shellLeg_norm_le : ∃ C > 0, ∀ {t : ℝ} (ht : 0 < t) (o : Option Component)
    {d : ℕ} (m : CartIndex d), ‖shellLeg ht o m‖ ≤ C * (2 : ℝ)^(3*d) := by
  obtain ⟨C, hC, h⟩ := legAtOne_norm_le
  refine ⟨C, hC, ?_⟩
  intro t ht o d m
  exact (shellLeg_norm ht o m).trans_le (h o m)

end QG.Scalar.Measurements.Area.Exterior
