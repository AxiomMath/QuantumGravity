import QG.Scalar.Laboratory.Communication.Apertures.BandRead
import QG.Scalar.Laboratory.Controls.LabFramePlancherel

/-! The position profile of an arbitrary integrable L² momentum read,
before any restriction to the selected carrier. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab
open private FrameEuclidean frameCoordinates frameCoordinates_preserving frameCoordinates_inner
  frame_fourierInv_ae_eq_Lp frame_toLp_norm_sq frame_rescale_integral
  from QG.Scalar.Laboratory.Controls.LabFramePlancherel

variable {c₀ : Constants} {x : Realized c₀}

private theorem bandProfile_formula (c : Constants) (j : ℕ) (u : Forty → x.H.E)
    (X : FrameEuclidean) :
    bandProfile c j u (frameCoordinates X) =
      (physicalS j * c.length / (2 * Real.pi)) ^ 60 •
        𝓕⁻ (u ∘ frameCoordinates) ((physicalS j * c.length / (2 * Real.pi)) • X) := by
  let q := physicalS j * c.length / (2 * Real.pi)
  change (∫ p, positionRow c (physicalS j) p (frameCoordinates X) • u p) =
    q ^ 60 • 𝓕⁻ (u ∘ frameCoordinates) (q • X)
  rw [← frameCoordinates_preserving.integral_comp' (f := frameCoordinates),
    Real.fourierInv_eq', ← integral_smul]
  apply integral_congr_ae
  filter_upwards with p
  have hscale : 2 * Real.pi * q = physicalS j * c.length := by
    dsimp [q]
    field_simp [Real.pi_ne_zero]
  have hphase : cis (physicalS j * c.length * ⟪p, X⟫_ℝ) =
      Complex.exp (↑(2 * Real.pi * ⟪p, q • X⟫_ℝ) * Complex.I) := by
    rw [real_inner_smul_right, ← mul_assoc, hscale, cis, mul_comm Complex.I]
  rw [positionRow, frameCoordinates_inner, hphase, mul_smul]
  rfl

/-- The normalized forty-position integral is a Hilbert-valued L²
isometry on arbitrary integrable L² momentum functions. -/
theorem bandProfile_plancherel (c : Constants) (j : ℕ) (u : Forty → x.H.E)
    (h₁ : Integrable u) (h₂ : MemLp u 2 volume) :
    MemLp (bandProfile c j u) 2 volume ∧
      (∫ X, ‖bandProfile c j u X‖ ^ 2) = ∫ p, ‖u p‖ ^ 2 := by
  let q := physicalS j * c.length / (2 * Real.pi)
  have hq : 0 < q := by
    unfold q physicalS Constants.length
    positivity [c.gravity, c.quantum, Real.pi_pos]
  let f := u ∘ frameCoordinates
  have hf₁ : Integrable f :=
    (frameCoordinates_preserving.integrable_comp_emb frameCoordinates.measurableEmbedding).2 h₁
  have hf₂ : MemLp f 2 volume := h₂.comp_measurePreserving frameCoordinates_preserving
  let F : Lp x.H.E 2 (volume : Measure FrameEuclidean) := 𝓕⁻ (hf₂.toLp f)
  have hF : (𝓕⁻ f) =ᵐ[volume] F := frame_fourierInv_ae_eq_Lp hf₁ hf₂
  have hMem : MemLp (𝓕⁻ f) 2 volume := (memLp_congr_ae hF).2 (Lp.memLp F)
  have hEq : (∫ X, ‖𝓕⁻ f X‖ ^ 2) = ∫ X, ‖f X‖ ^ 2 := by
    calc
      _ = ∫ X, ‖F X‖ ^ 2 := integral_congr_ae (hF.mono (fun _ h => by rw [h]))
      _ = ‖F‖ ^ 2 := by rw [← frame_toLp_norm_sq (Lp.memLp F), Lp.toLp_coeFn]
      _ = ‖hf₂.toLp f‖ ^ 2 := by
        change ‖(Lp.fourierTransformₗᵢ FrameEuclidean x.H.E).symm (hf₂.toLp f)‖ ^ 2 = _
        rw [LinearIsometryEquiv.norm_map]
      _ = _ := frame_toLp_norm_sq hf₂
  obtain ⟨hscaled, hscaled_eq⟩ := frame_rescale_integral hq hMem
  have hcomp : bandProfile c j u ∘ frameCoordinates = fun X => q ^ 60 • 𝓕⁻ f (q • X) :=
    funext (bandProfile_formula c j u)
  constructor
  · rw [← hcomp] at hscaled
    have hback := hscaled.comp_measurePreserving (frameCoordinates_preserving.symm (e := frameCoordinates))
    convert hback using 1
    funext X
    exact (congrArg (bandProfile c j u) (frameCoordinates.apply_symm_apply X)).symm
  · rw [← frameCoordinates_preserving.integral_comp' (f := frameCoordinates)
      (g := fun X => ‖bandProfile c j u X‖ ^ 2),
      ← frameCoordinates_preserving.integral_comp' (f := frameCoordinates)
      (g := fun p => ‖u p‖ ^ 2)]
    change (∫ X, ‖(bandProfile c j u ∘ frameCoordinates) X‖ ^ 2) = ∫ p, ‖f p‖ ^ 2
    rw [hcomp, hscaled_eq, hEq]

/-- The L² class with the literal normalized position read as representative. -/
def bandProfileLp (c : Constants) (j : ℕ) (u : Forty → x.H.E)
    (h₁ : Integrable u) (h₂ : MemLp u 2 volume) : FrameSpace x.H :=
  (bandProfile_plancherel c j u h₁ h₂).1.toLp _

theorem bandProfileLp_ae_eq (c : Constants) (j : ℕ) (u : Forty → x.H.E)
    (h₁ : Integrable u) (h₂ : MemLp u 2 volume) :
    (⇑(bandProfileLp c j u h₁ h₂)) =ᵐ[volume] bandProfile c j u :=
  (bandProfile_plancherel c j u h₁ h₂).1.coeFn_toLp

theorem bandProfileLp_norm_sq (c : Constants) (j : ℕ) (u : Forty → x.H.E)
    (h₁ : Integrable u) (h₂ : MemLp u 2 volume) :
    ‖bandProfileLp c j u h₁ h₂‖ ^ 2 = ∫ p, ‖u p‖ ^ 2 :=
  (frame_toLp_norm_sq (bandProfile_plancherel c j u h₁ h₂).1).trans
    (bandProfile_plancherel c j u h₁ h₂).2

end QG.Scalar.Measurements.Laboratory
