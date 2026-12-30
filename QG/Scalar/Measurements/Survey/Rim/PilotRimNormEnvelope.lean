import QG.Scalar.Measurements.Survey.Rim.PilotRimCarrier
import QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensorBank

/-! Uniform literal sine tensor profiles at the stationary resolution. -/

noncomputable section
open Set Metric MeasureTheory QG.ScalarModel
open scoped SchwartzMap

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission
open private complexify_zero_off seminorm_complex_smul grazingPhaseCoefficient_norm grazingCarrierPhase_norm'
  from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensorBank
open private complexify from QG.Boson.Labels.Fourier

set_option autoImplicit false

/-- The literal tensor with the scalar standing wave and the book's
reciprocal normalization at `w = 1`. -/
def pilotRimTensor (χ : ContDiffBump (0 : Space3)) (y p : Space3)
    {r : ℝ} (hr : 0 < r) (K : ℝ)
    (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖) : TT :=
  grazingLiteralTT χ pilotRimTest (isCompact_closedBall 0 1)
    (fun _ hq => pilotRimTest_zero_off hq) y p hr K 1 true hAnn

/-- Undo the normalization applied by the literal tensor definition. -/
def pilotRimUnnormalized (χ : ContDiffBump (0 : Space3)) (y p : Space3)
    {r : ℝ} (hr : 0 < r) (K : ℝ)
    (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖) : TT :=
  (r * Real.sqrt r * K^3) • pilotRimTensor χ y p hr K hAnn

/-- For `w = 1`, the phase envelopes have an order-independent
choice of tensor and no inverse radius prefactor in their seminorms. -/
theorem pilotRimTensor_envelopes (χ : ContDiffBump (0 : Space3)) (Z : ℝ) :
    ∃ S : ℕ × ℕ → ℝ, (∀ q, 0 ≤ S q) ∧ ∀ (y p : Space3) {r K : ℝ},
      ‖y‖ ≤ Z → ‖p‖ = K → (hr : 0 < r) →
      r ≤ 1 → 0 < K → 1 ≤ K*r →
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖) →
      let f := pilotRimTensor χ y p hr K hAnn
      ∃ ePlus eMinus : Axis → Axis → 𝓢(Space3, ℂ),
        (∀ i j q, schwartzSeminormFamily ℝ Space3 ℂ q (ePlus i j) ≤ S q) ∧
        (∀ i j q, schwartzSeminormFamily ℝ Space3 ℂ q (eMinus i j) ≤ S q) ∧
        ∀ i j x, (f.val i j (y + r • x) : ℂ) =
          (((r * Real.sqrt r)⁻¹ : ℝ) : ℂ) * (grazingCarrierPhase p (r • x) * ePlus i j x +
            grazingCarrierPhase (-p) (r • x) * eMinus i j x) := by
  let H := closedBall (0 : Space3) 1
  have hH : IsCompact H := isCompact_closedBall 0 1
  have hb : ∀ x ∉ H, pilotRimTest x = 0 := fun _ => pilotRimTest_zero_off
  obtain ⟨S,hS,hBound⟩ := grazingTensorEnvelope_uniform χ (complexify pilotRimTest)
    hH (complexify_zero_off pilotRimTest hb) Z 1
  refine ⟨S,hS,?_⟩
  intro y p r K hy hp hr hr₁ hK hKr hAnn f
  let e (negative : Bool) (k : Space3) (i j : Axis) :=
    ((((1⁻¹ : ℝ) : ℂ) * grazingPhaseCoefficient true negative * grazingCarrierPhase k y) •
      grazingTensorEnvelope χ i j (complexify pilotRimTest) hH (complexify_zero_off pilotRimTest hb)
        (grazingEnvelopeParameters y k r K))
  have hEnv (negative : Bool) (k : Space3) (hk : ‖k‖ = K) (i j : Axis) (q : ℕ × ℕ) :
      schwartzSeminormFamily ℝ Space3 ℂ q (e negative k i j) ≤ S q := by
    have hP : ‖((1⁻¹ : ℝ) : ℂ) * grazingPhaseCoefficient true negative * grazingCarrierPhase k y‖ ≤ 1 := by
      simpa only [inv_one,Complex.ofReal_one,one_mul,norm_mul,grazingCarrierPhase_norm',mul_one]
        using grazingPhaseCoefficient_norm true negative
    refine (seminorm_complex_smul q _ _).trans ?_
    exact (mul_le_of_le_one_left (by positivity) hP).trans
      (hBound y k hy (by simp [hk]) hr hr₁ hK hKr i j q)
  refine ⟨e false p,e true (-p),hEnv false p hp,hEnv true (-p) ((norm_neg p).trans hp),?_⟩
  intro i j x
  rw [show (f.val i j (y+r • x) : ℂ) =
    grazingRawRealTensorComponent χ i j pilotRimTest y p r K 1 true (y+r • x) from
      grazingLiteralTT_component χ pilotRimTest hH hb y p hr K 1 true hAnn i j _]
  exact grazingRawRealTensorComponent_modulated χ i j pilotRimTest hH hb y p hr hK true x

/-- Pointwise upper bound on the literal tensor after multiplying out
the support-volume normalization. -/
theorem pilotRimTensor_upper (χ : ContDiffBump (0 : Space3)) (Z : ℝ) :
    ∃ C ≥ 0, ∀ (y p : Space3) {r K : ℝ},
      ‖y‖ ≤ Z → ‖p‖ = K → (hr : 0 < r) →
      r ≤ 1 → 0 < K → 1 ≤ K*r →
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖) →
      ∀ i j x, ‖(r * Real.sqrt r) * (pilotRimTensor χ y p hr K hAnn).val i j x‖ ≤ C := by
  obtain ⟨S,hS,hEnv⟩ := pilotRimTensor_envelopes χ Z
  refine ⟨2*S (0,0),mul_nonneg (by norm_num) (hS _),?_⟩
  intro y p r K hy hp hr hr₁ hK hKr hAnn i j x
  obtain ⟨ePlus,eMinus,hPlus,hMinus,h⟩ := hEnv y p hy hp hr hr₁ hK hKr hAnn
  let u : Space3 := r⁻¹ • (x-y)
  have hx : y+r • u = x := by
    dsimp [u]
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_sub_cancel]
  have hSP (e : 𝓢(Space3, ℂ)) (he : schwartzSeminormFamily ℝ Space3 ℂ (0,0) e ≤ S (0,0)) :
      ‖e u‖ ≤ S (0,0) := by
    have hE : ‖e u‖ ≤ schwartzSeminormFamily ℝ Space3 ℂ (0,0) e := by
      change ‖e u‖ ≤ SchwartzMap.seminorm ℝ 0 0 e
      simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul] using
        SchwartzMap.le_seminorm ℝ 0 0 e u
    exact hE.trans he
  rw [← Complex.norm_real,Complex.ofReal_mul,← hx,h i j u]
  have hR : (↑(r*Real.sqrt r) : ℂ) * ↑((r*Real.sqrt r)⁻¹) = 1 := by
    rw [← Complex.ofReal_mul,mul_inv_cancel₀ (mul_pos hr (Real.sqrt_pos.mpr hr)).ne',
      Complex.ofReal_one]
  rw [← mul_assoc,hR,one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,grazingCarrierPhase_norm',grazingCarrierPhase_norm',one_mul,one_mul,two_mul]
  exact add_le_add (hSP _ (hPlus i j _)) (hSP _ (hMinus i j _))

end QG.Scalar.Measurements.Stations
