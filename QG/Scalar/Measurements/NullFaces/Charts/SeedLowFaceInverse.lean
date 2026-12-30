import QG.Scalar.Measurements.NullFaces.Charts.SeedLowVolterra

/-! The original curved scalar monopole and dipole reads on a strict seed face. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Dlow Param Seed)
open QG.Canonical.Null
open scoped ContDiff Interval Topology

namespace QG.Scalar.Laboratory

open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private lowCut_integral_smooth from QG.Scalar.Measurements.NullFaces.Charts.SeedLowVolterra

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}

private theorem SeedDiamondRawInputs.lowFace_coefficients
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (hStrict : Strict (E.realize hχ hz) B true) :
    let D := E.realize hχ hz
    let G r := r * φu D r
    ∀ r ∈ Ioc 0 D.rim,
      (ContDiffAt ℝ ∞ G r ∧ G r ≠ 0) ∧
      (ContDiffAt ℝ ∞ (c₁ D) r ∧ c₁ D r ≠ 0) ∧
      (ContDiffAt ℝ ∞ (lowW D) r ∧ lowW D r ≠ 0) := by
  intro D G r hr
  have hP := E.open_u.prod E.open_s
  have hAt := hP.mem_nhds (show (0,r) ∈ E.U ×ˢ E.S from ⟨E.zero_u,E.arc ⟨hr.1.le,hr.2⟩⟩)
  have hLine : ContDiffAt ℝ ∞ (fun s : ℝ => ((0 : ℝ),s)) r := contDiffAt_const.prodMk contDiffAt_id
  obtain ⟨hU,hF⟩ := seedUpper_sliceSmooth hP E.fields.smooth.2.2
  have hU' : ContDiffAt ℝ ∞ (φu D) r := (hU.contDiffAt hAt).comp r hLine
  have hF' : ContDiffAt ℝ ∞ (φr D) r := (hF.contDiffAt hAt).comp r hLine
  have hK : ContDiffAt ℝ ∞ (fun s => D.k (0,s)) r :=
    (E.fields.smooth.1.contDiffAt hAt).comp r hLine
  have hV : ContDiffAt ℝ ∞ (fun s => D.V (0,s)) r :=
    (E.fields.smooth.2.1.contDiffAt hAt).comp r hLine
  have hId : ContDiffAt ℝ ∞ (fun s : ℝ => s) r := contDiffAt_id
  have hG : ContDiffAt ℝ ∞ G r := hId.mul hU'
  have hC : ContDiffAt ℝ ∞ (c₁ D) r := (hId.pow 2).mul hF'
  have hW : ContDiffAt ℝ ∞ (lowW D) r := by
    have hFirst : ContDiffAt ℝ ∞ (fun s => 2/c.gamma * ((2+1)*s*D.k (0,s)-3*D.V (0,s))) r :=
      contDiffAt_const.mul (((contDiffAt_const.mul hId).mul hK).sub (contDiffAt_const.mul hV))
    have hSecond : ContDiffAt ℝ ∞ (fun s => 2/4 * D.V (0,s)*s^2*(φr D s)^2) r :=
      ((contDiffAt_const.mul hV).mul (hId.pow 2)).mul (hF'.pow 2)
    exact (hFirst.add hSecond).sub ((hC.mul hId).mul hU')
  obtain ⟨hu,hf,hw⟩ := (hStrict.2 r hr).1 (by decide)
  have hPos : 0 < B⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hStrict.1)
  refine ⟨⟨hG,mul_ne_zero hr.1.ne' (abs_pos.mp (hPos.trans_le hu))⟩,
    ⟨hC,mul_ne_zero (pow_ne_zero 2 hr.1.ne') (abs_pos.mp (hPos.trans_le hf))⟩,⟨hW,?_⟩⟩
  exact fun h => (abs_pos.mp (hPos.trans_le hw)) (by rw [h,zero_div])

private theorem affine_lowCut_zero {D : Diamond e b z} {F : ℝ → ℝ} {r : ℝ}
    (hr : r ∈ Ioc 0 D.rim) (hF : F =ᶠ[𝓝 (D.affine r)] 0) :
    (fun s => F (D.affine s)) =ᶠ[𝓝 r] 0 :=
  hF.comp_tendsto (((D.chart.2.2.2 (0,r) (D.chart.2.1 hr)).2.2.2.1 rfl).continuousAt.tendsto)

/-- The regular affine clock of this very face pulls affine tests back to
signed areal tests, including the empty vertex collar. -/
theorem SeedDiamondRawInputs.affine_lowCutTest
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {F : ℝ → ℝ} (hF : LowCutTest (E.realize hχ hz).B F) :
    let D := E.realize hχ hz
    LowCutTest D.rim (fun r => F (D.affine r)) := by
  intro D
  have hK (r : ℝ) (hr : r ∈ Icc 0 D.rim) : ContDiffAt ℝ ∞ (fun s => D.k (0,s)) r := by
    have hAt := (E.open_u.prod E.open_s).mem_nhds (show (0,r) ∈ E.U ×ˢ E.S from ⟨E.zero_u,E.arc hr⟩)
    have hLine : ContDiffAt ℝ ∞ (fun s : ℝ => ((0 : ℝ),s)) r := contDiffAt_const.prodMk contDiffAt_id
    exact (E.fields.smooth.1.contDiffAt hAt).comp r hLine
  have hAff (r : ℝ) (hr : r ∈ Icc 0 D.rim) : ContDiffAt ℝ ∞ D.affine r :=
    (lowCut_integral_smooth E.rim_pos hK r hr).1
  have h0 : (0 : ℝ) ∈ Icc 0 D.rim := ⟨le_rfl,E.rim_pos.le⟩
  have hR : D.rim ∈ Icc 0 D.rim := ⟨E.rim_pos.le,le_rfl⟩
  constructor
  · have hCont := (hAff 0 h0).continuousAt.tendsto
    rw [D.ends.1] at hCont
    exact hF.1.comp_tendsto hCont
  · intro r hr
    have hr' := Ioc_subset_Icc_self hr
    have hPos := D.affineClock.2.1 h0 hr' hr.1
    have hEnd := D.affineClock.2.1.monotoneOn hr' hR hr.2
    rw [D.ends.1] at hPos
    rw [D.ends.2.1] at hEnd
    exact (hF.2 (D.affine r) ⟨hPos,hEnd⟩).comp r (hAff r hr')

/-- A radial right inverse for the original degree-zero read on a strict
positive face. `H` has the normalization of the scalar input to `evenData`. -/
theorem SeedDiamondRawInputs.curved_monopole_cut_inverse
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (hStrict : Strict (E.realize hχ hz) B true)
    {F : ℝ → ℝ} (hF : LowCutTest (E.realize hχ hz).B F) :
    let D := E.realize hχ hz
    let G := fun r => r * φu D r
    let T := fun r => F (D.affine r)
    ∃ H ζ : ℝ → ℝ, LowCutTest D.rim H ∧ LowCutTest D.rim ζ ∧
      ∀ r ∈ Ioc 0 D.rim, Dlow G H r = F (D.affine r) ∧ H r = T r + G r * ζ r ∧
        HasDerivAt ζ (-2 * deriv T r / G r) r ∧
        (F =ᶠ[𝓝 (D.affine r)] 0 → H r = G r * ζ r ∧ HasDerivAt ζ 0 r) := by
  intro D G T
  have hG (r : ℝ) (hr : r ∈ Ioc 0 D.rim) : ContDiffAt ℝ ∞ G r ∧ G r ≠ 0 :=
    (E.lowFace_coefficients hχ hz hStrict r hr).1
  obtain ⟨hζ,hH,hRead⟩ := lowCut_inverse E.rim_pos hG (E.affine_lowCutTest hχ hz hF)
  refine ⟨_,_,hH,hζ,fun r hr => ⟨(hRead r hr).2,rfl,(hRead r hr).1,?_⟩⟩
  intro hFnear
  have hTnear : T =ᶠ[𝓝 r] 0 := affine_lowCut_zero hr hFnear
  have hT₀ : T r = 0 := hTnear.eq_of_nhds
  have hT' : deriv (fun s => F ((E.realize hχ hz).affine s)) r = 0 := by
    simpa using hTnear.deriv_eq
  refine ⟨?_,by simpa only [hT',mul_zero,zero_div] using (hRead r hr).1⟩
  change T r + G r * _ = G r * _
  rw [hT₀,zero_add]

/-- A radial right inverse for the original degree-one scalar read on a
strict positive face. The recovered functions obey the curved dipole
back-substitution with the original `lowW`, `c₁` and mixed coefficient. -/
theorem SeedDiamondRawInputs.curved_dipole_cut_inverse
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (hStrict : Strict (E.realize hχ hz) B true)
    {F : ℝ → ℝ} (hF : LowCutTest (E.realize hχ hz).B F) :
    let D := E.realize hχ hz
    let C := c₁ D
    let G := fun r => r * φu D r
    let W := lowW D
    let T := fun r => F (D.affine r)
    ∃ H ζ₁ ζ₂ : ℝ → ℝ, LowCutTest D.rim H ∧ LowCutTest D.rim ζ₁ ∧ LowCutTest D.rim ζ₂ ∧
      ∀ r ∈ Ioc 0 D.rim,
        Dlow (fun s => -W s / C s) (Dlow C H) r = F (D.affine r) ∧
        H r = T r + C r * ζ₁ r + G r * ζ₂ r ∧
        HasDerivAt ζ₁ (D.k (0,r)/r^2 * ζ₂ r - G r/C r * (2*C r*deriv T r/W r)) r ∧
        HasDerivAt ζ₂ (2*C r*deriv T r/W r) r ∧
        (F =ᶠ[𝓝 (D.affine r)] 0 → H r = C r * ζ₁ r + G r * ζ₂ r ∧
          HasDerivAt ζ₁ (D.k (0,r)/r^2 * ζ₂ r) r ∧ HasDerivAt ζ₂ 0 r) := by
  intro D C G W T
  have hCoe := E.lowFace_coefficients hχ hz hStrict
  have hW (r : ℝ) (hr : r ∈ Ioc 0 D.rim) : HasDerivAt W
      (C r * deriv G r - deriv C r * G r + D.k (0,r)/r^2*C r^2) r := by
    apply (E.realize_lowPolar_derivative hχ hz hr).congr_deriv
    change C r * deriv G r - deriv C r * G r + r^2 * D.k (0,r) * (φr D r)^2 =
      C r * deriv G r - deriv C r * G r + D.k (0,r) / r^2 * C r ^ 2
    simp only [C,c₁]
    field_simp [hr.1.ne']
  obtain ⟨H,ζ₁,ζ₂,hH,hζ₁,hζ₂,hRead⟩ := lowCut_dipole_inverse E.rim_pos
    (fun r hr => (hCoe r hr).2.1) (fun r hr => (hCoe r hr).1.1)
    (fun r hr => (hCoe r hr).2.2) hW (E.affine_lowCutTest hχ hz hF)
  refine ⟨H,ζ₁,ζ₂,hH,hζ₁,hζ₂,?_⟩
  intro r hr
  obtain ⟨hRead',hHr,hζ₁',hζ₂'⟩ := hRead r hr
  refine ⟨hRead',hHr,hζ₁',hζ₂',?_⟩
  intro hFnear
  have hTnear : T =ᶠ[𝓝 r] 0 := affine_lowCut_zero hr hFnear
  have hT₀ : F ((E.realize hχ hz).affine r) = 0 := hTnear.eq_of_nhds
  have hT' : deriv (fun s => F ((E.realize hχ hz).affine s)) r = 0 := by
    simpa using hTnear.deriv_eq
  exact ⟨by simpa only [hT₀,zero_add] using hHr,
    by simpa only [hT',mul_zero,zero_div,sub_zero] using hζ₁',
    by simpa only [hT',mul_zero,zero_div] using hζ₂'⟩

end QG.Scalar.Laboratory
