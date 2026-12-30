import QG.Scalar.Measurements.Survey.Rim.PilotRimSpectralFrequency
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingRawAngularRate
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularGram

/-! The stationary carrier lies in an odd band at its actual angular scale. -/

noncomputable section
open Set Metric MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Barriers (modes)
open private grazingCross_norm_sq from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSymbol
open private angularTail_smul angularTail_mono from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularGram
open private rim_axis_position rim_axis_momentum from QG.Scalar.Measurements.Survey.Rim.PilotRimSpectralFrequency

set_option autoImplicit false
set_option maxHeartbeats 2300000

private theorem rim_weighted_smul (t : ℝ) (g : TT) (w : Space3 → ℝ) :
    weightedAmp (fourierSlice ((t • g,0) : Slice)) w =
      (t : ℂ) • weightedAmp (fourierSlice (g,0)) w := by
  rw [show ((t • g,0) : Slice) = t • ((g,0) : Slice) by simp, fourierSlice_smul]
  funext k i
  simp only [weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

/-- The auxiliary scale K/ε² leaves both the actual modulation and
the angular center unchanged. Its normalization differs by ε⁻². -/
private theorem rim_tensor_rescale (χ : ContDiffBump (0 : Space3)) (y p : Space3)
    {r Ks ε : ℝ} (hr : 0 < r) (hKs : 0 < Ks) (hε : 0 < ε)
    (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖) :
    pilotRimTensor χ y p hr (Ks*ε^2) hAnn = (ε^2)⁻¹ •
      grazingLiteralTT χ pilotRimTest (isCompact_closedBall 0 1)
        (fun _ hq => pilotRimTest_zero_off hq) y p hr Ks (ε^4) true hAnn := by
  apply Subtype.ext
  funext i j
  ext x
  apply Complex.ofReal_injective
  have hc (K w : ℝ) :=
    grazingLiteralTT_component χ pilotRimTest (isCompact_closedBall 0 1)
      (fun _ hq => pilotRimTest_zero_off hq) y p hr K w true hAnn i j x
  let T := grazingLiteralTT χ pilotRimTest (isCompact_closedBall 0 1)
      (fun _ hq => pilotRimTest_zero_off hq) y p hr Ks (ε^4) true hAnn
  change ((pilotRimTensor χ y p hr (Ks*ε^2) hAnn).val i j x : ℂ) =
    ↑((ε^2)⁻¹ * T.val i j x)
  dsimp only [pilotRimTensor,T]
  rw [Complex.ofReal_mul, hc (Ks*ε^2) 1, hc Ks (ε^4)]
  simp only [grazingRawRealTensorComponent, Complex.ofReal_pow, Complex.ofReal_inv,
    Complex.ofReal_one, Complex.ofReal_mul, inv_one, mul_one]
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hKc : (Ks : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hKs.ne'
  field_simp

/-- After positive flat normalization, both registered quadratures use the
same odd band of degrees comparable to the physical frequency K. The
auxiliary ε splits the angular defect from the support scale. -/
theorem pilotRimNormalized_angularTail (c : Constants) (χ : ContDiffBump (0 : Space3))
    {lo hi : ℝ} (hlo : 0 < lo) (m : ℕ) :
    ∃ A L : ℝ, 0 ≤ A ∧ 1 ≤ L ∧ ∀ (y p : Space3) {δ ε κ : ℝ},
      lo ≤ ‖y‖ → ‖y‖ ≤ hi → ⟪y,p⟫_ℝ = 0 →
      (hδ : 0 < δ) → δ ≤ 1 → (hε : 0 < ε) → ε ≤ 1 →
      (hκ : 0 < κ) → (κ*δ)⁻¹ ≤ 1 →
      let r := δ*ε^4
      let K := (κ*(ε^9)⁻¹)*ε^2
      let hr : 0 < r := mul_pos hδ (pow_pos hε _)
      ‖p‖ = K → r ≤ min 1 (lo/2) → L ≤ K*r →
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖) →
      let f := pilotRimNormalize (pilotRimTensor χ y p hr K hAnn)
      ∀ i : Fin 6, angularTail modes (A*ε^(2*m+2)) (grazingOddAnnulus K lo hi)
        (pilotChosenRimAxis c i K f) := by
  let Ω : Set GrazingAngularParameters :=
    closedBall 0 hi ×ˢ closedBall 0 hi ×ˢ closedBall 0 1 ×ˢ
      Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1
  have hΩ : IsCompact Ω :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))))
  obtain ⟨D,hD,angular⟩ := grazingLiteralRawAngularTail_rate χ pilotRimTest
    (isCompact_closedBall 0 1) (fun _ hq => pilotRimTest_zero_off hq) hΩ zero_le_one hlo (m+2)
  obtain ⟨a, _, L, ha, _, hL, bounds⟩ := pilotRimTensor_flat_bounds χ (hi := hi) hlo
  let F := ‖fieldScale c.hbar‖ * Real.sqrt c.hbar
  refine ⟨(Real.sqrt a)⁻¹ * F * D,L, by dsimp [F]; positivity,hL,?_⟩
  intro y p δ ε κ hy hHi hTan hδ hδ₁ hε hε₁ hκ ht r K hr hp hr₁ hKr hAnn f i
  let Ks := κ*(ε^9)⁻¹
  have hKs : 0 < Ks := by dsimp only [Ks]; positivity
  have hK : 0 < K := mul_pos hKs (pow_pos hε _)
  have hKscale : K = Ks*ε^2 := rfl
  have hεpower (j : ℕ) : ε^j ≤ 1 := pow_le_one₀ hε.le hε₁
  have hKle : K ≤ Ks := mul_le_of_le_one_right hKs.le (hεpower 2)
  have hProd : 1 ≤ Ks*r := (hL.trans hKr).trans (mul_le_mul_of_nonneg_right hKle hr.le)
  let q : Space3 := Ks⁻¹ • p
  let v : Space3 := K⁻¹ • grazingCross y p
  have hqp : Ks • q = p := smul_inv_smul₀ hKs.ne' _
  have hq : ‖q‖ ≤ 1 := by
    rw [show q = Ks⁻¹ • p from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hKs.le),hp]
    exact (inv_mul_le_one₀ hKs).mpr hKle
  have hv : ‖v‖ = ‖y‖ := by
    rw [show v = K⁻¹ • grazingCross y p from rfl,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hK.le)]
    have hh := grazingCross_norm_sq y p
    rw [hp,hTan,zero_pow (by decide : 2 ≠ 0),sub_zero,← mul_pow] at hh
    have hroot := congrArg Real.sqrt hh
    rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (by positivity)] at hroot
    rw [hroot]
    field_simp
  have hCross (j : Axis) : grazingCross y q j = ε^2 * v j := by
    change grazingCross y (Ks⁻¹ • p) j = ε^2 * (K⁻¹ • grazingCross y p) j
    have he : grazingCross y (Ks⁻¹ • p) j = Ks⁻¹ * grazingCross y p j := by
      simp only [grazingCross_apply,PiLp.smul_apply,smul_eq_mul]
      simp_rw [mul_left_comm _ Ks⁻¹,Finset.mul_sum]
    rw [he,PiLp.smul_apply,smul_eq_mul]
    rw [← mul_assoc,show ε^2 * K⁻¹ = Ks⁻¹ by rw [hKscale]; field_simp]
  have hMem : (y,v,q,δ,ε,(κ*δ)⁻¹) ∈ Ω := by
    refine ⟨?_,?_,?_,⟨hδ.le,hδ₁⟩,⟨hε.le,hε₁⟩,⟨by positivity,ht⟩⟩
    · simpa only [mem_closedBall,dist_zero_right] using hHi
    · simpa only [mem_closedBall,dist_zero_right,hv] using hHi
    · simpa only [mem_closedBall,dist_zero_right] using hq
  have hAnn' : ∀ x ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖x‖ := hAnn
  let T := grazingLiteralTT χ pilotRimTest (isCompact_closedBall 0 1)
    (fun _ hq => pilotRimTest_zero_off hq) y p hr Ks (ε^4) true hAnn
  have hRaw := angular y v q hδ hε hκ hMem hCross hq
    (show lo ≤ ‖v‖ by rwa [hv]) (show ‖v‖ ≤ hi by rwa [hv]) hProd hAnn' true
  dsimp only at hRaw
  rw [hqp] at hRaw
  let g := pilotRimTensor χ y p hr K hAnn
  let t := (Real.sqrt (flat (g,0) (g,0)))⁻¹
  have hNorm : a ≤ flat (g,0) (g,0) := (bounds y p hy hHi hp hTan hr hr₁ hKr hAnn).1.1
  have ht₀ : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr (ha.trans_le hNorm))
  have ht₁ : t ≤ (Real.sqrt a)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hNorm)
  have hTensor : f = (t*(ε^2)⁻¹) • T := by
    change t • g = _
    rw [show g = (ε^2)⁻¹ • T from rim_tensor_rescale χ y p hr hKs hε hAnn,smul_smul]
  have hRatio : Real.sqrt K = Real.sqrt Ks * ε := by
    rw [hKscale,Real.sqrt_mul hKs.le,Real.sqrt_sq hε.le]
  have hGain (j : ℕ) : t*F*(D*ε^(2*m+2))*ε^j ≤ (Real.sqrt a)⁻¹*F*D*ε^(2*m+2) := by
    have hFD : 0 ≤ F*(D*ε^(2*m+2)) := by dsimp only [F]; positivity
    exact (mul_le_of_le_one_right (by dsimp [F]; positivity) (hεpower j)).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right ht₁ hFD)
  have hOrder : 2*(m+2)+2 = (2*m+2)+4 := by omega
  by_cases hi : i = 0
  · subst i
    rw [rim_axis_position,hTensor,rim_weighted_smul,smul_smul]
    apply angularTail_mono (angularTail_smul _ hRaw.1)
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (by positivity : 0 ≤ t*(ε^2)⁻¹),
      Real.sqrt_div c.quantum.le,hRatio]
    have hh : ‖fieldScale c.hbar‖ * (Real.sqrt c.hbar / (Real.sqrt Ks*ε)) *
        (t*(ε^2)⁻¹) * (D*ε^(2*(m+2)+2)*Real.sqrt Ks) =
          t*F*(D*ε^(2*m+2))*ε^1 := by
      dsimp only [F]
      rw [hOrder,pow_add]
      field_simp
    rw [hh]
    exact hGain 1
  · rw [rim_axis_momentum c K f i hi,hTensor,rim_weighted_smul,smul_smul]
    apply angularTail_mono (angularTail_smul _ hRaw.2)
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (by positivity : 0 ≤ t*(ε^2)⁻¹),
      Real.sqrt_mul c.quantum.le,hRatio]
    have hh : ‖fieldScale c.hbar‖ * (Real.sqrt c.hbar * (Real.sqrt Ks*ε)) *
        (t*(ε^2)⁻¹) * (D*ε^(2*(m+2)+2)*(Real.sqrt Ks)⁻¹) =
          t*F*(D*ε^(2*m+2))*ε^3 := by
      dsimp only [F]
      rw [hOrder,pow_add]
      field_simp
    rw [hh]
    exact hGain 3

end QG.Scalar.Measurements.Stations
