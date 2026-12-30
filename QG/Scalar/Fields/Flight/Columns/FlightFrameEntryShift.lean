import QG.Scalar.Fields.Flight.Columns.FlightFrameFourier
import QG.Scalar.Fields.Flight.Columns.FlightFramePlancherel
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSpectrumOdd

noncomputable section

open Filter MeasureTheory
open scoped SchwartzMap ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false

open scoped FourierTransform
open private modulatedSchwartz modulatedSchwartz_apply modulatedSchwartz_fourier
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingOddTransfer
open private grazingComplexFourier_eq_faceFlat from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume
open private phase_circle from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope
open private radialAngularProductSpectrum_memLp from QG.Scalar.Geometry.Radial.Evolution.RadialTensorPrincipalProduct

set_option maxHeartbeats 1000000 in
theorem flight_frame_entry_shift {d : Space3 → ℂ} (hd : Measurable d)
    (hi : Integrable d) {a : Space3 → ℂ} (ha : ∀ x, x ≠ 0 → radialAngularInverse d x = a x)
    (hr : ∀ x, conj (a x) = a x) (N q : ℕ) {l : ℝ} (hl : 0 < l) (y p : Space3)
    (F G : Axis → Axis → 𝓢(Space3, ℂ)) (i j : Axis)
    (hg : ∀ X : Space3, G i j X = (l:ℂ) * (a (y + l⁻¹ • X) - a y) * F i j X) :
    let f := fun k => pilotGrazingSpectrum N q (l^2) y p F k (tt i j)
    let g := fun k => pilotGrazingSpectrum N q (l^2) y p G k (tt i j)
    (radialAngularProductSpectrum d f =ᵐ[volume]
      fun k => a y * f k + ((l⁻¹:ℝ):ℂ) * g k) ∧
    (radialAngularProductSpectrum d (fun k => conj (f (-k))) =ᵐ[volume]
      fun k => a y * conj (f (-k)) + ((l⁻¹:ℝ):ℂ) * conj (g (-k))) := by
  intro f g
  let T (u : 𝓢(Space3, ℂ)) := (N:ℂ)^q • modulatedSchwartz hl y p u
  let ξ := l^2 • p
  have hPhase (k : Space3) : grazingCarrierPhase (-ξ) y * grazingCarrierPhase (ξ-k) y =
      grazingCarrierPhase (-k) y := by
    rw [phase_circle]
    congr 1
    abel
  have hRep (H : Axis → Axis → 𝓢(Space3, ℂ)) :
      (⇑(faceFlatComplexFourier (T (H i j))) : Space3 → ℂ) =
        fun k => pilotGrazingSpectrum N q (l^2) y p H k (tt i j) := by
    funext k
    rw [← grazingComplexFourier_eq_faceFlat]
    simp only [T,map_smul,smul_apply,smul_eq_mul]
    rw [modulatedSchwartz_fourier]
    change (N:ℂ)^q * ((l⁻¹^3 : ℝ) • (grazingCarrierPhase (-ξ) y *
      grazingCarrierPhase (ξ-k) y * grazingComplexFourier (H i j) (l⁻¹ • (k-ξ)))) =
        (((Real.sqrt (l^2))⁻¹^3 : ℝ) : ℂ) * (N:ℂ)^q * grazingCarrierPhase (-k) y *
          faceFlatComplexFourier (H i j) ((Real.sqrt (l^2))⁻¹ • (k-ξ))
    rw [Real.sqrt_sq hl.le,hPhase,grazingComplexFourier_eq_faceFlat,Complex.real_smul]
    ring
  let Tf := T (F i j)
  let Tg := T (G i j)
  let ε : ℂ := ((l⁻¹ : ℝ) : ℂ)
  let U := a y • Tf + ε • Tg
  have hF : (⇑(faceFlatComplexFourier Tf) : Space3 → ℂ) = f := hRep F
  have hG : (⇑(faceFlatComplexFourier Tg) : Space3 → ℂ) = g := hRep G
  have hU : (⇑(faceFlatComplexFourier U) : Space3 → ℂ) =
      fun k => a y * f k + ε * g k := by
    funext k
    simp only [U,← grazingComplexFourier_eq_faceFlat,map_add,map_smul,add_apply,smul_apply,
      smul_eq_mul]
    simp only [grazingComplexFourier_eq_faceFlat,congrFun hF k,congrFun hG k]
  have hε : ε * (l:ℂ) = 1 := by
    dsimp only [ε]
    rw [← Complex.ofReal_mul,inv_mul_cancel₀ hl.ne',Complex.ofReal_one]
  have hPhysical (x : Space3) : U x = a x * Tf x := by
    have hX : y + l⁻¹ • (l • (x-y)) = x := by
      rw [inv_smul_smul₀ hl.ne',add_comm y,sub_add_cancel]
    have hGx := hg (l • (x-y))
    rw [hX] at hGx
    have hTg : Tg x = (l:ℂ) * (a x - a y) * Tf x := by
      simp only [Tg,Tf,T,smul_apply,smul_eq_mul,modulatedSchwartz_apply,pilotGrazingModulate,hGx]
      ring
    simp only [U,add_apply,smul_apply,smul_eq_mul,hTg]
    rw [← mul_assoc ε,← mul_assoc ε,hε,one_mul]
    ring
  have hScale : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hFactor : (radialAngularFactor : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hScale _).ne'
  have hProduct (u v : 𝓢(Space3, ℂ))
      (hv : ∀ x, a x * radialAngularInverse u x = radialAngularInverse v x) :
      radialAngularProductSpectrum d u =ᵐ[volume] v := by
    let P := radialAngularProductSpectrum d u
    have hP₁ : Integrable P :=
      (hi.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) u.integrable).const_mul
        (radialAngularFactor : ℂ)
    have hP₂ : MemLp P 2 volume :=
      radialAngularProductSpectrum_memLp hd u.continuous.measurable hi (u.memLp 2 volume)
    have hv₂ : MemLp v 2 volume := v.memLp 2 volume
    have hEq : hP₂.toLp P = hv₂.toLp v := by
      apply (Lp.fourierTransformₗᵢ Space3 ℂ).symm.injective
      change (𝓕⁻ (hP₂.toLp P) : FourierLp) = 𝓕⁻ (hv₂.toLp v)
      apply Lp.ext
      filter_upwards [QG.Geometry.fourierInv_ae_eq_Lp hP₁ hP₂,
        QG.Geometry.fourierInv_ae_eq_Lp v.integrable hv₂,
        Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with x hPx hvx hx
      rw [← hPx,← hvx]
      have hp := radialAngularInverse_product hi u.integrable ((2 * Real.pi) • x)
      rw [ha _ (smul_ne_zero hScale.ne' hx),hv] at hp
      simp only [radialAngularInverse,inv_smul_smul₀ hScale.ne'] at hp
      exact mul_left_cancel₀ hFactor hp
    have hvAE := hv₂.coeFn_toLp
    rw [← hEq] at hvAE
    exact hP₂.coeFn_toLp.symm.trans hvAE
  let mate (u : 𝓢(Space3, ℂ)) : 𝓢(Space3, ℂ) :=
    SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
        (LinearIsometryEquiv.neg ℝ (E := Space3)).toContinuousLinearEquiv u)
  have hMateF : (⇑(mate (faceFlatComplexFourier Tf)) : Space3 → ℂ) =
      fun k => conj (f (-k)) := by
    funext k
    change conj (faceFlatComplexFourier Tf (-k)) = _
    rw [congrFun hF (-k)]
  have hMateU : (⇑(mate (faceFlatComplexFourier U)) : Space3 → ℂ) =
      fun k => a y * conj (f (-k)) + ε * conj (g (-k)) := by
    funext k
    change conj (faceFlatComplexFourier U (-k)) = _
    rw [congrFun hU (-k),map_add,map_mul,map_mul,hr,show conj ε = ε from Complex.conj_ofReal _]
  constructor
  · rw [← hU,← hF]
    refine hProduct (faceFlatComplexFourier Tf) (faceFlatComplexFourier U) fun x => ?_
    rw [(flight_frame_fourier Tf x).1,(flight_frame_fourier U x).1,hPhysical]
  · rw [← hMateU,← hMateF]
    refine hProduct (mate (faceFlatComplexFourier Tf)) (mate (faceFlatComplexFourier U)) fun x => ?_
    change a x * radialAngularInverse (fun k => conj (faceFlatComplexFourier Tf (-k))) x =
      radialAngularInverse (fun k => conj (faceFlatComplexFourier U (-k))) x
    rw [(flight_frame_fourier Tf x).2,(flight_frame_fourier U x).2,hPhysical,map_mul,hr]

end QG.Scalar.Fields
