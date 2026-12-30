import QG.Scalar.Fields.Flight.Screen.FlightFrameRecursion
import QG.Scalar.Fields.Flight.Screen.FlightFrameQuadratures
import QG.Scalar.Fields.Flight.Screen.FlightFrameCollect
import QG.Scalar.Fields.Flight.Time.FlightFrameRestore

/-! Expand the inverse of the actual leading logarithm on a projected
tensor to any prescribed energy accuracy. The two output envelopes are
in a common compact set before the frequency and the incident tensor. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff SchwartzMap ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open private amplitude_congr from QG.Scalar.Geometry.Flow.Composition
open private frameExponential_norm from QG.Scalar.Fields.Flight.Screen.FlightFrameExponential

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Tensor" => Axis → Axis → 𝓢(Space3, ℂ)

theorem flight_frame_expand (c : Constants) (r : ℕ) (D : ℕ → ℝ) (hD : ∀ j, 0 ≤ D j)
    {M : ℝ} (hM : 1 ≤ M) {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∃ C ≥ (1:ℝ),
    ∀ {N : ℕ} {l : ℝ}, 16 ≤ l → (N:ℝ) ≤ l →
    ∀ (y p : Space3), 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    ∀ {d : Component → Space3 → ℂ} {A : FrameOp},
      (∀ j, Measurable (d j) ∧ Integrable (d j)) → FlightFrameKernel d A → ‖A‖ ≤ M →
    ∀ (a : Space3 → ℂ), ContDiff ℝ ∞ a → (∀ j x, ‖iteratedFDeriv ℝ j a x‖ ≤ D j) →
    (∀ i j x, x ≠ 0 → radialAngularInverse (d (tt i j)) x = a x) →
    (∀ x, conj (a x) = a x) → ∀ {t : ℝ}, a y = (t:ℂ) → |t| ≤ M →
    ∀ (F : Tensor), (∀ i j, F i j ∈ U) →
    let g := pilotGrazingSpectrum N 4 (l^2) y p F
    let w := fun k => radialMeshFibreProjection k (g k)
    ∃ hw : Amplitude w, ∃ H : Bool → Tensor, (∀ s i j, H s i j ∈ V) ∧
      let m := fun s => pilotGrazingSpectrum N 4 (l^2) y p (H s)
      let x := toEnergy c (m false + realMate (m true))
      Amplitude x ∧ (∀ k, x k sc = 0) ∧
      normAmp (flightFrameRestore c l (NormedSpace.exp (-A) (amplitudePoint hw)) - x) ≤
        C*(l⁻¹)^r := by
  let k := r+2
  obtain ⟨W,hW,B,hB,iter⟩ := flight_frame_recursion k D hD (k+4) hU
  have hM' : M ≤ max M B := le_max_left ..
  have hB' : B ≤ max M B := le_max_right ..
  obtain ⟨J,hJ,quadratures⟩ := flight_frame_quadratures k (hM.trans hM')
  obtain ⟨V,hV,collect⟩ := flight_frame_collect hW (k+4) J
  let C := Real.sqrt c.hbar * (Real.exp M * B + J)
  refine ⟨V,hV,max 1 C,le_max_left ..,?_⟩
  intro N l hl hNl y p hp hp' d A hd hA hAM a ha ha' hSymbol hr t ht ht' F hF g w
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 16).trans hl
  have hl₀ := zero_lt_one.trans_le hl₁
  obtain ⟨hw,G,hG,hSupp,hInit,hFin,h,hStep⟩ :=
    iter hl hNl y p hp hp' hd hA a ha ha' hSymbol hr ht F hF
  let z := fun j => pilotGrazingSpectrum N 4 (l^2) y p (G j)
  let u := fun j => amplitudePoint (h j)
  let v := fun j => amplitudePoint (mate_valid (h j))
  have hu : ‖u (k+4)‖ ≤ max M B*l^4 := by
    change ‖ampLp (z (k+4))‖ ≤ _
    rw [ampLp_norm (h _)]
    exact hFin.trans (mul_le_mul_of_nonneg_right hB' (by positivity))
  have hv : ‖v (k+4)‖ ≤ max M B*l^4 := by
    change ‖ampLp (realMate (z (k+4)))‖ ≤ _
    rw [ampLp_norm (mate_valid (h _))]
    simpa only [normAmp,mate_pair,Complex.conj_re] using
      (hFin.trans (mul_le_mul_of_nonneg_right hB' (by positivity)))
  obtain ⟨b,b',hb,hq⟩ := quadratures hl₁ (hAM.trans hM') (ht'.trans hM') u v hu hv
    (fun j hj =>
      let hb := mul_le_mul_of_nonneg_right hB' (by positivity : 0 ≤ (l⁻¹)^k)
      ⟨(hStep j hj).1.trans hb,(hStep j hj).2.trans hb⟩)
  obtain ⟨H,hH,he⟩ := collect N l y p G (fun j _ => hG j) (fun j _ => hSupp j)
    u v (fun j _ => ⟨frameRep_ampLp (h j),frameRep_ampLp (mate_valid (h j))⟩) b b' hb
  refine ⟨hw,H,hH,?_⟩
  intro m x
  let e := ∑ j, (b j • u j.val + b' j • v j.val)
  let T := NormedSpace.exp (-A)
  have hDiff : ‖amplitudePoint hw - u 0‖ ≤ B*(l⁻¹)^k := by
    change ‖ampLp w - ampLp (z 0)‖ ≤ _
    rw [← ampLp_sub hw (h 0),ampLp_norm (amplitude_sub hw (h 0))]
    exact hInit
  have hT : ‖T‖ ≤ Real.exp M := by
    refine (frameExponential_norm (by exact ContinuousLinearMap.norm_id_le) (-A)).trans ?_
    rw [ContinuousLinearMap.opNorm_neg]
    exact Real.exp_le_exp.mpr hAM
  have hErr : ‖T (amplitudePoint hw) - e‖ ≤ (Real.exp M*B + J)*(l⁻¹)^k := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (T (u 0)) _).trans ?_
    rw [← map_sub,add_mul,mul_assoc]
    exact add_le_add ((T.le_opNorm _).trans
      (mul_le_mul hT hDiff (norm_nonneg _) (Real.exp_pos _).le)) hq
  have hx : flightFrameRestore c l e =ᵐ[volume] x := by
    filter_upwards [he] with j hj
    exact congrArg (fun q : Fibre => Real.sqrt (c.hbar * ‖j‖) • q) hj
  obtain ⟨hs,hy,_⟩ := flight_frame_restore c hl₁
  have heAmp := X_zero_iff.mp (hs e 0)
  have hxAmp := amplitude_congr hx heAmp
  refine ⟨hxAmp,?_,?_⟩
  · intro j
    simp only [x,toEnergy,weightedAmp,m,pilotGrazingSpectrum,sc,Pi.add_apply,Pi.smul_apply,
      Sum.elim_inr,realMate,map_zero,add_zero,smul_zero]
  rw [← Geometry.DifferenceProof.normCongr (EventuallyEq.rfl.sub hx)]
  refine (hy (T (amplitudePoint hw)) e).trans ((mul_le_mul_of_nonneg_left hErr
    (by positivity)).trans ?_)
  have hPower : l^2 * (l⁻¹)^k = (l⁻¹)^r := by
    rw [show k = 2+r from Nat.add_comm r 2,pow_add,← mul_assoc,← mul_pow,
      mul_inv_cancel₀ hl₀.ne',one_pow,one_mul]
  calc
    _ = C * (l^2 * (l⁻¹)^k) := by dsimp only [C]; ring
    _ ≤ _ := by rw [hPower]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end QG.Scalar.Fields
