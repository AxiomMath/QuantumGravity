import QG.Scalar.Fields.Flight.Grazing.FlightFrameAction
import QG.Scalar.Fields.Flight.Grazing.FlightFrameAperture
import QG.Scalar.Fields.Flight.Grazing.FlightFrameInput
import QG.Scalar.Fields.Flight.Screen.FlightFrameSample

/-! A velocity comparison at the selected background and one sign of
the carrier implies the corresponding frozen Hessian comparison. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingFrozenSymbol QG.Scalar.Measurements.Stations
open private frame_point_smul from QG.Scalar.Fields.Flight.Corrections.FlightFrameCorrection
open private frame_inverse_apply from QG.Scalar.Fields.Flight.Screen.FlightFrameInverse

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

attribute [local instance] flightFrameTopology

theorem flight_frame_sign {c : Constants} (F : EinsteinFlow c)
    {x : Realized c} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {b τ : ℝ} {center : Param} (B : SeedBox e hχ b τ center)
    (hτ : 0 < τ) (hFlow : e.flow = F.flow) (hSize : e.small ≤ F.size) (hTime : e.time ≤ F.time)
    {K : Set Param} (hK : IsCompact K) (hIn : K ⊆ B.V ∩ {θ : Param | 0 < θ.1})
    {D V R M : ℝ} (hD : 0 ≤ D) (L : ℕ) (hV : 1 ≤ V) (hR : 1 ≤ R) (hM : 1 ≤ M)
    (n : ℕ) (S : ℕ × ℕ → ℝ) (hS : ∀ j, 0 ≤ S j) :
    ∃ Q ≥ (1:ℝ), ∀ η > (0:ℝ), ∀ᶠ l : ℝ in atTop,
    ∀ {β : Param} {t : ℝ} {y p : Space3}, β ∈ K → |t| ≤ τ/2 →
    y ≠ 0 → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    ∀ {Y : FrameOp} {d : List (Factor)} {T : Tangent}, FlightFrameLogAt B β t D Y →
    d.length ≤ L → (∀ g ∈ d, FlightFrameShift b V g) → FlightFrameAt b R Y d T →
    ∀ {m : Amp} (hm : FlightFrameSeries n S l y p m) {q : ℝ} {U : FrameOp} {G : amplitudeSpace},
    |q| ≤ M → ‖U‖ ≤ M →
    let a := amplitudePoint hm.1
    let H := F.gradient.linearization (F.flow (energyData c (seedLabel c χ β)) t)
    ‖G - (l^2*q) • a‖ ≤ M*l →
    normAmp (flightFrameVelocity c l (flightFrameInverse Y d) U 1 a G -
      vectorField (H (flightFrameSeed c T l m))) ≤ M →
    let lam := (B.A β).ψ (t,‖y‖)^4
    let u := (ball (l^2 • p) (l * Real.sqrt l)).indicator m
    let w := toEnergy c (ordinaryPacket lam u)
    let z := flightGrazingFrozen c (l^2) lam q 0 u
    0 < lam ∧ Real.sqrt lam ≤ Q ∧ (Real.sqrt lam)⁻¹ ≤ Q ∧
    X 2 w ∧ Amplitude z ∧ normAmp (H w - z) ≤ η*l := by
  let W := K ×ˢ Icc (-(τ/2)) (τ/2)
  have hW : IsCompact W := hK.prod isCompact_Icc
  have hSet : W ⊆ (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ Ioo (-τ) τ :=
    prod_mono hIn (Icc_subset_Ioo (neg_lt_neg (half_lt_self hτ)) (half_lt_self hτ))
  let orbit := fun s : Param × ℝ => e.flow (energyData c (B.z s.1)) s.2
  obtain ⟨hBall,hSmooth⟩ := flight_frame_regular B
  have hDomain (s) (hs : s ∈ W) : inBall F.gradient.radius (orbit s) :=
    flight_frame_domain F B hFlow hSize hTime s.1 (hSet hs).2
  have hJoint : ContinuousOn (coordinates 2 ∘ orbit) W := (hSmooth 2).continuousOn.mono hSet
  obtain ⟨J,hJ,hHess⟩ := flight_frame_hessian F hW hDomain hJoint
  have hExchange := flight_frame_exchange F hW hDomain hJoint
  obtain ⟨Q,hQ,hSample⟩ := flight_frame_sample F B hD L hV hR
    le_rfl le_rfl le_rfl n S hS
  obtain ⟨C,hC,hCap⟩ := flight_frame_cap c hQ
  obtain ⟨A,hA,hAperture⟩ := flight_frame_aperture c hQ
  let P := max (max R M) Q
  have hRP : R ≤ P := (le_max_left ..).trans (le_max_left ..)
  have hMP : M ≤ P := (le_max_right ..).trans (le_max_left ..)
  have hQP : Q ≤ P := le_max_right ..
  have hQ₀ := zero_lt_one.trans_le hQ
  have hC₀ := zero_lt_one.trans_le hC
  have hA₀ := zero_lt_one.trans_le hA
  refine ⟨Q,hQ,?_⟩
  intro η hη
  obtain ⟨δ,hδ,hAction⟩ := flight_frame_action F hJ (hM.trans hMP) hη
  obtain ⟨ε,hε,hTransfer⟩ := hExchange (max C Q) (hC.trans (le_max_left ..))
    (η/4) (by positivity)
  have hRate : Tendsto (fun l : ℝ => Q * (Real.sqrt l)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul Q
  filter_upwards [eventually_ge_atTop (16:ℝ),hAction,eventually_ge_atTop (M/δ),
    hRate.eventually_lt_const (lt_min (div_pos hε hC₀) (div_pos hδ hA₀))]
    with l hl hAct hl' hScale
  intro β t y p hβ ht hy hp₀ hp₁ Y d T hY hd hShift hT m hm q U G hq hU a H hG hVel lam u w z
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 16).trans hl
  have hl₀ := zero_lt_one.trans_le hl₁
  let r := Q * (Real.sqrt l)⁻¹
  have hr : 0 ≤ r := mul_nonneg hQ₀.le (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hCr : C*r ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hC₀).mp (hScale.le.trans (min_le_left ..))
  have hAr : A*r ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hA₀).mp (hScale.le.trans (min_le_right ..))
  obtain ⟨hLam,hs,hi,hMass,hWidth,hSep,hTail,hFit,_⟩ :=
    hSample hY hd hShift hT hl hy hp₀ hp₁ hm
  have hRim (j) := (hTail j).trans (pow_le_pow_left₀
    (mul_nonneg hQ₀.le (inv_nonneg.mpr hl₀.le))
    (mul_le_mul_of_nonneg_left (inv_anti₀ (Real.sqrt_pos.mpr hl₀)
      (Real.sqrt_le_iff.mpr ⟨hl₀.le,le_self_pow₀ hl₁ (by decide)⟩)) hQ₀.le) 2)
  have hReal := hFit (a := 1) norm_one
  simp only [one_smul] at hReal
  obtain ⟨hf,hX,_,hRaw⟩ := hReal
  obtain ⟨hw,hw',hDist⟩ := hCap hl₁ hr hs hi hp₁ hWidth hSep hm.1 hMass hRim hf.2 hRaw
  have hMove : normAmp (toAmp c w - toAmp c (flightFrameSeed c T l m)) ≤ ε := by
    rw [← ampLp_norm (amplitude_sub hw.2 hf.2),ampLp_sub hw.2 hf.2,norm_sub_rev,
      ← ampLp_sub hf.2 hw.2,ampLp_norm (amplitude_sub hf.2 hw.2)]
    exact hDist.trans hCr
  have hInW : (β,t) ∈ W := ⟨hβ,abs_le.mp ht⟩
  have hVar := hTransfer hl₁ hw hf
    (hw'.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
    (hX.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))
    hMove (β,t) hInW
  have hDom := hDomain (β,t) hInW
  have hJet := (hHess (β,t) hInW).1
  have hReg := (hBall (β,t) (hSet hInW)).2
  dsimp only [orbit] at hVar hDom hJet hReg
  have hLabel : e.flow (energyData c (B.z β)) t =
      F.flow (energyData c (seedLabel c χ β)) t := by rw [hFlow,B.label β (hIn hβ).1]
  rw [hLabel] at hVar hDom hJet hReg
  have hI := (hFit (a := -Complex.I) (by rw [norm_neg,Complex.norm_I])).2.2.1
  obtain ⟨he,he'⟩ := (hT.2.2 (amplitude_smul (-Complex.I) hm.1)).2
  rw [frame_point_smul (-Complex.I) hm.1,← frame_inverse_apply] at he'
  obtain ⟨hu,hu',hBand,hPair⟩ := hAperture hl hr hs hi hp₀ hp₁ hWidth hSep hm.1
    hMass hRim he hI
  have hMass' : ‖a‖ ≤ P := by
    change ‖ampLp m‖ ≤ P
    rw [ampLp_norm hm.1]
    exact hMass.trans hQP
  have hG' : ‖G - (l^2*q) • a‖ ≤ δ*l^2 := by
    refine hG.trans ?_
    rw [pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (((div_le_iff₀ hδ).mp hl').trans_eq (mul_comm _ _)) hl₀.le
  refine ⟨hLam,hs,hi,hAct hDom hReg hJet (hs.trans hQP) (hi.trans hQP) hu
    (hu'.trans hQP) hBand (hU.trans hMP) ((hT.inverse (zero_le_one.trans hR)).1.trans hRP)
    hMass' (hq.trans hMP) hG' he he' (hPair.trans hAr) hf.1 hVar (hVel.trans hMP)⟩

end QG.Scalar.Fields
