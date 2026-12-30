import QG.Scalar.Fields.Flight.Screen.FlightFrameBoth
import QG.Scalar.Fields.Flight.Screen.FlightFrameSpatial
import QG.Scalar.Fields.Flight.Screen.FlightFrameTensorBlock
import QG.Scalar.Fields.Flight.Screen.FlightFrameTensorJoin
import QG.Scalar.Fields.Flight.Screen.FlightFramePairing

/-! Ordinary tensor slots on a compact family of physical slices.
The input to the exponential may have a scalar component. Oddness
is used only on the exact outgoing energy. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ComplexConjugate SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open private frameExponential_norm from QG.Scalar.Fields.Flight.Screen.FlightFrameExponential

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Tensor" => Axis → Axis → 𝓢(Space3, ℂ)

private theorem frame_tensor_restore (c : Constants) (l : ℝ) {u v : amplitudeSpace}
    (he : ∀ᵐ k ∂volume, ∀ i j, frameRep u.val k (tt i j) = frameRep v.val k (tt i j)) :
    ∀ᵐ k ∂volume, ∀ i j, flightFrameRestore c l u k (tt i j) =
      flightFrameRestore c l v k (tt i j) := by
  filter_upwards [he] with k hk i j
  by_cases h : k ∈ {x : Space3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ l^4}
  · simp only [flightFrameRestore,toEnergy,weightedAmp,indicator_of_mem h,Pi.smul_apply,hk]
  · simp only [flightFrameRestore,toEnergy,weightedAmp,indicator_of_notMem h]

theorem flight_frame_two_slots {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    (B : SeedBox e hχ b τ center) (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {K : Set (Param × ℝ)} (hK : IsCompact K)
    (hIn : K ⊆ (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ Ioo (-τ) τ)
    {M D₀ : ℝ} (hM : 1 ≤ M) (hD₀ : 0 ≤ D₀) (r : ℕ)
    {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) :
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧ ∃ C ≥ (1:ℝ),
    ∀ {N : ℕ} {l : ℝ}, 16 ≤ l → (N:ℝ) ≤ l →
    ∀ (y p : Space3), 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    ∀ {θ : Param} {t : ℝ} {Y : FrameOp}, (θ,t) ∈ K → FlightFrameLogAt B θ t D₀ Y →
    ∀ {v : Amp}, Amplitude v → (∀ᵐ k ∂volume, v k sc = 0) →
    ∀ (u a : amplitudeSpace), ‖u-a‖ ≤ M*(l⁻¹)^(r+2) →
    normAmp (v - flightFrameRestore c l (NormedSpace.exp (-Y) u)) ≤ M*(l⁻¹)^r →
    ∀ (F : Bool → Tensor), (∀ s i j, F s i j ∈ U) →
    let w := fun s k => radialMeshFibreProjection k (pilotGrazingSpectrum N 4 (l^2) y p (F s) k)
    (∀ᵐ k ∂volume, ∀ i j, frameRep a.val k (tt i j) =
      (w false + realMate (w true)) k (tt i j)) →
    ∃ H : Bool → Tensor, (∀ s i j, H s i j ∈ V) ∧
      let m := fun s => pilotGrazingSpectrum N 4 (l^2) y p (H s)
      Amplitude (toEnergy c (m false + realMate (m true))) ∧
      normAmp (v - toEnergy c (m false + realMate (m true))) ≤ C*(l⁻¹)^r := by
  obtain ⟨D,hD,spatial⟩ := flight_frame_spatial B E hLift hRadius hK hIn
  let L := max 1 (max (‖radialAngularFactor‖*D₀) (D 0))
  obtain ⟨V,hV,C,hC,both⟩ := flight_frame_both c r D hD (show 1 ≤ L from le_max_left ..) hU
  let P := Real.sqrt c.hbar * (Real.exp L * M)
  have hP : 0 ≤ P := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.exp_pos _).le
    (zero_le_one.trans hM))
  refine ⟨V,hV,M+P+C,by linarith only [hM,hP,hC],?_⟩
  intro N l hl hNl y p hp hp' θ t Y ht hY v hv hv₀ u a hDiff hNear F hF w hEq
  obtain ⟨g,hg,hg',hr,hReal⟩ := spatial _ ht
  have hB : ‖Y‖ ≤ L := (hY.factor hD₀).1.2.1.trans
    ((le_max_left ..).trans (le_max_right ..))
  obtain ⟨_,d,hd,hSymbol,_,hKer,_⟩ := hY
  have he : ∀ i j x, x ≠ 0 → radialAngularInverse (d (tt i j)) x = g x := by
    intro i j z hz
    rw [hSymbol _ _ hz,hReal z hz]
    rfl
  obtain ⟨q,hq⟩ := Complex.conj_eq_iff_real.mp (hr y)
  have hq' : |q| ≤ L := by
    have h₀ := hg' 0 y
    rw [norm_iteratedFDeriv_zero,hq,Complex.norm_real,Real.norm_eq_abs] at h₀
    exact h₀.trans ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨hw,H,hH,hx,hx₀,hErr⟩ :=
    both hl hNl y p hp hp' hd hKer hB g hg hg' he hr hq hq' F hF
  let T := NormedSpace.exp (-Y)
  have hT : ‖T‖ ≤ Real.exp L := by
    refine (frameExponential_norm ContinuousLinearMap.norm_id_le (-Y)).trans ?_
    rw [ContinuousLinearMap.opNorm_neg]
    exact Real.exp_le_exp.mpr hB
  have hSame := flight_frame_tensor_block hKer (u := a) (v := amplitudePoint hw) (by
    filter_upwards [hEq,frameRep_ampLp hw] with k hk hm
    exact fun i j => (hk i j).trans (congrFun hm.symm _))
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 16).trans hl
  have hl₀ := zero_lt_one.trans_le hl₁
  obtain ⟨hSmooth,hRestore,_⟩ := flight_frame_restore c hl₁
  have hAmp (z) := X_zero_iff.mp (hSmooth z 0)
  have hBound : normAmp (flightFrameRestore c l (T u) - flightFrameRestore c l (T a)) ≤
      P*(l⁻¹)^r := by
    refine (hRestore _ _).trans ?_
    rw [← map_sub]
    refine (mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
      (mul_le_mul hT hDiff (norm_nonneg _) (Real.exp_pos _).le)) (by positivity)).trans ?_
    rw [show r+2 = 2+r from Nat.add_comm ..,pow_add]
    dsimp only [P]
    apply le_of_eq
    field_simp
  refine ⟨H,hH,hx,?_⟩
  rw [add_mul,add_mul]
  refine (flight_frame_tensor_join hv hx (hAmp (T a)) (hAmp (T (amplitudePoint hw)))
    hv₀ hx₀ (frame_tensor_restore c l hSame)).trans (add_le_add ?_ hErr)
  exact (flight_frame_triangle hv (hAmp (T u)) (hAmp (T a))).trans (add_le_add hNear hBound)

end QG.Scalar.Fields
