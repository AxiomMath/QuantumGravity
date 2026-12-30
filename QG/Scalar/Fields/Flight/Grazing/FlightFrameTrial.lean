import QG.Scalar.Fields.Flight.Grazing.FlightFrameInput
import QG.Scalar.Fields.Flight.Grazing.FlightFramePath
import QG.Scalar.Fields.Flight.Screen.FlightFrameSample
import QG.Scalar.Fields.Flight.Grazing.FlightFrameDirect
import QG.Scalar.Fields.Flight.Grazing.FlightFrameLimit
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingPhysical

/-! Exact comparison at the grazing dates of the selected background.
The physical orbit is independent of the signed packet approximation,
the accuracy and the two banks. -/

noncomputable section

open Filter MeasureTheory Set Metric

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory.PilotGrazingFrozenSymbol QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

private theorem frame_path_enlarge {c : Constants} {F : EinsteinFlow c} {z f : Amp} {N : ℕ}
    {b t R A K : ℝ} {v force : ℝ → Amp} (hN : 0 < N)
    (h : PilotGrazingForcedPath F z N b t R K f v force) (hK : K ≤ A) :
    PilotGrazingForcedPath F z N b t R A f v force := by
  have he (j) := mul_le_mul_of_nonneg_right hK (pilotDecay_pos hN j).le
  exact { h with
    energy := h.energy.trans (he _)
    inverseBound := h.inverseBound.trans (he _)
    weightedBound := h.weightedBound.trans (he _)
    initial := h.initial.trans (he _)
    residual := fun s hs => (h.residual s hs).trans (he _) }

/-- The first conclusion supplies the path estimate even before the propagation estimate.
In the trial it is enough to test the Hessian on the ordinary packet on a cap of relative
radius l⁻¹ᐟ². The two propagation errors are only in energy, on the uncut inverses. -/
theorem flight_frame_trial {c : Constants} (F : EinsteinFlow c) {τ : ℝ} (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center), e.flow = F.flow → e.small ≤ F.size → e.time ≤ F.time →
    (∀ θ ∈ closedBall center B.r, xNorm 6 (energyData c (B.z θ)) < cap) →
    ∀ {ρ : ℝ}, cthickening ρ (closedBall center B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1} →
    ∀ (κ : Fin 6 → ℝ), (∀ i, 1 ≤ κ i) →
    ∀ {R W H : ℝ}, 1 ≤ R → 1 ≤ W → 1 ≤ H →
    ∃ A₀ ≥ (1:ℝ), ∀ A ≥ A₀,
    (∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val → ∀ θ ∈ closedBall center B.r,
      let l := Real.sqrt (κ i * ScalarModel.Stations.frequency N i)
      let z := energyData c (seedLabel c χ θ)
      ∀ {T : Tangent} {Z : Amp} {ε lam : ℝ}, FlightFrameAxis c T N l R W H ε lam Z →
      let f := flightFrameSeed c T l Z
      ∀ t₀ ≤ τ, PilotGrazingForcedPath F z N b t₀ R A f (F.tangent z f) (fun _ => 0)) ∧
    ∀ ε > (0:ℝ), ∀ ξ > (0:ℝ), ∀ {D V R' M : ℝ}, 0 ≤ D → ∀ L : ℕ,
      1 ≤ V → 1 ≤ R' → 0 ≤ M → ∀ (n : ℕ) (S : ℕ × ℕ → ℝ), (∀ j, 0 ≤ S j) →
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val → ∀ θ ∈ closedBall center B.r,
      let K := κ i * ScalarModel.Stations.frequency N i
      let l := Real.sqrt K
      let z := energyData c (seedLabel c χ θ)
      ∀ {T : Tangent} {Z : Amp} {lam₀ : ℝ}, FlightFrameAxis c T N l R W H ε lam₀ Z →
      FlightFrameAxis c T N l R W H ε lam₀ (Complex.I • Z) →
      let f := flightFrameSeed c T l Z
      let g := flightFrameSeed c T l (Complex.I • Z)
      |(pairAmp (toAmp c f) (toAmp c g)).im - 1| ≤ ε →
      ∀ {t Δ : ℝ} {y p : Space3}, Δ ≤ τ → |t| < Δ/2 → y ≠ 0 → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
      ∀ {Y : FrameOp} {q : List (Factor)} {U : Tangent},
      FlightFrameLogAt B θ t D Y → q.length ≤ L → (∀ d ∈ q, FlightFrameShift b V d) →
      FlightFrameAt b R' Y q U →
      ∀ {m : Amp}, FlightFrameSeries n S l y p m →
      normAmp (F.tangent z f t - toEnergy c (U.inverse m)) ≤ M*(l⁻¹)^8 →
      normAmp (F.tangent z g t - toEnergy c (U.inverse (Complex.I • m))) ≤ M*(l⁻¹)^8 →
      let r := l * Real.sqrt l
      let u := (ball (K • p) r).indicator m
      let lam := (B.A θ).ψ (t,‖y‖)^4
      FlightGrazingPrincipal F B ρ (ξ/2) θ t y p K (toEnergy c (ordinaryPacket lam u)) u →
      FlightGrazingTrial F B Δ A ρ ε ξ θ t y p K f := by
  obtain ⟨r,hr,hDirect⟩ := flight_frame_direct F
  obtain ⟨d,C,δ,cap,W₀,hδ,hδr,hTime,hCap,hStrip⟩ := flight_grazing_strip F hτ hr
  obtain ⟨J,hJ,hX⟩ := hDirect W₀ hδ hδr hτ hTime
  have hτ' : τ ≤ F.time / δ := by linarith only [hTime,hτ]
  refine ⟨cap,hCap,?_⟩
  intro x e χ hχ b center B hFlow hSmall hDates hSize ρ hIn κ hκ R W H hR hW hH
  obtain ⟨_,_,_,_,_,hKernel,_⟩ := hStrip B hSize
  obtain ⟨P,hP,hPath⟩ := flight_frame_path F B.spans.1 hR hH hW κ hκ
  let A₀ := max P (C*W)
  have hCA := W₀.bound
  have hC₀ := zero_le_one.trans hCA
  have hH₀ := zero_le_one.trans hH
  have hW₀ := zero_le_one.trans hW
  have hWA : W ≤ A₀ := (le_mul_of_one_le_left hW₀ hCA).trans (le_max_right ..)
  refine ⟨A₀,hP.trans (le_max_left ..),?_⟩
  intro A hA
  constructor
  · filter_upwards [hPath,eventually_gt_atTop (0:ℕ)] with N hN hN₀
    intro i hi θ hθ l z T Z ε lam hAxis f t₀ ht₀
    obtain ⟨hz,hb,_⟩ := hKernel θ (self_subset_cthickening _ hθ)
    exact frame_path_enlarge hN₀
      (hN i hi hAxis (W₀.interval hδ hz hb) (ht₀.trans hτ')) ((le_max_left ..).trans hA)
  intro ε hε ξ hξ D V R' M hD L hV hR' hM n S hS
  obtain ⟨Q,hQ,hSample⟩ := flight_frame_sample F B hD L hV hR' hC₀ hH₀ hM n S hS
  let B₀ := max Q (J*W)
  have hQB : Q ≤ B₀ := le_max_left ..
  obtain ⟨η,hη,hRead⟩ := flight_frame_input F B hτ hFlow hSmall hDates hIn B₀ (hQ.trans hQB) ξ hξ
  filter_upwards [flight_frame_limit κ hκ (zero_le_one.trans hQ) (min ε η) (lt_min hε hη)]
    with N hN
  intro i hi θ hθ K l z T Z lam₀ hf hg f g hPair t Δ y p hΔ ht hy hp₀ hp₁ Y q U
    hY hq hShift hU m hm hFirst hSecond r' u lam hPrincipal
  obtain ⟨hl,hCost,hFit,_⟩ := hN i hi
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 16).trans hl
  have hl₀ := zero_lt_one.trans_le hl₁
  have heq : l^2 = K := Real.sq_sqrt (zero_le_one.trans (Real.one_le_sqrt.mp hl₁))
  have ht' : |t| < τ/2 := ht.trans_le (div_le_div_of_nonneg_right hΔ (by norm_num))
  have htτ := ht'.trans (half_lt_self hτ)
  have htT := htτ.le.trans hτ'
  obtain ⟨hz,hb,hG⟩ := hKernel θ (self_subset_cthickening _ hθ)
  have hFor := W₀.interval hδ hz hb
  have hRev := W₀.at_date hδ hz hb hTime hG htτ.le
  have ht₂ : 2*|t| ≤ F.time/δ := by linarith only [ht',hτ']
  obtain ⟨_,hs,hInv,hMass,hr',hSep,hTail,_,hSamples⟩ := hSample hY hq hShift hU hl hy hp₀ hp₁ hm
  obtain ⟨hf₀,_,_,hfI,hfI',hfX,hfL,_⟩ := hf
  obtain ⟨hg₀,_,_,hgI,hgI',_⟩ := hg
  have hRate := mul_le_mul_of_nonneg_left hCost hH₀
  have hv := hSamples hFor hRev ht₂ (a := 1) norm_one hf₀ hfI (hfI'.trans hRate)
  simp only [one_smul] at hv
  have hFit₁ := (hv hFirst).trans hFit
  have hFit₂ := (hSamples hFor hRev ht₂ Complex.norm_I hg₀ hgI
    (hgI'.trans hRate) hSecond).trans (hFit.trans (min_le_left ..))
  have hTail' (a) : (∫ k in {k : Space3 | r' ≤ ‖k-l^2 • p‖}, ‖m k a‖^2) ≤ (min ε η)^2 := by
    have hi' := inv_anti₀ (Real.sqrt_pos.mpr hl₀)
      (Real.sqrt_le_iff.mpr ⟨hl₀.le,le_self_pow₀ hl₁ (by decide)⟩)
    exact (hTail a).trans (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hQ)
      (inv_nonneg.mpr hl₀.le)) ((mul_le_mul_of_nonneg_left hi' (zero_le_one.trans hQ)).trans hFit) 2)
  have hAmp := ((hFor.physical hf₀).1 t htT).1
  have hNorm : normAmp (F.tangent z f t) ≤ A*l := by
    refine (hFor.bound _ hf₀.1 t htT).trans ((mul_le_mul_of_nonneg_left hfL hC₀).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans hA) hl₀.le
  have hX' : xNorm 1 (F.tangent z f t) ≤ B₀*l^3 := by
    refine (hX hz hb hG ht' hf₀.1).trans
      ((mul_le_mul_of_nonneg_left hfX (zero_le_one.trans hJ)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  have hPrec := hRead ht'.le hθ hl₁ hp₁ (hs.trans hQB) (hInv.trans hQB) hr' hSep
    hm.1 (hMass.trans hQB) (fun a => (hTail' a).trans
      (pow_le_pow_left₀ (lt_min hε hη).le (min_le_right ..) 2)) hAmp hX' (hFit₁.trans (min_le_right ..))
  rw [heq] at hPrec hSep hTail'
  have hD' := hΔ.trans hτ'
  exact ⟨hfX.trans (mul_le_mul_of_nonneg_right (hWA.trans hA) (by positivity)),
    g,F.tangent z f,F.tangent z g,m,r',
    (flight_frame_exact F hFor hD' hf₀).1 t K ε hε.le,
    (flight_frame_exact F hFor hD' hg₀).1 t K ε hε.le,hPair,hm.1,hNorm,
    hFit₁.trans (min_le_left ..),hFit₂,hr',hSep,
    fun a => (hTail' a).trans (pow_le_pow_left₀ (lt_min hε hη).le (min_le_left ..) 2),
    hPrec hPrincipal⟩

end QG.Scalar.Fields
