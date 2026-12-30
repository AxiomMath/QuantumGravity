import QG.Scalar.Fields.Flight.Screen.FlightFrameExchange
import QG.Scalar.Fields.Flight.Grazing.FlightFrameCap
import QG.Scalar.Fields.Flight.Screen.FlightFramePairing
import QG.Scalar.Fields.Flight.Grazing.FlightFrameDomain
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingPrincipal

/-! Reduction of the physical Hamiltonian comparison on the whole
parameter ball to the fixed positive-frequency cap and its reflection. -/

noncomputable section

open Filter MeasureTheory Set Metric

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory.PilotGrazingFrozenSymbol QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Measurements.Stations
open private weighted_frozen from QG.Scalar.Fields.Flight.Grazing.FlightGrazingWeight
open private amplitude_frozenRate amplitude_ordinaryPacket from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFrozenSymbol

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

/-- Neither the physical argument nor the ordinary packet changes
when evaluating the Hessian at a neighboring parameter. -/
theorem flight_frame_input {c : Constants} (F : EinsteinFlow c) :
    ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center), 0 < τ → e.flow = F.flow →
    e.small ≤ F.size → e.time ≤ F.time →
    ∀ {ρ : ℝ}, cthickening ρ (closedBall center B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1} →
    ∀ M ≥ (1:ℝ), ∀ ξ > (0:ℝ), ∃ ε > (0:ℝ),
    ∀ {t l r : ℝ} {θ : Param} {y p : Space3} {m v : Amp},
      |t| ≤ τ/2 → θ ∈ closedBall center B.r → 1 ≤ l → ‖p‖ ≤ 2 →
      let lam := (B.A θ).ψ (t,‖y‖)^4
      Real.sqrt lam ≤ M → (Real.sqrt lam)⁻¹ ≤ M → 0 < r → 2*r ≤ ‖l^2 • p‖ →
      Amplitude m → normAmp m ≤ M →
      (∀ a, (∫ k in {k : Space3 | r ≤ ‖k-l^2 • p‖}, ‖m k a‖^2) ≤ ε^2) →
      AmpCore c v → xNorm 1 v ≤ M*l^3 → normAmp (toAmp c v - ordinaryPacket lam m) ≤ ε →
      let u := (ball (l^2 • p) r).indicator m
      FlightGrazingPrincipal F B ρ (ξ/2) θ t y p (l^2)
        (toEnergy c (ordinaryPacket lam u)) u →
      FlightGrazingPrincipal F B ρ ξ θ t y p (l^2) v u := by
  intro x e χ hχ b τ center B hτ hFlow hSize hTime ρ hIn M hM ξ hξ
  let K := cthickening ρ (closedBall center B.r) ×ˢ Icc (-(τ/2)) (τ/2)
  have hK : IsCompact K := (isCompact_closedBall center B.r).cthickening.prod isCompact_Icc
  have hSet : K ⊆ (B.V ∩ {θ : Param | 0 < θ.1}) ×ˢ Ioo (-τ) τ :=
    prod_mono hIn (Icc_subset_Ioo (neg_lt_neg (half_lt_self hτ)) (half_lt_self hτ))
  obtain ⟨_,hSmooth⟩ := flight_frame_regular B
  have hExchange := flight_frame_exchange F hK
    (z := fun q => e.flow (energyData c (B.z q.1)) q.2)
    (fun q hq => flight_frame_domain F B hFlow hSize hTime q.1 (hSet hq).2)
    ((hSmooth 2).continuousOn.mono hSet)
  obtain ⟨C,hC,hCap⟩ := flight_frame_cap c hM
  let P := max M C
  obtain ⟨δ,hδ,hCompare⟩ := hExchange P (hM.trans (le_max_left ..)) (ξ/2) (half_pos hξ)
  have hC₀ := zero_lt_one.trans_le hC
  let ε := δ/C
  have hε := div_pos hδ hC₀
  refine ⟨ε,hε,?_⟩
  intro t l r θ y p m v ht hθ hl hp lam hs hi hr' hSep hm hm' hTail hv hv' hFit u hPoint
  obtain ⟨hw,hw',hDiff⟩ := hCap hl hε.le hs hi hp hr' hSep hm hm' hTail hv.2 hFit
  have hl₀ := zero_lt_one.trans_le hl
  have hCompare' := hCompare hl hv hw
    (hv'.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
    (hw'.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))
    (hDiff.trans_eq (mul_div_cancel₀ δ hC₀.ne'))
  have hu := (flight_grazing_band c hm hr' hSep hε.le hTail).2.1
  have hFrozen (q d : ℝ) : Amplitude (flightGrazingFrozen c (l^2) lam q d u) := by
    rw [flightGrazingFrozen,toAmp,weighted_frozen _ _ _ _ _ (fun k => by rw [norm_neg])]
    exact amplitude_smul _ (amplitude_ordinaryPacket lam (amplitude_frozenRate q d hu))
  intro β hβ
  have hβ' := closedBall_subset_cthickening hθ ρ hβ
  have hEst := hCompare' (β,t) ⟨hβ',abs_le.mp ht⟩
  dsimp only at hEst
  rw [hFlow,B.label β (hIn hβ').1] at hEst
  let z := F.flow (energyData c (seedLabel c χ β)) t
  have hRead := hPoint β hβ
  have hA (a : Amp) := (amplitude_norm_of_X (F.gradient.linearization_X z a)).1
  refine (flight_frame_triangle (hA _) (hA _) (hFrozen _ _)).trans
    ((add_le_add hEst hRead).trans_eq ?_)
  rw [Real.sqrt_sq hl₀.le]
  ring

end QG.Scalar.Fields
