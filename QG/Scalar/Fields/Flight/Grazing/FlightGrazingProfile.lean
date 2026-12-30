import QG.Scalar.Fields.Flight.Grazing.FlightGrazingCarrier
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingTransport
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingPacket

/-! A pair of signed launches controls the mass of the moving carrier
after projection. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter Set Metric MeasureTheory ScalarModel ScalarModel.Null Boson Canonical Canonical.Stations
open Canonical.BH.RegularFlow Canonical.StationSources QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingFlightInsertions QG.Scalar.Laboratory.PilotGrazingDatePairs QG.Scalar.Laboratory.PilotGrazingFrozenSymbol
open QG.Scalar.Measurements.Stations
open scoped ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {τ : ℝ}

open private flight_error_cost from QG.Scalar.Fields.Flight.Grazing.FlightGrazingGraph
open private grazing_triangle from QG.Scalar.Fields.Flight.Grazing.FlightGrazingPacket
open private packet_bound from QG.Scalar.Fields.Flight.Grazing.FlightGrazingWeight
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.TangentAmplitude

/-- The two residual norms on the path from zero to the observation.
The signed equation is required on the open solution interval. -/
def FlightGrazingResidual (F : EinsteinFlow c) (z f : Amp) (v : ℝ → Amp)
    (D t κ ε : ℝ) : Prop :=
  AmpCore c f ∧ (∀ s, |s| < D → AmpCore c (v s)) ∧
    ∃ b : ℝ → Amp, (∀ s, |s| < D → AmpCore c (b s)) ∧
      (∀ m, ContinuousOn (coordinates m ∘ b) (Ioo (-D) D)) ∧
      (∀ s, |s| < D → ∀ m, HasDerivAt (coordinates m ∘ v)
        (coordinates m (vectorField (F.gradient.linearization (F.flow z s) (v s))) +
          coordinates m (b s)) s) ∧
      normAmp (toAmp c (v 0 - f)) ≤ ε ∧ normAmp (v 0 - f) ≤ ε*Real.sqrt κ ∧
      ∀ s ∈ uIcc 0 t, normAmp (toAmp c (b s)) ≤ ε ∧ normAmp (b s) ≤ ε*Real.sqrt κ

private theorem launch_error (F : EinsteinFlow c) {d A δ D t κ ε : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4*D < F.time / δ)
    {z : Amp} (hz : SmoothEnergy z) (hb : xNorm 6 z ≤ δ)
    (hg : ∀ s, |s| ≤ D → xNorm 6 (F.flow z s) ≤ δ) (ht : |t| < D) (he : 0 ≤ ε)
    {f u : Amp} {v : ℝ → Amp} (h : FlightGrazingResidual F z f v D t κ ε)
    (hu : Amplitude u) (hFit : normAmp (toAmp c (v t) - u) ≤ ε) :
    normAmp (toAmp c (energyFlight F z 0 t f) - u) ≤
      (A + Real.sqrt (Fintype.card Component) * (A*D) + 1)*ε := by
  obtain ⟨hf,hv,b,hb',hc,hd,hi,_,hres⟩ := h
  obtain ⟨hZ,hErr⟩ := flight_grazing_forced F W hδ hD hz hb hg ht hf hv hb' hc hd hi
    (fun s hs => (hres s hs).1)
  rw [toAmp_sub_eq] at hErr
  rw [add_one_mul]
  exact (grazing_triangle hZ.2 (hv t ht).2 hu).trans
    (add_le_add (hErr.trans (flight_error_cost (zero_le_one.trans W.bound) he ht.le)) hFit)

/-- Two real solutions suffice. The companion solution starts on the
second quadrature, with the initial imaginary pairing normalized to one
up to the launch error. -/
theorem flight_grazing_profile (F : EinsteinFlow c) {d A δ D L : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4*D < F.time / δ)
    (hD₀ : 0 < D) (hL : 2 ≤ L) :
    ∃ U ≥ L, ∀ η > (0:ℝ), ∃ ε ∈ Ioc (0:ℝ) η,
    ∀ {z : Amp}, SmoothEnergy z → xNorm 6 z ≤ δ →
    (∀ s, |s| ≤ D → xNorm 6 (F.flow z s) ≤ δ) →
    ∀ {t κ lam : ℝ}, |t| < D → 0 < κ → 0 < lam → Real.sqrt lam ≤ L → (Real.sqrt lam)⁻¹ ≤ L →
    ∀ {f g : Amp} {v w : ℝ → Amp}, FlightGrazingResidual F z f v D t κ ε →
    FlightGrazingResidual F z g w D t κ ε →
    |(pairAmp (toAmp c f) (toAmp c g)).im - 1| ≤ ε →
    ∀ {m : Amp}, Amplitude m →
    normAmp (toAmp c (v t) - ordinaryPacket lam m) ≤ ε →
    normAmp (toAmp c (w t) - ordinaryPacket lam (Complex.I • m)) ≤ ε →
    ∀ {p : Space3} {r : ℝ}, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → 0 < r → 2*r ≤ ‖κ • p‖ →
    (∀ a, (∫ k in {k : Space3 | r ≤ ‖k-κ • p‖}, ‖m k a‖^2) ≤ ε^2) →
    let u := (ball (κ • p) r).indicator m
    let l := Real.sqrt κ
    Amplitude u ∧ Amplitude (toAmp c u) ∧ Amplitude (toEnergy c u) ∧
    normAmp (toAmp c u) ≤ U/l ∧ normAmp (toEnergy c u) ≤ U*l ∧
    |(normAmp u)^2-1| ≤ η ∧ pairAmp u (realMate u) = 0 ∧
    normAmp (toAmp c (v t) - ordinaryPacket lam u) ≤ η := by
  have hL₁ := one_le_two.trans hL
  obtain ⟨U,hU,hBand⟩ := flight_grazing_carrier c hL₁
  refine ⟨U,hU,?_⟩
  intro η hη
  obtain ⟨α,hα,hCut⟩ := hBand (η/2) (half_pos hη)
  obtain ⟨β,hβ,hMass⟩ := flight_grazing_unit F hL₁ α hα
  let K := A + Real.sqrt (Fintype.card Component) * (A*D) + 1
  have hA := zero_lt_one.trans_le W.bound
  have hK : 0 < K := by unfold K; positivity
  let ε := min (min (η/2) α) (min β (β/K))
  have hε : 0 < ε := by unfold ε; positivity
  have hεη : ε ≤ η/2 := (min_le_left ..).trans (min_le_left ..)
  have hεα : ε ≤ α := (min_le_left ..).trans (min_le_right ..)
  have hεβ : ε ≤ β := (min_le_right ..).trans (min_le_left ..)
  have hKε : K*ε ≤ β := (le_div_iff₀' hK).mp ((min_le_right ..).trans (min_le_right ..))
  refine ⟨ε,⟨hε,hεη.trans (half_le_self hη.le)⟩,?_⟩
  intro z hz hb hg t κ lam ht hκ hlam hl hi f g v w hv hw hp m hm hv' hw'
    p r hp₀ hp₁ hr hr' hTail u l
  have hUnit := hMass W hδ hD hz hb hg ht hv.1 hw.1 (hp.trans hεβ) hlam hl hi hm
    ((launch_error F W hδ hD hz hb hg ht hε.le hv (packet_bound hl hi hm).1 hv').trans hKε)
    ((launch_error F W hδ hD hz hb hg ht hε.le hw
      (packet_bound hl hi (amplitude_smul Complex.I hm)).1 hw').trans hKε)
  have hξ : κ ≤ L*‖κ • p‖ := by
    rw [norm_smul,Real.norm_of_nonneg hκ.le,mul_left_comm]
    exact le_mul_of_one_le_right hκ.le ((by norm_num : (1:ℝ) ≤ 2*(1/2)).trans
      (mul_le_mul hL hp₀ (by norm_num) (zero_le_two.trans hL)))
  have hξ' : ‖κ • p‖ ≤ L*κ := by
    rw [norm_smul,Real.norm_of_nonneg hκ.le,mul_comm]
    exact mul_le_mul_of_nonneg_right (hp₁.trans hL) hκ.le
  obtain ⟨hu,hu₀,hu₁,hU₀,hU₁,hN,hPair,hFit⟩ := hCut hκ hξ hξ' hr hr' hm hUnit
    (fun a => (hTail a).trans (pow_le_pow_left₀ hε.le hεα 2))
  refine ⟨hu,hu₀,hu₁,hU₀,hU₁,hN.trans (half_le_self hη.le),hPair,?_⟩
  have hSame := (hv.2.1 t ht).2
  rw [← ampLp_norm (amplitude_sub hSame (packet_bound hl hi hu).1),
    ampLp_sub hSame (packet_bound hl hi hu).1]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ampLp (ordinaryPacket lam m)) _).trans ?_
  have hp := (packet_bound hl hi hm).1
  have hu' := (packet_bound hl hi hu).1
  rw [← ampLp_sub hSame hp,← ampLp_sub hp hu',ampLp_norm (amplitude_sub hSame hp),
    ampLp_norm (amplitude_sub hp hu')]
  exact (add_le_add (hv'.trans hεη) (hFit hl hi)).trans_eq (add_halves η)

end QG.Scalar.Fields
