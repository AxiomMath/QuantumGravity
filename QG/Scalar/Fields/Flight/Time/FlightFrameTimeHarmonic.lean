import QG.Scalar.Fields.Flight.Time.FlightFrameTimeDivJets
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeMoment
import QG.Scalar.Fields.Flight.Time.FlightFrameTimePrice
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSignal
import Mathlib.Analysis.Complex.OperatorNorm

/-! Recover the uniform angular and radial prices of the monochromatic
probe from the Cartesian jets of a single time average. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open QG.Scalar.Measurements.Stations
open Barriers (modes)
open Geometry.Dirichlet (StationaryEnergy)
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {τ b d ε t l : ℝ} {χ : Test} {hχ : Completion χ} {θ : Param}
  {F : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}
  {W : Label → ModeIndex → QuotientPoint → ℝ}

open QG.Geometry Metric

private theorem time_complex_jets :
    ∃ C ≥ (0:ℝ), ∀ {v : Axis → Space3 → ℂ}, (∀ i, ContDiff ℝ ∞ (v i)) →
      ∀ {M : ℝ}, 0 ≤ M →
      (∀ i, ∀ k ≤ 15, ∀ a : Angle, ‖iteratedFDeriv ℝ k (v i) a.val‖ ≤ M) →
      ∀ m : ModeIndex, (angular m)^7 * ‖∫ a : Angle, ∑ i : Axis,
        v i a.val * (oddCurl (modes.atMode m) a.val i : ℂ) ∂solid‖ ≤ C * M := by
  obtain ⟨C,hC,h⟩ := flight_frame_time_div_jets
  have hs : 0 ≤ solid.real Set.univ := measureReal_nonneg
  refine ⟨2 * (solid.real Set.univ + 1) * C,by positivity,?_⟩
  intro v hv M hM bound m
  have hPart (T : ℂ →L[ℝ] ℝ) (hT : ‖T‖ = 1) (a : Angle) :
      ‖(angularLaplace^[7]) (flightFrameTimeDiv (fun i => T ∘ v i)) a.val‖ ≤ C * M := by
    refine h (v := fun i => T ∘ v i) (x := a.val) (fun i => T.contDiff.comp (hv i)) (mem_sphere_zero_iff_norm.mp a.property) hM ?_
    intro i k hk
    refine (T.norm_iteratedFDeriv_comp_left (hv i).contDiffAt (by simp)).trans ?_
    rw [hT,one_mul]
    exact bound i k hk a
  rw [mul_assoc (2 * (solid.real Set.univ + 1))]
  exact flight_frame_time_complex (v := v) (M := C*M)
    (fun i => Complex.reCLM.contDiff.comp (hv i))
    (fun i => Complex.imCLM.contDiff.comp (hv i))
    (mul_nonneg hC hM) (hPart Complex.reCLM Complex.reCLM_norm)
    (hPart Complex.imCLM Complex.imCLM_norm) m

theorem flight_frame_time_harmonic (c : Constants) {b l : ℝ} (hl : l ∈ Ioo 0 b) :
    ∃ K ≥ (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {z : Label} {τ ε : ℝ} {χ : Test} {hχ : Completion χ} {θ : Param}
      {F : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}
      {W : Label → ModeIndex → QuotientPoint → ℝ},
    StationWaveWard (2*b) (-b) u v W →
    StationOpticalWard e hχ θ z τ (2*b) (-b) F u v W →
    StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F →
    ∀ E : StationaryEnergy c, e.lift = E.lift → e.radius ≤ E.radius → b < ε →
    ∀ {ψ : ℝ → ℝ}, ContDiff ℝ ∞ ψ → ∀ (n : ℤ) (w u₀ : Label)
      {H M : ℝ}, 1 ≤ H → 0 ≤ M →
    (∀ r ∈ Ioo 0 b, ∀ i : Axis, ∀ k ≤ 15, ∀ a : Angle,
      ‖iteratedFDeriv ℝ k (flightFrameTimeMoment e z F l ψ n w u₀ r i) a.val‖ ≤
        M / (1+H+|(n:ℝ)|)^13) →
    ∀ m : ModeIndex, m.type = .odd → ∀ f : ℝ → ℂ,
      ContDiff ℝ ∞ f → tsupport f ⊆ Ioo 0 b →
      |(stationWaveSignal l (fun p => ψ p.1) (W w m) n f).re -
        (stationWaveSignal l (fun p => ψ p.1) (W u₀ m) n f).im| ≤
        (K*M) * Real.sqrt (∫ s : ℝ, ‖f s‖^2) / (1+H+(m.degree:ℝ)+|(n:ℝ)|)^13 := by
  obtain ⟨C,hC,coeff⟩ := time_complex_jets
  let L := Real.sqrt (c.gamma*c.hbar)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  refine ⟨(Real.sqrt l)⁻¹ * Real.sqrt b * (C / L),by positivity,?_⟩
  intro x e z τ ε χ hχ θ F u v W hWave hWard A E hLift hRadius he ψ hψ n w u₀
    H M hH hM hJet m hm f hf hs
  have hb := hl.1.trans hl.2
  have hH₀ := zero_le_one.trans hH
  have hReg (y : Label) : ContinuousOn (W y m) (Icc 0 l ×ˢ Ioo 0 b) := by
    intro p hp
    exact ((hWave y m hm).regular p ((neg_nonpos.mpr hb.le).trans hp.1.1)
      (by rw [two_mul]; exact add_le_add (hp.1.2.trans hl.2.le) hp.2.2.le)
      hp.2.1).continuousAt.continuousWithinAt
  let P := (C*M / L) / (1+H+(m.degree:ℝ)+|(n:ℝ)|)^13
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  refine (flight_frame_time_signal hl.1 hb hP hψ.continuous (hReg w) (hReg u₀)
    n ?_ hf hs).trans_eq ?_
  swap
  · dsimp only [P]
    generalize ((1+H+(m.degree:ℝ)+|(n:ℝ)|)^13) = a
    ring
  intro r hr
  obtain ⟨hV,hRead⟩ := flight_frame_time_moment hWard A E hLift hRadius he hl hψ n w u₀ hr
  rw [hRead m hm,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact flight_frame_time_price c m hm n hH (norm_nonneg _)
    ((coeff hV (M := M / (1+H+|(n:ℝ)|)^13) (by positivity) (hJet r hr) m).trans_eq
      (mul_div_assoc C M _).symm)

end QG.Scalar.Fields
