import QG.Scalar.Measurements.Stations.Waves.StationWaveStrip
import QG.Scalar.Measurements.Stations.Waves.StationWaveVelocity

/-! Two consecutive radial time-jet norms are controlled by the cut energy. -/

open Filter MeasureTheory Set QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The physical mass controls the lower jet on the closed cone, and the
zero extension removes the exterior contribution. -/
theorem StationTraceJets.velocity {d e N : ℕ} {a b B H t : ℝ} {u v : ℝ × ℝ → ℝ}
    {I : Band} {X : ℝ → ℝ} {Z : StationCellCore} {p : StationCellPoint}
    {A : Fin (e+1) → ℕ → ℝ} {mass : ModeIndex → ℝ} {G : Profile} {F : ℕ → Profile}
    (h : StationTraceJets I X Z p e N H A mass G F)
    (hB : 1 ≤ B) (hX : B⁻¹ ≤ X I.A) (hBox : StationWaveControl b a B d u v)
    (hde : d ≤ e) {m : ModeIndex} {Y : ℝ × ℝ → ℝ}
    (hY : StationWaveField b a d (stationWavePotential id u v m) Y (fun i => F i m))
    (ht : t ∈ Ico a b) {j : ℕ} (hj : j ≤ d)
    {U V : Lp ℝ 2 (volume : Measure ℝ)}
    (hu : ⇑U =ᵐ[volume] fun x => if 0 < x then stationWaveTime (stationWaveInside b Y) j (t,x) else 0)
    (hv : ⇑V =ᵐ[volume] fun x => if 0 < x then stationWaveTime (stationWaveInside b Y) (j+1) (t,x) else 0) :
    ‖U‖^2 + ‖V‖^2 ≤ stationWaveCut b t u m Y j := by
  obtain ⟨hi, hIntegral⟩ := h.full hB hX hBox hde hY ht hj
  rw [← hIntegral]
  refine stationWaveVelocity hu hv ?_ hi
  intro x hx
  by_cases hcut : t+x ≤ b
  · right
    have hCoeff : 0 ≤ 1+x^2*u (t,x) :=
      (inv_nonneg.mpr (zero_le_one.trans hB)).trans ((hBox.bounds (t,x) ht.1 hcut hx.le).2.1)
    have hAngular : 0 ≤ angular m := by unfold angular; positivity
    change 1 ≤ 1 + angular m * (1+x^2*u (t,x)) / x^2
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hAngular hCoeff) (sq_nonneg x))
  · left
    have hNear : ∀ᶠ s in 𝓝 t, b < s+x :=
      (continuous_id.add continuous_const).continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hcut))
    have hZero : (fun s => stationWaveInside b Y (s,x)) =ᶠ[𝓝 t] (fun _ => 0) :=
      hNear.mono fun _ hs => ite_eq_right hs.not_gt
    simpa [stationWaveTime] using hZero.iteratedDeriv_eq j

end QG.Scalar.Measurements.Stations
