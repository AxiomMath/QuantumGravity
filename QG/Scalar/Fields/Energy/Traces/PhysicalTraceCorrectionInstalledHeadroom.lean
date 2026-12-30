import QG.Scalar.Fields.Energy.Traces.PhysicalTraceCorrectionFitHeadroom
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingWindowLeak

/-! Exponentially small outer-window errors on the actual corrected windows. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Scalar.Geometry
open PhysicalEnergyWindow NativeCountCutoff
open private additiveSpectrum from QG.Scalar.Geometry.CalibrationNative.PhysicalEnergyWindow
open NativeCoherentPlane (dirPrice)
open private plane from QG.Scalar.Geometry.CalibrationNative.NativeCoherentPlane

set_option maxHeartbeats 1000000 in
/-- The sharp bounds on the original perturbed coherent label transfer to
the installed active spectrum. In particular, removing either narrow
window from the correction costs at most its operator norm times the
same exponential leakage on that input. -/
theorem physicalTrace_registeredCorrection_installed_headroom
    {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
    {g : Guard.Cut x s J} (W : QG.Canonical.BH.Windows g) (wide : Plateau)
    (M : ℕ → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hSlow : subpower atTop r (fun j => M j + 2) 0)
    (hNarrow : ∀ j, M j + 2 ≤ W.energy.edge j)
    (hWide : ∀ j, 2 * W.energy.edge j ≤ wide.edge j) :
    ∀ᶠ j in atTop, ∀ {n : ℕ} {f : Amp} {d : Fin n → Amp},
      Amplitude f → (∀ i, Amplitude (d i)) →
      additiveCentreMean (activeWeight c s j) f ≤ M j →
      ∀ z : Fin n → ℂ, dirPrice d * ‖z‖ ≤ 1/4 →
      let E := W.activeEnergy j
      let u := x.F.D (plane f d z) x.F.o
      let T := W.energy.window E j 1
      (∀ cap ∈ ({W.energy.edge j, wide.edge j - 2 * activeWeightBound s j,
        2 * wide.edge j - activeWeightBound s j} : Set ℝ),
        ‖E.P (Ioi cap) u‖ ≤ Real.exp (-(r j) / 2)) ∧
      ‖u - T u‖ ≤ Real.exp (-(r j) / 2) ∧
      ∀ K : Op x.H, ‖ev u (T * K * T) - ev u K‖ ≤ 2 * ‖K‖ * Real.exp (-(r j) / 2) := by
  filter_upwards [physicalTrace_registeredCorrection_plane_three_tails x.F c s W.energy wide
    M hM hSlow] with j hj
  intro n f d hf hd hMean z hz E u T
  have hw : Measurable (activeWeight c s j) :=
    (measurable_scaledEdge (s.band j) (r j)).comp (by unfold frequency; fun_prop)
  have hTransport :
      Transported (additiveSpectrum x.F (activeWeight c s j) hw) E
        (LinearIsometryEquiv.refl ℂ x.H.E) := active_energy_transport W j
  have hTail (cap : ℝ) (hCap : cap ∈ ({W.energy.edge j,
      wide.edge j - 2 * activeWeightBound s j,
      2 * wide.edge j - activeWeightBound s j} : Set ℝ)) :
      ‖E.P (Ioi cap) u‖ ≤ Real.exp (-(r j) / 2) := by
    have hEq : (additiveSpectrum x.F (activeWeight c s j) hw).P (Ioi cap) u = E.P (Ioi cap) u :=
      hTransport _ measurableSet_Ioi u
    rw [← hEq]
    exact hj (hNarrow j) (hWide j) hw hf hd hMean z hz cap hCap
  have hCut := plateau_leak_sq E W.energy j (scale := 1) one_pos u
  rw [one_mul, E.mass _ _ measurableSet_Ioi] at hCut
  have hLeak : ‖u - T u‖ ≤ Real.exp (-(r j) / 2) :=
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hCut).trans (hTail _ (by simp))
  refine ⟨hTail, hLeak, fun K => ?_⟩
  have hT := plateauWindow_spec W.energy E j 1
  have hSandwich := sandwich_diag_le (M := K) hT.1 hT.2.2.1 u
  have hu : ‖u‖ = 1 := by
    change ‖x.F.D (plane f d z) x.F.o‖ = 1
    rw [LinearIsometryEquiv.norm_map]
    have hVacuum := congrArg Complex.re (vacuum_unit x.F)
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.one_re] at hVacuum
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hVacuum)
  rw [hu, mul_one] at hSandwich
  exact hSandwich.trans (mul_le_mul_of_nonneg_left hLeak (by positivity))

end QG.Scalar.Fields
