import QG.Scalar.Dynamics.Radiation.Shares.BroadShareSum

/-! The pulse limit and drift difference give the complementary
coefficient of a radial wait. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Recognition hiding duration
open QG.Scalar.Geometry (xNorm_smul x_smul)
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private toAmp_smul_eq from QG.Scalar.Geometry.Flow.TangentAmplitude
open private closingJetError_of_bound from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetCoefficient
open private freeFlight_add_amp from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListAlgebra

set_option autoImplicit false

/-- An eventually contractive scalar preserves the vanishing coefficient error. -/
theorem BroadCoefficientError.smul {c : Constants} {u : ℕ → Amp}
    (h : BroadCoefficientError c u) {α : ℕ → ℝ} (hα : ∀ᶠ n in atTop, |α n| ≤ 1) :
    BroadCoefficientError c (fun n => α n • u n) := by
  intro m
  apply closingJetError_of_bound (ε := fun n => normAmp (toAmp c (u n)) + xNorm m (u n))
    ?_ (h m).2
  filter_upwards [(h m).1, hα] with n hValid hn
  refine ⟨?_, x_smul _ hValid.2, ?_⟩
  · rw [toAmp_smul_eq]
    exact line_valid hValid.1 _
  · rw [toAmp_smul_eq, normAmp_real_smul _ hValid.1, xNorm_smul _ hValid.2, ← mul_add]
    exact mul_le_of_le_one_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hn

/-- Subtracting the drift difference from the full pulse isolates the
rotation difference in the unshared part of the wait. -/
theorem broad_share_limit {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {B : Shear c} {L k : ℕ → ℝ} {T : ℝ} {u p : Amp}
    {q : ℕ → Amp} (hL : Tendsto L atTop atTop) (hk : ∀ n, k n ∈ Icc (0:ℝ) 1)
    (hu : Annular u)
    (hPulse : BroadCoefficientError c (fun n =>
      toEnergy c p - pulseCoefficient w completedSectors (newtonCubicContact C w) B T u (L n)))
    (hHigh : BroadCoefficientError c (fun n => toEnergy c (q n - (1 - k n) •
      (p - (freeFlight T (broadFreeDrift B (L n) u) - broadFreeDrift B (L n) (freeFlight T u)))))) :
    BroadCoefficientError c (fun n =>
      toEnergy c (q n - broadShareComplement C w (k n) (L n) T u)) := by
  have hα : ∀ᶠ n in atTop, |1 - k n| ≤ 1 := Eventually.of_forall fun n => by
    rw [abs_of_nonneg (sub_nonneg.mpr (hk n).2)]
    exact sub_le_self _ (hk n).1
  apply ((hPulse.smul hα).flight_add 0 hHigh).congr
  filter_upwards [hL.eventually (broad_free_primitive_flight C w B T hu)] with n hn
  rw [freeFlight_zero]
  filter_upwards [hn] with x hx
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  rw [← hx]
  simp only [broadShareComplement, broadFreePrimitive, freeFlight_add_amp, toEnergy,
    weightedAmp, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  module

end QG.Scalar.Dynamics.Radiation
