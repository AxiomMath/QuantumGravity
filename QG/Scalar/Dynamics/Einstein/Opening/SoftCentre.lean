import QG.Scalar.Dynamics.Einstein.Opening.OpeningFamily
import QG.Scalar.Dynamics.Einstein.Opening.SoftScalar
import QG.Scalar.Geometry.Dirichlet.Agreement
import QG.Scalar.Geometry.Flow.WordNorm

/-! Uniform weighted and scalar estimates for soft fitted centres. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson QG.Geometry
open QG.Scalar.Geometry (energyData_smul xNorm_smul xNorm_add_le xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_zero_eq_normAmp)
open private compactDataBound from QG.Scalar.Dynamics.Einstein.Opening.OpeningFamily

set_option autoImplicit false

/-- Relative errors at each weighted order give bounded soft centres,
an order-two bound proportional to strength, and the relative scalar estimate. -/
theorem relative_soft_centre (c : Constants) {m : ℕ} (z : Fin m → Label)
    {b : ℕ → ℝ} {u : ℕ → Label} {y : ℕ → Amp}
    (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ n, u n ∈ Submodule.span ℝ (Set.range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n)
    (hy : ∀ n, SmoothEnergy (y n))
    (hClose : ∀ j : ℕ, ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      xNorm j (y n - energyData c (b n • u n)) ≤ δ * b n) :
    (∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧ ∀ n j, xNorm j (y n) ≤ M j) ∧
    (∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop, xNorm 2 (y n) ≤ K * b n) ∧
    ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      |normAmp (y n)^2 - (einsteinChart c).energy (b n • u n)| ≤ δ * (b n)^2 := by
  classical
  let K := {a | a ∈ Submodule.span ℝ (Set.range z) ∧ freeEnergy a = 1}
  have hK : IsCompact K := Fields.isCompact_freeEnergyUnitPlane c z
  have hSpan : K ⊆ Submodule.span ℝ (Set.range z) := fun _ ha => ha.1
  have hBounds (j : ℕ) : ∃ B ≥ (0 : ℝ), ∀ n, xNorm j (energyData c (u n)) ≤ B := by
    obtain ⟨B, hB, hData⟩ := compactDataBound (c := c) z K hK hSpan j
    exact ⟨B, hB, fun n => (hData (u n) ⟨(hu n).1, (hu n).2.1⟩).1⟩
  choose B hB hData using hBounds
  have hScaled (j : ℕ) : ∀ᶠ n in atTop, xNorm j (y n) ≤ (1 + B j) * b n := by
    filter_upwards [hClose j 1 zero_lt_one] with n hn
    let w := energyData c (b n • u n)
    have hw : X j w := Canonical.CarrierLabels.smoothLabels c (b n • u n) j
    have hTriangle : xNorm j (y n) ≤ xNorm j (y n - w) + xNorm j w := by
      simpa only [sub_add_cancel] using xNorm_add_le (x_sub (hy n j) hw) hw
    have hScale : xNorm j w ≤ B j * b n := by
      change xNorm j (energyData c (b n • u n)) ≤ _
      rw [energyData_smul, xNorm_smul _ (Canonical.CarrierLabels.smoothLabels c (u n) j),
        abs_of_pos (hu n).2.2, mul_comm (B j)]
      exact mul_le_mul_of_nonneg_left (hData j n) (hu n).2.2.le
    exact hTriangle.trans ((add_le_add hn hScale).trans_eq (by rw [add_mul]))
  have hUniform (j : ℕ) : ∃ M ≥ (0 : ℝ), ∀ n, xNorm j (y n) ≤ M := by
    have hZero : Tendsto (fun n => xNorm j (y n)) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun n => xNorm_nonneg j (y n)) (hScaled j)
        (by simpa only [mul_zero] using hb.const_mul (1 + B j))
    obtain ⟨M, hM⟩ := hZero.bddAbove_range
    have hAll (n : ℕ) : xNorm j (y n) ≤ M := hM (mem_range_self n)
    exact ⟨M, (xNorm_nonneg j (y 0)).trans (hAll 0), hAll⟩
  choose M hM hUniform using hUniform
  refine ⟨⟨M, hM, fun n j => hUniform j n⟩, ⟨1 + B 2, add_nonneg zero_le_one (hB 2), hScaled 2⟩, ?_⟩
  intro δ hδ
  obtain ⟨τ, hτ, hScalar⟩ := relative_soft_scalar c z δ hδ
  filter_upwards [hb.eventually_lt_const hτ, hClose 0 τ hτ] with n hSmall hn
  have hAmp := hy n 0
  change Amplitude (fun k => ScalarModel.bracket k ^ (0 : ℕ) • y n k) at hAmp
  rw [xNorm_zero_eq_normAmp] at hn
  exact hScalar (u n) (hu n).1 (hu n).2.1 (b n) (hu n).2.2 hSmall.le (y n)
    (by simpa only [pow_zero, one_smul] using hAmp) hn

end QG.Scalar.Dynamics.Einstein
