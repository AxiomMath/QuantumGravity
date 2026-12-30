import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import QG.Scalar.Dynamics.Einstein.MarkedWords.PlacedDefect
import QG.Scalar.Dynamics.Einstein.MovingFrames.LabelSmooth

/-! The placed-unitary defect for labels vanishing in every weighted norm. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private toAmp_toEnergy_ae from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

/-- Weighted label convergence gives the inverse-square placement price at
every fixed graph order on the moving incident band. -/
theorem ScaleLabel.placed {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (U : Unitary x.H x.H) (hU : GraphControl x.F.energy U)
    {r : ℝ} (hr : 0 < r) (hFix : ∀ v, QG.Scalar.Integration.SquareCap x r v → U v = v)
    {s : ResponseScale} {g : ℕ → Amp} (hg : ScaleLabel s.L g)
    (hSmall : ∀ j : ℕ, Tendsto (fun n => normAmp (weightAmp (labelWeight j) (g n))) atTop (𝓝 0))
    {p : ℕ → ℝ} {v : ℕ → x.H.E} (hv : ScaleColumn x.F.energy s p v) :
    let D := fun n => (S.displacement (s.L n • g n)).trans (S.scaling (s.L n))
    ScaleColumn x.F.energy s ((s.L * s.L)⁻¹ * p)
      (fun n => (D n).symm (U (D n (v n))) - v n) := by
  intro D
  let y (n : ℕ) := toEnergy c (g n)
  have hEnergy : ∀ᶠ n in atTop, ∀ j, X j (y n) ∧ xNorm j (y n) ≤
      Real.sqrt c.hbar * normAmp (weightAmp (labelWeight (j + 1)) (g n)) := by
    filter_upwards [hg.valid] with n hn j
    exact label_to_energy_bound c hn.1 j (hn.2 (j+1))
  choose B hB using fun j : ℕ => (hSmall (j + 1)).bddAbove_range
  let M (j : ℕ) := Real.sqrt c.hbar * max 0 (B j)
  have hM (j : ℕ) : 0 ≤ M j := mul_nonneg (Real.sqrt_nonneg _) (le_max_left _ _)
  have hy : ∀ᶠ n in atTop, SmoothEnergy (y n) ∧ (∀ j, xNorm j (y n) ≤ M j) ∧
      Amplitude (toAmp c (y n)) := by
    filter_upwards [hEnergy, hg.valid] with n hEn hn
    refine ⟨fun j => (hEn j).1, fun j => (hEn j).2.trans ?_,
      (amplitude_congr (toAmp_toEnergy_ae c (g n))).mpr hn.1⟩
    exact mul_le_mul_of_nonneg_left
      ((hB j (Set.mem_range_self n)).trans (le_max_right _ _)) (Real.sqrt_nonneg _)
  have hySmall : Tendsto (fun n => xNorm 1 (y n)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
      (hEnergy.mono fun _ hn => (hn 1).2)
      (by simpa only [mul_zero] using (hSmall 2).const_mul (Real.sqrt c.hbar))
  apply (scale_placed_defect S hF U hU hr hFix hM hy hySmall hv).congr
  filter_upwards [hg.valid] with n hn
  have hEq : toAmp c (y n) =ᵐ[volume] g n := toAmp_toEnergy_ae c (g n)
  have hAmp : Amplitude (toAmp c (y n)) := (amplitude_congr hEq).mpr hn.1
  have hDisp := S.displacement_congr (line_valid hAmp (s.L n)) (line_valid hn.1 (s.L n))
    (hEq.const_smul (s.L n))
  dsimp only [D]
  rw [hDisp]

end QG.Scalar.Fields
