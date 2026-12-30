import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckBudget
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckStage
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckCenter
import QG.Scalar.Fields.Newton.Activation.NewtonGramSoft

/-! The signed scalar on the two actual lower edges. -/

noncomputable section
open Set MeasureTheory
open scoped Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Canonical.CellRegion
open private trialOrderedHeight trialOrderedBiasCorrection trialOrderedDamping trialOrderedGuard
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

variable {c : Constants} {x : Realized c} {F : Profiles}
    {a C₀ b₀ ℓ : ℝ} {ha : 0 < a} {j b : ℕ} {hj : 3 ≤ j}
    {hb : 0 < (b:ℝ)} {hbj : (b:ℝ) ≤ (j:ℝ)^18} {hℓ : 0 < ℓ}
    {ps : List TrialRealTaylorTerm}
    {S : TrialOrderedGramStageData x F ha C₀ b₀ (c.mass/4800) hj hb hbj hℓ ps}

private theorem edgePair (i : Fin 2) : (i.val:ℝ)+1 = 1 ∨ (i.val:ℝ)+1 = 2 := by
  fin_cases i <;> norm_num

set_option maxHeartbeats 1200000 in
/-- Only the first raw Taylor mass needs the local lower bound, even
though the signed correction uses both copies. The two measured centers
and the polynomials are exactly those of the registered trial. -/
theorem trialPlanckSoft_cone (hS : S.controls) (hC : 0 < C₀) (hj₅ : 5 ≤ j)
    (hBudget : TrialOrderedStageBudgets (7/18432) a (2/230400) b j)
    {f : Amp} (hf : Amplitude (toEnergy c f)) {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (w : ℝ → ℝ × ℝ × ℝ)
    (hW : ∀ q, q = 1 ∨ q = 2 → |(w q).1| ≤ b₀*a^3 ∧
      |(w q).2.1| ≤ (4*c.mass*a)^3 ∧ |(w q).2.2| ≤ (4*c.mass*a)^3 / b) :
    let y := trialOrderedShellAmplitude (r/L) (toEnergy c f)
    normAmp y ^ 2 ∈ Icc (c.mass*a/2) (2*(c.mass*a)) →
    -((normAmp y ^ 2)^2 * trialOrderedPhysicalDefect y) ≤ (w 1).1 →
      -(1 - trialOrderedStageGamma j / 2) * ((normAmp y ^ 2 / c.mass)^2 *
        trialOrderedPhysicalDefect y) ≤ newtonGramSoftValue S f L r w := by
  intro y hv hM
  let q (i : Fin 2) := (i.val:ℝ)+1
  let h := trialOrderedStageHeight b
  let z (i : Fin 2) := newtonOrderedCenter c F j (q i) r h f L
  let M (i : Fin 2) := (1 - 3 * Real.exp (-(j:ℝ))) * S.saturation.eval (w (q i)).1
  have hmass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hy : Amplitude y := trialOrderedShellAmplitude_valid (div_pos hr hL) hf
  have hcap (i) : |M i| ≤ 2*(b₀*a^3) :=
    (trialPlanckSaturation hS (hW _ (edgePair i)).1
      (abs_nonneg _) (neg_abs_le _)).2
  have hbd (i) : |M i| ≤ 2/230400 * (c.mass*a)^3 := by
    refine (hcap i).trans_eq ?_
    rw [hS.1.2]
    ring
  have hz (i) := trialPlanckCenter c F j (q i) h hf hL hr
  have hmeas (i) : 0 ≤ (z i).2.1 ∧ (z i).2.1 ≤ (z i).1 ∧
      0 ≤ trialOrderedPhysicalDefect y := by
    have hΩ : Measurable (omega c 1) := by unfold omega; fun_prop
    have hB := trialOrderedMeasured_bounds hy
      ((trialThetaAtLowerEdge_continuous F j (q i)).measurable.comp hΩ)
      (fun k => trialThetaAtLowerEdge_range F j (q i) (omega c 1 k))
    dsimp only [z]
    rw [(hz i).1,(hz i).2]
    exact ⟨mul_nonneg (by positivity) (norm_nonneg _),
      mul_le_mul_of_nonneg_left hB.2.2.1 (by positivity),hB.2.1.1⟩
  have hD := mul_nonneg (sq_nonneg (normAmp y ^ 2)) (hmeas 0).2.2
  have hraw := (trialPlanckSaturation hS (hW 1 (Or.inl rfl)).1 hD hM).1
  have h₁ : -((normAmp y ^ 2)^2 * trialOrderedPhysicalDefect y) ≤ M 0 := by
    rw [show M 0 = (1 - 3 * Real.exp (-(j:ℝ))) * S.saturation.eval (w 1).1 by simp [M,q]]
    exact le_trans (by linarith only [mul_nonneg (Real.exp_pos (-(j:ℝ))).le hD]) hraw
  have hcone := trialPlanckStage_cone c F hj₅ ha le_rfl hBudget hy hv S.slack z M
    (fun i => (w (q i)).2.1) (fun i => (w (q i)).2.2) hz
    (fun i => trialPlanckSlack hS hC (hcap i) (hmeas i).1 (hmeas i).2.1)
    h₁ hbd (fun i => (hW _ (edgePair i)).2.1) (fun i => (hW _ (edgePair i)).2.2)
  refine hcone.trans_eq ?_
  have hγ : trialOrderedStageGamma j = trialOrderedDamping j := by
    rw [trialOrderedStageGamma, zpow_neg]
    rfl
  have he : q 0 = 1 := by simp [q]
  have he' : q 1 = 2 := by norm_num [q]
  simp only [trialOrderedTwo, z, M, he, he', hγ, newtonGramSoftValue, newtonOrderedCopyValue,
    newtonBiasedCopyValue, h, trialOrderedStageHeight, trialOrderedStageBias, trialOrderedStageBeta,
    trialOrderedHeight, trialOrderedGuard, trialOrderedBiasCorrection]
  ring

end QG.Scalar.Scattering
