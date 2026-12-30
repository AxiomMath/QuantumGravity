import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLowerEdgeProfiles
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
import QG.Scalar.Scattering.PhaseSpace.PairMeasurable

/-! Free occupation measurements in one selected lower-edge copy. -/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.CellRegion Canonical.RadialDelay
open private weightedEnergy_measurable omega_measurable
  from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveCarrier
open private weightedEnergy_perm from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private softLambda from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

variable {c : Constants} (F : Profiles) (j : ℕ) (q r : ℝ)

local notation "θ" => trialThetaAtLowerEdge F j q

/-- The measured energy and momentum use the same lower edge on every
leg, with the original physical total occupation preserved. -/
def trialOrderedMeasuredEnergy {n : ℕ} (k : Shell n) : ℝ :=
  weightedEnergy c r (fun w => θ w ^ 2) k

def trialOrderedMeasuredMomentum {n : ℕ} (k : Shell n) : Space3 :=
  r⁻¹ • ∑ i, (legEnergy c (k i) * θ (omega c r (k i)) ^ 2) • unitDirection (k i)

theorem trialOrderedMeasuredMomentum_le {n : ℕ} (k : Shell n) (hr : 0 < r) :
    ‖trialOrderedMeasuredMomentum (c := c) F j q r k‖ ≤ trialOrderedMeasuredEnergy (c := c) F j q r k := by
  have h (i : Fin n) : 0 ≤ legEnergy c (k i) * θ (omega c r (k i))^2 := by
    have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
    exact mul_nonneg (div_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) hm.le) (sq_nonneg _)
  rw [trialOrderedMeasuredMomentum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  unfold trialOrderedMeasuredEnergy weightedEnergy
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hr.le)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_of_nonneg (h i)]
  exact mul_le_of_le_one_right (h i) (norm_unitDirection_le_one _)

private theorem trialOrderedMeasuredMomentum_measurable (n : ℕ) :
    Measurable (trialOrderedMeasuredMomentum (c := c) F j q r : Shell n → Space3) := by
  unfold trialOrderedMeasuredMomentum
  have hm : Measurable (fun k : Shell n => ∑ i, (legEnergy c (k i) *
      θ (omega c r (k i))^2) • unitDirection (k i)) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    have hk : Measurable (fun k : Shell n => k i) := measurable_pi_apply i
    have he : Measurable (legEnergy c) := by unfold legEnergy; fun_prop
    apply ((he.comp hk).mul
      (((trialThetaAtLowerEdge_continuous F j q).measurable.comp ((omega_measurable c r).comp hk)).pow_const 2)).smul
    unfold unitDirection
    exact hk.norm.inv.smul hk
  exact hm.const_smul r⁻¹

private theorem trialOrderedMeasuredMomentum_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    trialOrderedMeasuredMomentum (c := c) F j q r (k ∘ σ) =
      trialOrderedMeasuredMomentum (c := c) F j q r k := by
  simp only [trialOrderedMeasuredMomentum, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => (legEnergy c (k i) * θ (omega c r (k i)) ^ 2) • unitDirection (k i))]

theorem trialOrderedMeasuredEnergy_first {n : ℕ} (k : Shell n) (hj : 3 ≤ j) :
    trialOrderedMeasuredEnergy (c := c) F j 1 r k = V c F j r k := by
  simp only [trialOrderedMeasuredEnergy, trialThetaAtLowerEdge_one F hj, V]

theorem trialOrderedMeasuredMomentum_first {n : ℕ} (k : Shell n) (hj : 3 ≤ j) :
    trialOrderedMeasuredMomentum (c := c) F j 1 r k = vectorV c F j r k := by
  simp only [trialOrderedMeasuredMomentum, trialThetaAtLowerEdge_one F hj, vectorV]

private def trialOrderedSubtractionFilter (h w : ℝ) : ℝ :=
  Real.smoothTransition (4 * h * w - 3) * Real.smoothTransition (3 - 4 * w / h)

/-- The three jointly measured labels are the selected energy, momentum
norm, and the energy read with the reserve filter. -/
def trialOrderedMeasurement (h : ℝ) : ShellObservable (ℝ × ℝ × ℝ) where
  value n k := (trialOrderedMeasuredEnergy (c := c) F j q r k,
    ‖trialOrderedMeasuredMomentum (c := c) F j q r k‖,
    weightedEnergy c r (fun w => trialOrderedSubtractionFilter h w ^ 2) k)
  measurable n := by
    have hF : Continuous (fun w : ℝ => trialOrderedSubtractionFilter h w ^ 2) := by
      unfold trialOrderedSubtractionFilter
      fun_prop
    exact Measurable.prodMk
      (weightedEnergy_measurable c r ((trialThetaAtLowerEdge_continuous F j q).measurable.pow_const 2) n)
      ((trialOrderedMeasuredMomentum_measurable (c := c) F j q r n).norm.prodMk
        (weightedEnergy_measurable c r hF.measurable n))
  perm _ σ k := by
    simp only [trialOrderedMeasuredEnergy, weightedEnergy_perm, trialOrderedMeasuredMomentum_perm]

private def trialOrderedMeasuredAngle (a : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  (Real.pi/2) * Real.smoothTransition (16 * ((z.1^2 - z.2.1^2)/a^2) - 1)

def trialOrderedSineSymbol (a : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  Real.sin (trialOrderedMeasuredAngle a z)

def trialOrderedCosineSymbol (a : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  Real.cos (trialOrderedMeasuredAngle a z)

def trialOrderedDefectSymbol (a h : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  Real.smoothTransition (h * ((z.1^2 - z.2.1^2)/a^2) - 1)

def trialOrderedSubtractionSymbol (a : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  softLambda a z.2.2

def trialOrderedLengthSymbol (a h : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  let b := 1 - Real.smoothTransition (z.1 / (4*a) - 1)
  let v := b*z.1
  let p := b*z.2.1
  v^2 * (v - Real.sqrt (p^2 + (a / h^2)^2))

theorem trialOrderedLengthSymbol_bound {a h : ℝ} (ha : 0 < a) {z : ℝ × ℝ × ℝ}
    (hz₁ : 0 ≤ z.2.1) (hz₂ : z.2.1 ≤ z.1) :
    |trialOrderedLengthSymbol a h z| ≤ (8*a)^2 * (16*a+a/h^2) := by
  let b := 1 - Real.smoothTransition (z.1 / (4*a) - 1)
  let v := b*z.1
  let p := b*z.2.1
  have hb : 0 ≤ b := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hb₁ : b ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
  have hv : 0 ≤ v := mul_nonneg hb (hz₁.trans hz₂)
  have hp : 0 ≤ p := mul_nonneg hb hz₁
  have hpv : p ≤ v := mul_le_mul_of_nonneg_left hz₂ hb
  have hv₁ : v ≤ 8*a := by
    by_cases hl : z.1 ≤ 8*a
    · exact (mul_le_of_le_one_left (hz₁.trans hz₂) hb₁).trans hl
    have hs : 1 ≤ z.1 / (4*a) - 1 := by
      have h := (le_div_iff₀ (show 0 < 4*a by positivity)).mpr
        (show 2*(4*a) ≤ z.1 by linarith)
      linarith
    dsimp [v, b]
    rw [Real.smoothTransition.one_of_one_le hs, sub_self, zero_mul]
    positivity
  have hs : Real.sqrt (p^2+(a/h^2)^2) ≤ 8*a + a/h^2 := by
    have hA : 0 ≤ a/h^2 := by positivity
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hP := pow_le_pow_left₀ hp (hpv.trans hv₁) 2
    nlinarith [mul_nonneg ha.le hA]
  change |v^2 * (v - Real.sqrt (p^2 + (a/h^2)^2))| ≤ _
  rw [abs_mul, abs_of_nonneg (sq_nonneg v)]
  apply mul_le_mul (pow_le_pow_left₀ hv hv₁ _) _ (abs_nonneg _) (sq_nonneg _)
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg hv, abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith)

end QG.Scalar.Scattering
