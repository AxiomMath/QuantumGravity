import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckAmplitude
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedStageBudgets
import QG.Scalar.Fields.Newton.Activation.NewtonCopyColumn
import QG.Scalar.Fields.Newton.Activation.NewtonGateColumn

/-! The physical cone price of the signed ordered word. Use the
two actual measured edges, evaluate the gate at the Planck mass
coordinate and return each copy to energy units. -/

noncomputable section

open Set MeasureTheory
open scoped Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Canonical.CellRegion
open private trialOrderedMeasuredAngle from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasurements
open private trialOrderedAbsSubtraction from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft

variable (c : Constants) (F : Profiles) {j b : ℕ} {a : ℝ}

private def angle (z : ℝ) := Real.pi / 2 * Real.smoothTransition (16*z-1)
private def clip (a x : ℝ) := 1 - Real.smoothTransition (x/(4*a)-1)

private theorem clip_one (ha : 0 < a) (x : ℝ) (hx : x ≤ 4*a) : clip a x = 1 := by
  have h : x/(4*a) ≤ 1 := (div_le_one (by positivity)).mpr hx
  rw [clip,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),sub_zero]

/-- The observed sine, measured length and nonlinear gate of one
copy, at the exact coordinates used for the column comparison. -/
private theorem measured_gate (h : ℝ) (p : ℝ[X]) (y : Amp)
    (q : TrialOrderedClassicalCopy) (z : ℝ × ℝ × ℝ)
    (hv : z.1 = trialOrderedMeasuredV y q.taper)
    (hb : z.2.1 = ‖trialOrderedMeasuredB y q.taper‖) :
    trialOrderedSine a angle (trialOrderedMeasuredDefect y q.taper) =
      trialOrderedSineSymbol a z ∧
    trialOrderedMeasuredSlack a h (clip a) y q = q.mass + trialOrderedLengthSymbol a h z ∧
    trialOrderedMeasuredGate a h angle Real.smoothTransition (clip a) p y q =
      newtonGateValue a h p z q.mass := by
  have hL : trialOrderedMeasuredSlack a h (clip a) y q =
      q.mass + trialOrderedLengthSymbol a h z := by
    simp only [trialOrderedMeasuredSlack,trialOrderedSlack,trialOrderedLengthSymbol,clip,hv,hb,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_pow,show (4:ℕ) = 2*2 by rfl,← pow_mul]
  refine ⟨?_,hL,?_⟩
  · simp only [trialOrderedSine,trialOrderedMeasuredDefect,angle,trialOrderedSineSymbol,
      trialOrderedMeasuredAngle,hv,hb]
  · simp only [trialOrderedMeasuredGate,trialOrderedGate,trialOrderedSine,trialOrderedStep,
      trialOrderedMeasuredDefect,angle,newtonGateValue,trialOrderedSineSymbol,
      trialOrderedCosineSymbol,trialOrderedDefectSymbol,trialOrderedMeasuredAngle,
      hL,hv,hb,mul_div_assoc]

/-- Measured energy and momentum are divided by m. The mass and
the two Gram inputs are physical cubic values. The subtraction
coordinate remains the measured one from the same lower edge. -/
theorem trialPlanckStage_cone (hj : 5 ≤ j) (ha : 0 < a)
    {τ pCap : ℝ} (hτ : τ ≤ 7 / 18432) (hBudget : TrialOrderedStageBudgets τ a pCap b j)
    {y : Amp} (hy : Amplitude y) (hv : normAmp y ^ 2 ∈ Icc (c.mass*a/2) (2*(c.mass*a)))
    (p : ℝ[X]) (z : Fin 2 → ℝ × ℝ × ℝ) (M E₀ Eν : Fin 2 → ℝ)
    (hz : ∀ i, let θ := fun k => trialThetaAtLowerEdge F j ((i.val:ℝ)+1) (omega c 1 k)
      (z i).1 = c.mass⁻¹ * trialOrderedMeasuredV y θ ∧
      (z i).2.1 = c.mass⁻¹ * ‖trialOrderedMeasuredB y θ‖)
    (hslack : ∀ i, let h := trialOrderedStageHeight b
      let t := c.mass⁻¹ ^ 3 * M i + trialOrderedLengthSymbol a h (z i)
      p.eval t ∈ Icc (0:ℝ) 1 ∧
      |p.eval t - Real.smoothTransition (h*t/a^3-1)| ≤ trialOrderedStageAccuracy j)
    (hM : -((normAmp y ^ 2)^2 * trialOrderedPhysicalDefect y) ≤ M 0)
    (hCap : ∀ i, |M i| ≤ pCap * (c.mass*a)^3)
    (hE : ∀ i, |E₀ i| ≤ (4*c.mass*a)^3)
    (hEν : ∀ i, |Eν i| ≤ (4*c.mass*a)^3 / (b:ℝ)) :
    let copy := fun i : Fin 2 =>
      let gate := newtonGateValue a (trialOrderedStageHeight b) p (z i) (c.mass⁻¹ ^ 3 * M i)
      newtonCopyValue (trialOrderedStageBias j) (trialOrderedStageGamma j)
        (trialOrderedStageBeta a j) (M i) gate (trialOrderedSubtractionSymbol a (z i)) (E₀ i) (Eν i)
    (-(1 - trialOrderedStageGamma j / 2)) * ((normAmp y ^ 2 / c.mass)^2 *
        trialOrderedPhysicalDefect y) ≤
      c.mass⁻¹ ^ 2 * trialOrderedTwo (trialOrderedSineSymbol a (z 0)) (copy 0) (copy 1) := by
  intro copy
  let h := trialOrderedStageHeight b
  let β := trialOrderedStageBeta a j
  let γ := trialOrderedStageGamma j
  let δ := trialOrderedStageBias j
  let u := c.mass⁻¹ ^ 3
  let Y := trialPlanckAmplitude c y
  let θ (i : Fin 2) := fun k => trialThetaAtLowerEdge F j ((i.val:ℝ)+1) (omega c 1 k)
  let q (i : Fin 2) : TrialOrderedClassicalCopy :=
    ⟨θ i,u*M i,u*E₀ i,u*Eν i,trialOrderedSubtractionSymbol a (z i)⟩
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hu : 0 ≤ u := by unfold u; positivity
  obtain ⟨hy',he,hd⟩ := trialPlanckAmplitude_spec c hy
  have hv' : normAmp Y ^ 2 ∈ Icc (a/2) (2*a) := by
    rw [he]
    constructor
    · rw [le_inv_mul_iff₀ hm,← mul_div_assoc]
      exact hv.1
    · rw [inv_mul_le_iff₀ hm,mul_left_comm]
      exact hv.2
  have hh : 0 < h := (by norm_num : (0:ℝ) < 4).trans_le (le_max_left _ _)
  have hz' (i : Fin 2) := measured_gate (a := a) h p Y (q i) (z i)
    ((hz i).1.trans (trialPlanckAmplitude_measured c y (θ i)).1.symm) (by
      change (z i).2.1 = ‖trialOrderedMeasuredB (trialPlanckAmplitude c y) (θ i)‖
      rw [(trialPlanckAmplitude_measured c y (θ i)).2,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
      exact (hz i).2)
  have hM' : -((normAmp Y ^ 2)^2 * trialOrderedPhysicalDefect Y) ≤ (q 0).mass := by
    rw [he,hd]
    exact le_trans (le_of_eq (by dsimp only [u]; ring)) (mul_le_mul_of_nonneg_left hM hu)
  have hcap (i) : |(q i).mass| ≤ pCap * a^3 := by
    change |u * M i| ≤ _
    rw [abs_mul,abs_of_nonneg hu]
    exact (mul_le_mul_of_nonneg_left (hCap i) hu).trans_eq (by unfold u; field_simp)
  have hR (i) :
      |trialOrderedCorrection δ β (q i).mass (q i).extraEnergy (q i).reserveEnergy
        (q i).reserveProfile| ≤ trialOrderedStageReserveCap a pCap b j * a^3 := by
    have hδ : 0 ≤ δ := by
      have hje : (3:ℝ) ≤ Real.exp j := by
        have hj' : (5:ℝ) ≤ j := by exact_mod_cast hj
        linarith [Real.add_one_le_exp (j:ℝ)]
      have hden : 0 ≤ 1 - 3 * Real.exp (-(j:ℝ)) := by
        rw [Real.exp_neg,← div_eq_mul_inv]
        exact sub_nonneg.mpr ((div_le_one (Real.exp_pos _)).mpr hje)
      exact div_nonneg (by positivity) hden
    have hβ : 0 ≤ β := by unfold β trialOrderedStageBeta; positivity
    apply trialOrderedCorrection_cap hδ hβ (hcap i) _ _ (trialOrderedAbsSubtraction a (z i))
    · change |u*E₀ i| ≤ _
      rw [abs_mul,abs_of_nonneg hu]
      exact (mul_le_mul_of_nonneg_left (hE i) hu).trans_eq (by unfold u; field_simp)
    · change |u*Eν i| ≤ _
      rw [abs_mul,abs_of_nonneg hu]
      refine (mul_le_mul_of_nonneg_left (hEν i) hu).trans_eq ?_
      rw [← mul_div_assoc]
      congr 1
      unfold u
      field_simp
  have hφ (x : ℝ) (hx : x ≤ 1/16) : angle x = 0 := by
    rw [angle,Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]
  have hΩ : Measurable (omega c 1) := by unfold omega; fun_prop
  have H := trialOrderedMeasuredTwo_cone hy' ha hh hv' (trialOrderedStageGamma_mem_Icc j)
    angle Real.smoothTransition (clip a) p q
    (fun i => (trialThetaAtLowerEdge_continuous F j _).measurable.comp hΩ)
    (fun i k => trialThetaAtLowerEdge_range F j _ _)
    hφ (fun _ hx => Real.smoothTransition.zero_of_nonpos hx)
    (fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) (clip_one ha)
    (fun i => by rw [(hz' i).2.1]; exact (hslack i).1)
    (fun i => by dsimp only; rw [(hz' i).2.1]; exact (hslack i).2)
    hM' hcap hR (hBudget.exterior.trans hτ) hBudget.far hBudget.near
  have hc (i : Fin 2) : trialOrderedMeasuredCopy a h δ γ β angle Real.smoothTransition (clip a)
      p Y (q i) = u * copy i := by
    rw [trialOrderedMeasuredCopy,(hz' i).2.2]
    dsimp only [q,copy,trialOrderedCopy,trialOrderedCorrection,newtonCopyValue,δ,γ,β,h,u]
    ring
  unfold trialOrderedMeasuredTwo at H
  rw [hc,hc,(hz' 0).1,he,hd] at H
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left H hm.le).trans_eq ?_)
  · field_simp
  · unfold trialOrderedTwo u
    field_simp

end QG.Scalar.Scattering
