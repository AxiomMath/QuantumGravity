import QG.Scalar.Scattering.Radial.SoftRadialSource
import QG.Scalar.Scattering.Radial.RadialHardDilation
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity

/-! Realize radial reach by a common log-mass step on every leg. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private continuousAt_boost_joint continuousAt_rest_joint
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity
open private nullVec_smul_nonneg from QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates
open private boostTo_scale_total from QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
open private boostTo_smul from QG.Scalar.Scattering.PhaseSpace.PairBoostScreen
open private rest_smul_total from QG.Scalar.Scattering.Radial.RadialHardDilation

/-- The total with the same spatial momentum and invariant mass multiplied by `exp s`. -/
def softRadialTotal (P : Four) (s : ℝ) : Four :=
  (Real.sqrt (‖P.2‖ ^ 2 + (Real.exp s * invariantMass P) ^ 2), P.2)

/-- Transport a null leg to the rest frame, scale it, and boost to the new total. -/
def softRadialStep (P : Four) (s : ℝ) (v : Space3) : Space3 :=
  (boostTo (softRadialTotal P s) (Real.exp s • rest P (nullVec v))).2

theorem softRadialTotal_future {P : Four} (hP : P ∈ futureCone) (s : ℝ) :
    softRadialTotal P s ∈ futureCone := by
  let m := Real.exp s * invariantMass P
  have hm : 0 < m := mul_pos (Real.exp_pos _) (invariantMass_pos_of_future _ hP)
  change ‖P.2‖ < Real.sqrt (‖P.2‖ ^ 2 + m ^ 2)
  apply (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact lt_add_of_pos_right _ (sq_pos_of_pos hm)

theorem SoftRadialReach.step {n : ℕ} {w : ℝ} {p q : Shell n} (h : SoftRadialReach w p q) :
    ∃ s, |s| ≤ w ∧ ∀ i, p i = softRadialStep (total q) s (q i) := by
  obtain ⟨hp, hq, hSpatial, hShape, hWidth⟩ := h
  have hpCone := future_total_of_massShell hp
  have hqCone := future_total_of_massShell hq
  let s := Real.log (invariantMass (total p) / invariantMass (total q))
  have hs : Real.exp s = invariantMass (total p) / invariantMass (total q) :=
    Real.exp_log (div_pos hp.2 hq.2)
  have hMass : Real.exp s * invariantMass (total q) = invariantMass (total p) := by
    rw [hs, div_mul_cancel₀ _ hq.2.ne']
  have hTotal : softRadialTotal (total q) s = total p := by
    refine Prod.ext ?_ hSpatial.symm
    change Real.sqrt (‖(total q).2‖ ^ 2 + (Real.exp s * invariantMass (total q)) ^ 2) =
      (total p).1
    rw [← hSpatial, hMass, invariantMass_sq_of_future _ hpCone, add_sub_cancel,
      Real.sqrt_sq ((norm_nonneg _).trans hpCone.le)]
  refine ⟨s, hWidth, fun i => ?_⟩
  calc
    p i = shellAt (restShape p) (invariantMass (total p)) (total p) i :=
      (congrFun (shellAt_restShape p hpCone) i).symm
    _ = softRadialStep (total q) s (q i) := by
      rw [hShape, shellAt, nullVec_restShape q hqCone, smul_smul, ← div_eq_mul_inv,
        ← hs, softRadialStep, hTotal]

private theorem softRadialTotal_zero {P : Four} (hP : P ∈ futureCone) :
    softRadialTotal P 0 = P := by
  refine Prod.ext ?_ rfl
  change Real.sqrt (‖P.2‖ ^ 2 + (Real.exp 0 * invariantMass P) ^ 2) = P.1
  rw [Real.exp_zero, one_mul, invariantMass_sq_of_future _ hP, add_sub_cancel,
    Real.sqrt_sq ((norm_nonneg _).trans hP.le)]

theorem softRadialStep_zero {P : Four} (hP : P ∈ futureCone) (v : Space3) :
    softRadialStep P 0 v = v := by
  rw [softRadialStep, softRadialTotal_zero hP, Real.exp_zero, one_smul, boostTo_rest _ hP]
  rfl

theorem continuousAt_softRadialStep {P : Four} (hP : P ∈ futureCone) (s : ℝ) (v : Space3) :
    ContinuousAt (fun z : Four × ℝ × Space3 => softRadialStep z.1 z.2.1 z.2.2) (P, s, v) := by
  have hTotal : Continuous (fun z : Four × ℝ × Space3 => softRadialTotal z.1 z.2.1) := by
    unfold softRadialTotal invariantMass minkowski
    fun_prop
  have hInput : Continuous (fun z : Four × ℝ × Space3 => (z.1, nullVec z.2.2)) := by
    unfold nullVec
    fun_prop
  have hRest : ContinuousAt (fun z : Four × ℝ × Space3 => rest z.1 (nullVec z.2.2)) (P, s, v) :=
    (continuousAt_rest_joint hP (nullVec v)).comp_of_eq hInput.continuousAt rfl
  have hExp : Continuous (fun z : Four × ℝ × Space3 => Real.exp z.2.1) := by fun_prop
  exact continuous_snd.continuousAt.comp
    ((continuousAt_boost_joint (softRadialTotal_future hP s) _).comp_of_eq
      (hTotal.continuousAt.prodMk (hExp.continuousAt.smul hRest)) rfl)

private theorem softRadialTotal_smul (P : Four) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    softRadialTotal (a • P) s = a • softRadialTotal P s := by
  refine Prod.ext ?_ rfl
  simp only [softRadialTotal, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    norm_smul, Real.norm_of_nonneg ha.le, invariantMass_smul a ha.le,
    show Real.exp s * (a * invariantMass P) = a * (Real.exp s * invariantMass P) by ring,
    mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]

theorem softRadialStep_smul {P : Four} (hP : P ∈ futureCone) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (s : ℝ) (v : Space3) :
    softRadialStep (a • P) s (b • v) = b • softRadialStep P s v := by
  have hRest : rest P (b • nullVec v) = b • rest P (nullVec v) :=
    boostTo_smul (P.1, -P.2) b (nullVec v)
  simp only [softRadialStep, softRadialTotal_smul P ha s,
    boostTo_scale_total ha _ (softRadialTotal_future hP s), rest_smul_total ha hP,
    nullVec_smul_nonneg hb.le, hRest, smul_comm (Real.exp s) b, boostTo_smul, Prod.smul_snd]

end QG.Scalar.Scattering
