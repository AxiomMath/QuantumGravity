import QG.Recognition.JointReadings
import QG.Recognition.Preparation

/-! Volumes I and V · The intermediate Hilbert spaces include all ports, records, failure
arms and dilation environments. Only the initial space needs a finite basis. -/

noncomputable section
open Filter
open scoped InnerProductSpace Topology
namespace QG.Witness
open ScalarModel Recognition

variable {F K : Hilbert} {d : ℕ}

/-- The error for a single step, before processing the rest of the experiment. -/
def columnNorm (b : OrthonormalBasis (Fin d) ℂ F.E) (T : Between F K) : ℝ :=
  Real.sqrt (∑ j, ‖T (b j)‖ ^ 2)

theorem norm_le_columns (b : OrthonormalBasis (Fin d) ℂ F.E) (T : Between F K) :
    ‖T‖ ≤ columnNorm b T := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  calc
    ‖T x‖ = ‖∑ j, b.repr x j • T (b j)‖ := by
      conv_lhs => rw [← b.sum_repr x, map_sum]
      simp only [map_smul]
    _ ≤ ∑ j, ‖T (b j)‖ * ‖b.repr x j‖ := by
      simpa only [norm_smul, mul_comm] using
        norm_sum_le Finset.univ (fun j => b.repr x j • T (b j))
    _ ≤ _ := by
      simpa only [columnNorm, ← EuclideanSpace.norm_eq, b.repr.norm_map] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖T (b j)‖) (fun j => ‖b.repr x j‖)

/-- The unnormalized output reading, also for a single branch. -/
def output {R : Type} (T : Between F K) (ρ : Density (Idle F R))
    (D : Idle K R →L[ℂ] Idle K R) :=
  let W := amplify R T
  ρ.read (W.adjoint.comp (D.comp W))

theorem idleOutput {R : Type} {U V : Between F K} (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1)
    (ρ : Density (Idle F R)) {D : Idle K R →L[ℂ] Idle K R} (hD : ‖D‖ ≤ 1) :
    ‖output U ρ D - output V ρ D‖ ≤ 2 * ‖U - V‖ := by
  let X := amplify R U
  let Y := amplify R V
  have hx : ‖X‖ ≤ 1 := (amplifyBound R U).trans hu
  have hy : ‖Y‖ ≤ 1 := (amplifyBound R V).trans hv
  have hxy : ‖X - Y‖ ≤ ‖U - V‖ := by
    have he : X - Y = amplify R (U - V) :=
      ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => rfl)
    rw [he]
    exact amplifyBound _ _
  have sum := ρ.trace_one.mul_left (2 * ‖U - V‖)
  rw [mul_one] at sum
  refine ((readSum ρ (X.adjoint.comp (D.comp X))).sub
    (readSum ρ (Y.adjoint.comp (D.comp Y)))).norm_le_of_bounded sum fun n => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  set x := ρ.vec n
  refine (diagonalGap hD _ _).trans ?_
  have h1 : ‖X x‖ + ‖Y x‖ ≤ 2 * ‖x‖ := by
    rw [two_mul]
    exact add_le_add ((X.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hx))
      ((Y.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hy))
  have h2 : ‖X x - Y x‖ ≤ ‖U - V‖ * ‖x‖ :=
    ((X - Y).le_opNorm x).trans (mul_le_mul_of_nonneg_right hxy (norm_nonneg _))
  exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Spaces may change at every step. Only the first m maps enter a run. -/
abbrev Stages (H : ℕ → Hilbert) := ∀ i, Between (H i) (H (i+1))

variable {H : ℕ → Hilbert} (A B : Stages H)

def runTo : (m : ℕ) → Between (H 0) (H m)
  | 0 => ContinuousLinearMap.id ℂ _
  | m+1 => (A m).comp (runTo m)

def reachedError (i : ℕ) : Between (H 0) (H (i+1)) :=
  (A i - B i).comp (runTo B i)

/-- Send one reached difference through the actual remaining operations. -/
def transmitted (i : ℕ) : (m : ℕ) → Between (H 0) (H m)
  | 0 => 0
  | m+1 => if i = m then reachedError A B m else (A m).comp (transmitted i m)

theorem runDifference (m : ℕ) :
    runTo A (m+1) - runTo B (m+1) =
      (A m).comp (runTo A m - runTo B m) + reachedError A B m := by
  rw [runTo, runTo, reachedError, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    sub_add_sub_cancel]

theorem telescope (m : ℕ) :
    runTo A m - runTo B m = ∑ i ∈ Finset.range m, transmitted A B i m := by
  induction m with
  | zero => simp [runTo]
  | succ m ih =>
    rw [runDifference, ih, Finset.sum_range_succ, transmitted, ite_eq_left rfl]
    congr 1
    ext v
    simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [transmitted, ite_eq_right (Finset.mem_range.mp hi).ne, ContinuousLinearMap.comp_apply]

def ContractiveUntil (m : ℕ) := ∀ i < m, ‖A i‖ ≤ 1

theorem runBound {m : ℕ} (ha : ContractiveUntil A m) : ‖runTo A m‖ ≤ 1 := by
  induction m with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ m ih =>
    rw [runTo]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (ha m (Nat.lt_succ_self _))).trans
        (ih (fun i hi => ha i (Nat.lt_succ_of_lt hi))))

variable (b : OrthonormalBasis (Fin d) ℂ (H 0).E)

def reachedCost (m : ℕ) :=
  ∑ i ∈ Finset.range m, columnNorm b (reachedError A B i)

theorem runEstimate {m : ℕ} (ha : ContractiveUntil A m) :
    ‖runTo A m - runTo B m‖ ≤ reachedCost A B b m := by
  induction m with
  | zero => simp [reachedCost, runTo]
  | succ m ih =>
    rw [runDifference, reachedCost, Finset.sum_range_succ]
    apply norm_add_le_of_le _ (norm_le_columns b _)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (ha m (Nat.lt_succ_self _))).trans
        (ih (fun i hi => ha i (Nat.lt_succ_of_lt hi))))

theorem operated {m : ℕ} (ha : ContractiveUntil A m) (hb : ContractiveUntil B m)
    {R : Type} (ρ : Density (Idle (H 0) R))
    {T : Idle (H m) R →L[ℂ] Idle (H m) R} (ht : ‖T‖ ≤ 1) :
    ‖output (runTo A m) ρ T - output (runTo B m) ρ T‖ ≤ 2 * reachedCost A B b m :=
  (idleOutput (runBound A ha) (runBound B hb) ρ ht).trans
    (mul_le_mul_of_nonneg_left (runEstimate A B b ha) zero_le_two)

end QG.Witness
