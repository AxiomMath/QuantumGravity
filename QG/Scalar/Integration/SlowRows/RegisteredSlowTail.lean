import QG.Scalar.Integration.SlowRows.RegisteredSlowMask
import QG.Scalar.Integration.SlowRows.RegisteredSlowPrice
import QG.Scalar.Integration.SlowRows.RegisteredSlowSeriesMotion

/-! The slow generator on a fixed maximum block. The lower cutoff
uses the actual maximum parameter. Norm convergence is obtained
after the input projection, before either nearby test is inserted. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering RegisteredNearby
open Canonical.RadialDelay (Windows Bump)
open Scattering.RadialRegistration (base)
open private radialDyad_pos radialDyad_one_le from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- Single-shell inputs from `sp:I:qu:occupied`. The field test uses a finite incoming
count and permits a free output phase. -/
structure SlowKernel (c : Constants) (lo hi C : ℝ) (p k : ℕ) (K : Op completedHilbert) : Prop where
  bound : SlowPrice k (slowAnnularCount c lo hi k) K C p
  self : IsSelfAdjoint K
  motion : ∀ M : RadialMotion, Function.Commute (Complex.I • K : Op completedHilbert)
    (M.act (base c))
  split : ∀ n : ℕ, ∀ out,
    let P : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    FieldAction out (fieldFamilies (base c)) (groupFamilies (base c)) (K * P)

/-- Shell threshold above maximum R = 2ʲ. -/
def slowThreshold (j : ℕ) : ℝ := r j * Real.exp (Real.log (r j) ^ (3/4 : ℝ))

def slowShell (K : ℕ → Op completedHilbert) (j k : ℕ) : Op completedHilbert :=
  if slowThreshold j ≤ r k then K k else 0

variable {c : Constants} {lo hi C : ℝ} {p j : ℕ} {K : ℕ → Op completedHilbert}

private theorem slowThreshold_late {k : ℕ} (h : slowThreshold j ≤ r k) : j ≤ k := by
  have mono : StrictMono r := pow_right_strictMono₀ (by norm_num)
  have hlog := Real.log_nonneg (radialDyad_one_le j)
  exact mono.le_iff_le.mp ((le_mul_of_one_le_right (radialDyad_pos j).le
    (Real.one_le_exp (by positivity : 0 ≤ Real.log (r j) ^ (3/4 : ℝ)))).trans h)

theorem slowShell_self (hk : ∀ k ≥ j, SlowKernel c lo hi C p k (K k)) (k : ℕ) :
    IsSelfAdjoint (slowShell K j k) := by
  unfold slowShell
  split
  · next h => exact (hk k (slowThreshold_late h)).self
  · exact IsSelfAdjoint.zero _

theorem slowShell_motion (hk : ∀ k ≥ j, SlowKernel c lo hi C p k (K k)) (k : ℕ)
    (M : RadialMotion) :
    Function.Commute (Complex.I • slowShell K j k : Op completedHilbert) (M.act (base c)) := by
  unfold slowShell
  split
  · next h => exact (hk k (slowThreshold_late h)).motion M
  · intro v
    simp only [smul_zero, zero_apply]
    exact ((M.realAction_apply (base c) 0).symm.trans (map_zero _)).symm

theorem slowShell_summable (W : Windows) (Ec : ℝ) (hC : 0 ≤ C)
    (hk : ∀ k ≥ j, SlowKernel c lo hi C p k (K k)) :
    Summable (fun k => slowShell K j k * slowProjection c W Ec j) := by
  let P := slowProjection c W Ec j
  let n := ⌈r j ^ (2 + 1/32 : ℝ)⌉₊
  have hP : IsStarProjection P :=
    ⟨(slowProjection_project c W Ec j).2, (slowProjection_project c W Ec j).1⟩
  refine Summable.of_norm_bounded ((((slowWeight_summable p).mul_left C).mul_right
    (n : ℝ)).mul_left 7) fun k => ?_
  have hw := slowWeight_nonneg p k
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [mul_apply_eq_comp]
  by_cases h : slowThreshold j ≤ r k
  · rw [slowShell, ite_eq_left h]
    refine ((hk k (slowThreshold_late h)).bound.bound hC (slowProjection_count c W Ec j v)).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((P.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hP.norm_le)) (by positivity)
  · rw [slowShell, ite_eq_right h, zero_apply, norm_zero]
    positivity

/-- No summability or grouped action of the infinite generator is a premise. -/
theorem slowShell_split (W : Windows) (Ec : ℝ)
    (hk : ∀ k ≥ j, SlowKernel c lo hi C p k (K k)) (k : ℕ) (out : Bool) :
    FieldAction out (fieldFamilies (base c)) (groupFamilies (base c))
      (slowShell K j k * slowProjection c W Ec j) := by
  by_cases h : slowThreshold j ≤ r k
  · rw [slowShell, ite_eq_left h]
    let n := ⌈r j ^ (2 + 1/32 : ℝ)⌉₊
    let P : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    have he : P * slowProjection c W Ec j = slowProjection c W Ec j :=
      ContinuousLinearMap.ext (slowProjection_count c W Ec j)
    rw [← he, ← mul_assoc]
    exact ((hk k (slowThreshold_late h)).split n out).comp (slowProjection_field c W Ec j out)
  · rw [slowShell, ite_eq_right h, zero_mul]
    change FieldAction out (fieldFamilies (base c)) (groupFamilies (base c)) (0 : Op (base c).H)
    intro u _
    simp only [zero_apply]
    exact (fieldClose out (groupFamilies (base c))).zero_mem

end QG.Scalar.Integration.RegisteredSplitting
