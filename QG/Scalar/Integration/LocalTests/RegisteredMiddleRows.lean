import QG.Scalar.Integration.Splitting.RegisteredColourCore
import QG.Scalar.Integration.LocalTests.RegisteredColourInterior
import QG.Scalar.Integration.LocalTests.RegisteredColourVisible
import QG.Scalar.Integration.LocalTests.RegisteredMiddleCut

/-! Count-local symmetry, bounds and signed motion of the middle difference. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Scattering.RadialRegistration (base)
open RegisteredSubtraction (middle middle_project middle_count)
open private signed_sandwich_motion from QG.Scalar.Integration.Splitting.RegisteredColourCore
open private signed_sum_motion from QG.Scalar.Integration.Splitting.RegisteredRowMotion

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The raw row minus the visible sum, between the original middle guards. -/
def middleRow (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (K raw : ℕ → ℕ → Op completedHilbert) (j n : ℕ) : Op completedHilbert :=
  let M := middle c visible stage j
  M * (raw n j - visibleSum c visible stage K (Finset.Icc (j - 7) (j + 4)) n) * M

private theorem visible_le_of_mem_middle {visible i j : ℕ} (hj : visible + 7 ≤ j)
    (hi : i ∈ Finset.Icc (j - 7) (j + 4)) : visible ≤ i := by
  have hLo := (Finset.mem_Icc.mp hi).1
  omega

/-- Cross-count symmetry of the raw row and hidden actions passes to the
middle difference. -/
theorem middleRow_symmetric (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (K raw : ℕ → ℕ → Op completedHilbert) (j n m : ℕ) {C : ℝ}
    (hHidden : Hidden c visible K C) (hj : visible + 7 ≤ j)
    (hRaw : ∀ u v : completedHilbert.E, finiteCount (base c) n u → finiteCount (base c) m v →
      ⟪raw n j u, v⟫_ℂ = ⟪u, raw m j v⟫_ℂ)
    {u v : completedHilbert.E} (hu : finiteCount (base c) n u) (hv : finiteCount (base c) m v) :
    ⟪middleRow c visible stage K raw j n u, v⟫_ℂ =
      ⟪u, middleRow c visible stage K raw j m v⟫_ℂ := by
  let M := middle c visible stage j
  let I := Finset.Icc (j - 7) (j + 4)
  let R (l : ℕ) := raw l j - visibleSum c visible stage K I l
  have hM : M.adjoint = M := (middle_project c visible stage j).1.adjoint_eq
  have huM := middle_count c visible stage j hu
  have hvM := middle_count c visible stage j hv
  have hSum := visibleSum_symmetric c visible stage K I n m
    (fun i hi => hHidden.symmetric i (visible_le_of_mem_middle hj hi) n m) huM hvM
  change ⟪M (R n (M u)), v⟫_ℂ = ⟪u, M (R m (M v))⟫_ℂ
  calc
    _ = ⟪R n (M u), M v⟫_ℂ := by
      simpa only [hM] using (M.adjoint_inner_right (R n (M u)) v).symm
    _ = ⟪M u, R m (M v)⟫_ℂ := by
      simp only [R, sub_apply, inner_sub_left, inner_sub_right]
      rw [hRaw (M u) (M v) huM hvM, hSum]
    _ = _ := by
      simpa only [hM] using M.adjoint_inner_left (R m (M v)) u

/-- The middle difference raises the cutoff by at most one, and its
norm price is the sum of the raw and hidden prices. -/
theorem middleRow_step (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (K raw : ℕ → ℕ → Op completedHilbert) (j n : ℕ) {C : ℝ}
    (hC : 0 ≤ C) (hHidden : Hidden c visible K C) (hj : visible + 7 ≤ j)
    (hRaw : ∀ v : completedHilbert.E, finiteCount (base c) n v →
      finiteCount (base c) (n + 1) (raw n j v) ∧ ‖raw n j v‖ ≤ C * ((n : ℝ) + 1) * ‖v‖)
    {v : completedHilbert.E} (hv : finiteCount (base c) n v) :
    finiteCount (base c) (n + 1) (middleRow c visible stage K raw j n v) ∧
      ‖middleRow c visible stage K raw j n v‖ ≤ 2 * C * ((n : ℝ) + 1) * ‖v‖ := by
  let M := middle c visible stage j
  let I := Finset.Icc (j - 7) (j + 4)
  let w := M v
  let S := visibleSum c visible stage K I n
  have hProject := middle_project c visible stage j
  have hM : IsStarProjection M := ⟨hProject.2, hProject.1⟩
  have hContract (z : completedHilbert.E) : ‖M z‖ ≤ ‖z‖ :=
    (M.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) (hM.norm_le _))
  have hw := middle_count c visible stage j hv
  have hR := hRaw w hw
  have hS := visibleSum_count_bound c visible stage K I n
    (C := C * ((n : ℝ) + 1)) (by positivity)
    (fun i hi => hHidden.step i (visible_le_of_mem_middle hj hi) n) hw
  change finiteCount (base c) (n + 1) (M (raw n j w - S w)) ∧
    ‖M (raw n j w - S w)‖ ≤ _
  refine ⟨middle_count c visible stage j ?_, ?_⟩
  · let N : Op completedHilbert := (base c).F.number.P (Set.Iic ((n + 1 : ℕ) : ℝ))
    change N (raw n j w - S w) = _
    rw [map_sub N, show N (raw n j w) = raw n j w from hR.1, show N (S w) = S w from hS.1]
  · calc
      _ ≤ ‖raw n j w - S w‖ := hContract _
      _ ≤ ‖raw n j w‖ + ‖S w‖ := norm_sub_le _ _
      _ ≤ C * ((n : ℝ) + 1) * ‖w‖ + C * ((n : ℝ) + 1) * ‖w‖ := add_le_add hR.2 hS.2
      _ = 2 * C * ((n : ℝ) + 1) * ‖w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hContract v) (by positivity)

/-- Signed radial motion commutes with the middle difference at each count. -/
theorem middleRow_motion (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (K raw : ℕ → ℕ → Op completedHilbert) (j n : ℕ) {C : ℝ}
    (hHidden : Hidden c visible K C) (hj : visible + 7 ≤ j) (M : RadialMotion)
    (hRaw : Function.Commute (Complex.I • raw n j : Op completedHilbert) (M.act (base c))) :
    Function.Commute (Complex.I • middleRow c visible stage K raw j n : Op completedHilbert)
      (M.act (base c)) := by
  let I := Finset.Icc (j - 7) (j + 4)
  let D (i : ℕ) := outerVisibleCarrierProjection completedSectors c visible i stage
  let S : Op (base c).H := visibleSum c visible stage K I n
  let T : Op (base c).H := raw n j
  have hSum : Function.Commute (Complex.I • S : Op (base c).H) (M.act (base c)) :=
    signed_sum_motion M I (fun i => D i * K n i * D i) fun i hi =>
      signed_sandwich_motion (visible_motion c visible i stage M)
        (hHidden.motion i (visible_le_of_mem_middle hj hi) n M) (visible_motion c visible i stage M)
  have hDiff : Function.Commute (Complex.I • (T - S) : Op (base c).H) (M.act (base c)) := by
    intro v
    simp only [smul_sub, sub_apply, M.act_sub]
    exact congrArg₂ (· - ·) (hRaw v) (hSum v)
  have hMiddle := middle_motion c visible stage j M
  exact signed_sandwich_motion hMiddle hDiff hMiddle


end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
