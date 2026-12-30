import QG.Scalar.Integration.LocalTests.RegisteredMiddleRows
import QG.Scalar.Integration.LocalTests.RegisteredVisibleCuts

/-! A single bounded middle difference for all finite input counts. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_count middle_energy middle_project)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

/-- Agreement of the late shell predicates and of the late visible diagonal
leaves a finite middle difference independent of the input count. -/
theorem newton_colour_middle_sum (c : Constants) (visible : ℕ) (stage : ℕ → ℕ) (j : ℕ)
    (S : ℕ → Op completedHilbert) (K A : ℕ → ℕ → Op completedHilbert)
    (common : ℕ → ℕ → Prop) (localKeep : ℕ → Prop)
    [∀ i, DecidablePred (common i)] [DecidablePred localKeep] :
    let M := middle c visible stage j
    let I := Finset.Icc (j - 7) (j + 4)
    let P (i : ℕ) := outerVisibleCarrierProjection completedSectors c visible i stage
    let Q : Op completedHilbert := (base c).F.energy.P (Iic (c.mass * (16 * r j)))
    let N (m : ℕ) : Op completedHilbert := (base c).F.number.P (Iic (m : ℝ))
    (∀ m, HasSum (fun n => if localKeep n then S n * N m else 0) (Q * A m j * Q)) →
    (∀ i ∈ I, ∀ m, HasSum (fun n => if common i n then S n * N m else 0) (Q * K m i * Q)) →
    (∀ᶠ n : ℕ in atTop, (∀ i ∈ I, common i n ↔ localKeep n) ∧
      M * S n * M = M * (∑ i ∈ I, P i * S n * P i) * M) →
    ∃ X : Op completedHilbert, ∀ m (v : completedHilbert.E), finiteCount (base c) m v →
      middleRow c visible stage K A j m v = X v := by
  intro M I P Q N hRaw hCommon hLate
  let a (n : ℕ) := if localKeep n then S n else 0
  let b (i n : ℕ) := if common i n then S n else 0
  let F (n : ℕ) := M * (a n - ∑ i ∈ I, P i * b i n * P i) * M
  obtain ⟨k, hk⟩ := eventually_atTop.mp hLate
  have hZero (n : ℕ) (hn : k ≤ n) : F n = 0 := by
    obtain ⟨hKeep, hDiagonal⟩ := hk n hn
    have hSame (i : ℕ) (hi : i ∈ I) : b i n = a n := by
      dsimp only [a, b]
      by_cases hn' : localKeep n
      · simp only [ite_eq_left hn', ite_eq_left ((hKeep i hi).mpr hn')]
      · simp only [ite_eq_right hn', ite_eq_right (fun h => hn' ((hKeep i hi).mp h))]
    have hSum : (∑ i ∈ I, P i * b i n * P i) = ∑ i ∈ I, P i * a n * P i :=
      Finset.sum_congr rfl fun i hi => by rw [hSame i hi]
    dsimp only [F]
    rw [hSum]
    by_cases h : localKeep n
    · simp only [a, ite_eq_left h, mul_sub, sub_mul, hDiagonal, sub_self]
    · simp only [a, ite_eq_right h, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero]
  have hQOn (v : completedHilbert.E) : Q (M v) = M v :=
    middle_energy c visible stage j v
  have hMOn (v : completedHilbert.E) : M (Q v) = M v := by
    have hRight : Q * M = M := ContinuousLinearMap.ext hQOn
    have hMSelf : IsSelfAdjoint M := (middle_project c visible stage j).1
    have hQSelf : IsSelfAdjoint Q := (base c).F.energy.symm _ measurableSet_Iic
    have hLeft : M * Q = M := by
      simpa only [star_mul, hMSelf.star_eq, hQSelf.star_eq] using congrArg star hRight
    exact congrArg (fun L : Op completedHilbert => L v) hLeft
  have hPQ (i : ℕ) (v : completedHilbert.E) : P i (Q v) = Q (P i v) := by
    have h : Commute (P i) Q := visible_energy_cut c visible i stage measurableSet_Iic
    exact congrArg (fun L : Op completedHilbert => L v) h.eq
  have hNP (m i : ℕ) (v : completedHilbert.E) : N m (P i v) = P i (N m v) := by
    have h : Commute (P i) (N m) := visible_number_cut c visible i stage m
    exact congrArg (fun L : Op completedHilbert => L v) h.eq.symm
  have hApply (m : ℕ) (p : ℕ → Prop) [DecidablePred p] (B : Op completedHilbert)
      (u : completedHilbert.E) (huN : N m u = u) (huQ : Q u = u)
      (hB : HasSum (fun n => if p n then S n * N m else 0) (Q * B * Q)) :
      HasSum (fun n => (if p n then S n else 0) u) (Q (B u)) := by
    have h := (ContinuousLinearMap.apply ℂ completedHilbert.E u).hasSum hB
    have hRead : (Q * B * Q) u = Q (B u) := by
      simp only [mul_apply_eq_comp, huQ]
    change HasSum (fun n => (if p n then S n * N m else 0) u) ((Q * B * Q) u) at h
    rw [hRead] at h
    refine h.congr_fun fun n => ?_
    by_cases hn : p n
    · simp only [ite_eq_left hn, mul_apply_eq_comp, huN]
    · simp only [ite_eq_right hn]
  refine ⟨∑ n ∈ Finset.range k, F n, ?_⟩
  intro m v hv
  let w := M v
  have hwN : N m w = w := middle_count c visible stage j hv
  have hwQ : Q w = w := hQOn v
  have hRA : HasSum (fun n => M (a n w)) (M (A m j w)) := by
    have h := M.hasSum (hApply m localKeep (A m j) w hwN hwQ (hRaw m))
    change HasSum (fun n => M (a n w)) (M (Q (A m j w))) at h
    rwa [hMOn] at h
  have hCA (i : ℕ) (hi : i ∈ I) :
      HasSum (fun n => M (P i (b i n (P i w)))) (M (P i (K m i (P i w)))) := by
    have hN : N m (P i w) = P i w := by rw [hNP, hwN]
    have hQ : Q (P i w) = P i w := by rw [← hPQ, hwQ]
    have h := M.hasSum ((P i).hasSum (hApply m (common i) (K m i) (P i w) hN hQ (hCommon i hi m)))
    change HasSum (fun n => M (P i (b i n (P i w)))) (M (P i (Q (K m i (P i w))))) at h
    rwa [hPQ, hMOn] at h
  have hCS : HasSum (fun n => ∑ i ∈ I, M (P i (b i n (P i w))))
      (∑ i ∈ I, M (P i (K m i (P i w)))) :=
    hasSum_sum (s := I) hCA
  have hRead : middleRow c visible stage K A j m v =
      M (A m j w) - ∑ i ∈ I, M (P i (K m i (P i w))) := by
    simp only [middleRow, visibleSum, mul_apply_eq_comp, sub_apply, sum_apply, map_sub, map_sum,
      M, P, I, w]
  rw [hRead, sum_apply]
  have hAll : HasSum (fun n => F n v) (M (A m j w) - ∑ i ∈ I, M (P i (K m i (P i w)))) := by
    refine (hRA.sub hCS).congr_fun fun n => ?_
    simp only [F, mul_apply_eq_comp, sub_apply, sum_apply, map_sub, map_sum, w]
  exact hAll.unique (hasSum_sum_of_ne_finset_zero fun n hn => by
    rw [hZero n (Nat.le_of_not_gt fun h => hn (Finset.mem_range.mpr h)), zero_apply])

end QG.Scalar.Fields
