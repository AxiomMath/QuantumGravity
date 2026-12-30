import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowProjections
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedTableSpectrum

/-! Fixed rows after subtracting the reserved moving projection from the
true copy, with their ambient and compressed spectral cut laws. -/

noncomputable section
open MeasureTheory
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH
open QG.Scalar.Binding.RowProjections (row aggregate PairwiseRows rowProjection aggregateProjection
  rowApart aggregateApart rowSum rowBeforeStart)

namespace QG.Scalar.Binding.FixedRowProjections

private theorem project_complement {H : Hilbert} {M : Op H} (hM : Body.project M) :
    Body.project (1 - M) := by
  refine ⟨?_, (show IsIdempotentElem M from hM.2).one_sub⟩
  rw [isSelfAdjoint_iff]
  simp only [star_sub, star_one, hM.1.star_eq]

private theorem project_mul {H : Hilbert} {P Q : Op H} (hP : Body.project P) (hQ : Body.project Q)
    (h : Commute P Q) : Body.project (P * Q) := by
  refine ⟨?_, IsIdempotentElem.mul_of_commute h hP.2 hQ.2⟩
  rw [isSelfAdjoint_iff, star_mul, hP.1.star_eq, hQ.1.star_eq, h.eq]

private theorem reverse_zero {H : Hilbert} {P Q : Op H} (hP : IsSelfAdjoint P)
    (hQ : IsSelfAdjoint Q) (h : P * Q = 0) : Q * P = 0 := by
  simpa only [star_mul, star_zero, hP.star_eq, hQ.star_eq] using congrArg star h

private theorem project_add {H : Hilbert} {P Q : Op H} (hP : Body.project P) (hQ : Body.project Q)
    (h : P * Q = 0) : Body.project (P + Q) :=
  ⟨hP.1.add hQ.1, IsIdempotentElem.add hP.2 hQ.2 (by rw [h, reverse_zero hP.1 hQ.1 h, add_zero])⟩

variable {c : Constants} {radius : Radius} (p : Body.Calibration radius) (x : Realized c)
  (first : ℕ) (moving : Op x.H)

/-- The fixed row is the full false row plus the true row with its moving
part removed. -/
def fixed (m : ℕ) : Op x.H :=
  row x p first m false + (row x p first m true - row x p first m true * moving)

/-- The aggregate fixed projection uses the exact assignment formula. -/
def aggregateFixed : Op x.H := aggregate x p first false + (aggregate x p first true - moving)

private theorem fixed_eq_complement (m : ℕ) :
    fixed p x first moving m = row x p first m false + row x p first m true * (1 - moving) := by
  rw [fixed, mul_sub, mul_one]

theorem fixedBeforeStart (m : ℕ) (hm : m < first) : fixed p x first moving m = 0 := by
  simp only [fixed, rowBeforeStart x p first m hm, zero_mul, sub_zero, add_zero]

variable (hM : Body.project moving) (apart : PairwiseRows x p first)
  (movingScale : ∀ m, Commute (row x p first m true) moving)

include hM movingScale in
private theorem true_fixedProjection (m : ℕ) :
    Body.project (row x p first m true * (1 - moving)) :=
  project_mul (rowProjection x p first m true) (project_complement hM)
    ((Commute.one_right _).sub_right (movingScale m))

include hM apart movingScale in
/-- Each scale carries the orthogonal projection onto its fixed row. -/
theorem fixedProjection (m : ℕ) : Body.project (fixed p x first moving m) := by
  rw [fixed_eq_complement]
  apply project_add (rowProjection x p first m false) (true_fixedProjection p x first moving hM movingScale m)
  have hft := rowApart x p first apart (i := (m, false)) (j := (m, true)) (by simp)
  simp only [← mul_assoc, hft, zero_mul]

include hM apart movingScale in
/-- Different fixed scales are orthogonal in both ordered products. -/
theorem fixedApart : Pairwise (fun m n => fixed p x first moving m * fixed p x first moving n = 0) := by
  intro m n hmn
  let L (k : ℕ) := row x p first k false
  let R (k : ℕ) := row x p first k true
  let Q : Op x.H := 1 - moving
  have hoff (i j : Bool) : row x p first m i * row x p first n j = 0 :=
    rowApart x p first apart (i := (m, i)) (j := (n, j)) (fun h => hmn (congrArg Prod.fst h))
  have hff : L m * L n = 0 := hoff false false
  have hft : L m * (R n * Q) = 0 := by rw [← mul_assoc, show L m * R n = 0 from hoff false true, zero_mul]
  have htf : R m * Q * L n = 0 := by
    apply reverse_zero (rowProjection x p first n false).1
      (true_fixedProjection p x first moving hM movingScale m).1
    rw [← mul_assoc]
    have hnf := rowApart x p first apart (i := (n, false)) (j := (m, true)) (by simp)
    exact (show L n * R m = 0 from hnf) ▸ zero_mul Q
  have htt : (R m * Q) * (R n * Q) = 0 := by
    have hc : Commute (R n) Q := (Commute.one_right _).sub_right (movingScale n)
    rw [mul_assoc, ← mul_assoc Q, hc.symm.eq, mul_assoc (R n), ← mul_assoc (R m),
      show R m * R n = 0 from hoff true true, zero_mul]
  rw [fixed_eq_complement, fixed_eq_complement]
  change (L m + R m * Q) * (L n + R n * Q) = 0
  simp only [add_mul, mul_add, hff, hft, htf, htt, add_zero]

variable (movingBelow : aggregate x p first true * moving = moving)

include hM apart movingBelow in
/-- The aggregate fixed operator is an orthogonal projection. -/
theorem aggregateFixedProjection : Body.project (aggregateFixed p x first moving) := by
  let L := aggregate x p first false
  let R := aggregate x p first true
  have hR : Body.project R := aggregateProjection x p first true
  have hbelow : R * moving = moving := movingBelow
  have hbelow' : moving * R = moving := by
    simpa only [star_mul, hR.1.star_eq, hM.1.star_eq] using congrArg star hbelow
  have hc : Commute R moving := hbelow.trans hbelow'.symm
  have he : R - moving = R * (1 - moving) := by rw [mul_sub, mul_one, hbelow]
  change Body.project (L + (R - moving))
  rw [he]
  apply project_add (aggregateProjection x p first false)
    (project_mul hR (project_complement hM) ((Commute.one_right _).sub_right hc))
  rw [← mul_assoc, show L * R = 0 from aggregateApart x p first apart (by decide), zero_mul]

include apart movingBelow in
/-- The fixed scale projections sum in Hilbert norm on every field vector. -/
theorem fixedSum (v : x.H.E) :
    HasSum (fun m => fixed p x first moving m v) (aggregateFixed p x first moving v) := by
  have h := (rowSum x p first apart false v).add
    ((rowSum x p first apart true v).sub (rowSum x p first apart true (moving v)))
  have he : aggregate x p first true (moving v) = moving v :=
    congrArg (fun T : Op x.H => T v) movingBelow
  simpa only [fixed, aggregateFixed, add_apply, sub_apply, mul_apply_eq_comp, Function.comp_apply, he] using h

include hM apart movingScale movingBelow in
/-- Multiplying the fixed aggregate by any fixed row leaves that row. -/
theorem fixedBelow (m : ℕ) : fixed p x first moving m * aggregateFixed p x first moving = fixed p x first moving m := by
  let F := fixed p x first moving
  apply ContinuousLinearMap.ext
  intro v
  have hs := (fixedSum p x first moving apart movingBelow v).mapL (F m)
  have hsingle : HasSum (fun n => F m (F n v)) (F m (F m v)) := by
    apply hasSum_single m
    intro n hnm
    exact congrArg (fun T : Op x.H => T v) (fixedApart p x first moving hM apart movingScale hnm.symm)
  exact (hs.unique hsingle).trans (congrArg (fun T : Op x.H => T v)
    (fixedProjection p x first moving hM apart movingScale m).2)

include hM apart movingScale movingBelow in
/-- The reverse product satisfies the same row identity. -/
theorem aggregateFixed_mul_fixed (m : ℕ) : aggregateFixed p x first moving * fixed p x first moving m = fixed p x first moving m := by
  have hF := (fixedProjection p x first moving hM apart movingScale m).1.star_eq
  have hR := (aggregateFixedProjection p x first moving hM apart movingBelow).1.star_eq
  simpa only [star_mul, hF, hR] using congrArg star (fixedBelow p x first moving hM apart movingScale movingBelow m)

/-- Any operator commuting with both scale rows and the moving projection
commutes with the resulting fixed row. -/
theorem fixed_commutes (m : ℕ) (T : Op x.H) (hrow : ∀ copy, Commute (row x p first m copy) T)
    (hmoving : Commute moving T) : Commute (fixed p x first moving m) T :=
  (hrow false).add_left ((hrow true).sub_left ((hrow true).mul_left hmoving))

/-- An operator commuting with both copy aggregates and the moving
projection also commutes with the fixed aggregate. -/
theorem aggregateFixed_commutes (T : Op x.H) (haggregate : ∀ copy, Commute (aggregate x p first copy) T)
    (hmoving : Commute moving T) : Commute (aggregateFixed p x first moving) T :=
  (haggregate false).add_left ((haggregate true).sub_left hmoving)

section Compressed

variable (A : Spectrum x.H)
  (haggregate : ∀ U : Set ℝ, MeasurableSet U → ∀ copy, Commute (aggregate x p first copy) (A.P U))
  (hmoving : ∀ U : Set ℝ, MeasurableSet U → Commute moving (A.P U))

/-- The table on the fixed aggregate, extended by zero on the orthogonal complement. -/
def compressed : Spectrum x.H :=
  FixedTableSpectrum.spectrum A (aggregateFixed p x first moving)
    (aggregateFixedProjection p x first moving hM apart movingBelow).1
    (aggregateFixedProjection p x first moving hM apart movingBelow).2
    (fun U hU => aggregateFixed_commutes p x first moving (A.P U) (haggregate U hU) (hmoving U hU))

include movingScale in
/-- On a fixed row the compressed cut acts exactly as the ambient cut. -/
theorem compressed_cut_fixed (m : ℕ) (U : Set ℝ) :
    (compressed p x first moving hM apart movingBelow A haggregate hmoving).P U * fixed p x first moving m =
      A.P U * fixed p x first moving m := by
  let R := aggregateFixed p x first moving
  let F := fixed p x first moving m
  have hRF : R * F = F := aggregateFixed_mul_fixed p x first moving hM apart movingScale movingBelow m
  have hzero : (1 - R : Op x.H) * F = 0 := by rw [sub_mul, one_mul, hRF, sub_self]
  unfold compressed
  rw [FixedTableSpectrum.spectrum_cut]
  change (A.P U * R + if 0 ∈ U then 1 - R else 0) * F = A.P U * F
  by_cases h : 0 ∈ U
  · rw [ite_eq_left h, add_mul, mul_assoc, hRF, hzero, add_zero]
  · rw [ite_eq_right h, add_zero, mul_assoc, hRF]

include movingScale in
/-- An ambient cut fixing both copy rows fixes the corresponding fixed row
in the compressed spectrum. -/
theorem compressed_cut_fixes_of_rows (m : ℕ) (U : Set ℝ)
    (hrow : ∀ copy, A.P U * row x p first m copy = row x p first m copy) :
    (compressed p x first moving hM apart movingBelow A haggregate hmoving).P U * fixed p x first moving m =
      fixed p x first moving m := by
  rw [compressed_cut_fixed p x first moving hM apart movingScale movingBelow A haggregate hmoving,
    fixed, mul_add, mul_sub, hrow false, hrow true, ← mul_assoc, hrow true]

include movingScale in
/-- Fixed rows reduce each measurable compressed cut when their ambient
rows and the moving projection reduce the corresponding ambient cut. -/
theorem fixed_commutes_compressed (m : ℕ) {U : Set ℝ} (hU : MeasurableSet U)
    (hrow : ∀ copy, Commute (row x p first m copy) (A.P U)) :
    Commute (fixed p x first moving m) ((compressed p x first moving hM apart movingBelow A haggregate hmoving).P U) := by
  let B := compressed p x first moving hM apart movingBelow A haggregate hmoving
  let F := fixed p x first moving m
  have h₁ : B.P U * F = A.P U * F :=
    compressed_cut_fixed p x first moving hM apart movingScale movingBelow A haggregate hmoving m U
  have hF : star F = F := (fixedProjection p x first moving hM apart movingScale m).1.star_eq
  have h₂ : F * B.P U = F * A.P U := by
    simpa only [star_mul, hF, (A.symm U hU).star_eq, (B.symm U hU).star_eq] using congrArg star h₁
  exact h₂.trans ((fixed_commutes p x first moving m (A.P U) hrow (hmoving U hU)).eq.trans h₁.symm)

end Compressed

end QG.Scalar.Binding.FixedRowProjections
