import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningMultipliers

/-! Transfer the opening controls to the already installed physical
actions on the same signed release and store. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open scoped Classical ComplexConjugate

namespace QG.Scalar.Microscopic.OpeningInactiveStore

open ClockAnalysisDilation (ClockLabel)
open ReleasedClockResolution
open PhysicalClockResolution (AngularActions)
open QG.Scalar.Binding.RowMate (mateOp)
open private positiveReleasedProject_supported negativeReleasedProject_supported
  negativeReleasedProject mateConjugate_apply signed_apart signed_apart'
  from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningProjector
open private bounded_real_commutes_mate from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockResolution

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ} {hj : B.clock.s.floor ≤ j}
  (R : ReleasedRead a hj)

local notation "Qrel" => signedReleasedProject a hj
local notation "P" => lateProjection B.clock j
private abbrev M := mateOp x.θ.boundary.symmetry

private theorem orthogonalSum_bounded {H : Hilbert} {X : Type} [MeasurableSpace X]
    [MeasurableSingletonClass X] (A : Spectral H X) (Q : Op H) (d : X)
    (hQ : IsStarProjection Q) (hComm : ∀ E, MeasurableSet E → Commute Q (A.P E))
    {k : X → ℂ} (hk : IsBoundedBorel k) :
    (InactiveOpeningSpectrum.resolution A Q d hQ hComm).bounded k =
      A.bounded k * Q + k d • (1 - Q) := by
  apply ContinuousLinearMap.ext
  intro v
  let B := (InactiveOpeningSpectrum.resolution A Q d hQ hComm).bounded k
  let u := Q v
  let s := v - u
  have hu : Q u = u := DFunLike.congr_fun hQ.isIdempotentElem.eq v
  have hs : Q s = 0 := by
    change Q (v - u) = 0
    rw [map_sub, hu, sub_self]
  have hv : u + s = v := by dsimp [s]; abel
  change B v = A.bounded k u + k d • s
  calc
    B v = B (u + s) := congrArg B hv.symm
    _ = B u + B s := map_add B u s
    _ = A.bounded k u + k d • s := congrArg₂ (· + ·)
      (InactiveOpeningSpectrum.bounded_released A Q d hQ hComm hk hu)
      (InactiveOpeningSpectrum.bounded_dormant A Q d hQ hComm hk hs)

/-- The functional calculus preserves the multiplier on both signed released summands and
evaluates at the inactive atom elsewhere. -/
theorem openingSpectrum_bounded_split {k : ClockLabel → ℂ} (hk : IsBoundedBorel k) :
    (openingSpectrum R).bounded k =
      R.spectral.bounded k * Qrel + k (inactiveLabel j) • (1 - Qrel) :=
  orthogonalSum_bounded R.spectral Qrel (inactiveLabel j) signedReleasedProject_star
    (signedReleasedProject_commutes R.spectral R.masks R.mate) hk

/-- The repaired opening spectrum reduces the original full late
projection by its positive and reflected negative restrictions. -/
theorem openingSpectrum_late {E : Set ClockLabel} (hE : MeasurableSet E) :
    Commute P ((openingSpectrum R).P E) := by
  let A := (openingSpectrum R).P E
  let S := signedLateProjection B true j
  let N := signedLateProjection B false j
  have hPos (v : x.H.E) : S (A v) = A (S v) :=
    DFunLike.congr_fun (openingSpectrum_positive R hE).eq v
  have hMate (v : x.H.E) : A (M v) = M (A v) := openingSpectrum_mate R hE v
  have hNeg (v : x.H.E) : N (A v) = A (N v) := by
    change signedLateProjection B false j (A v) = A (signedLateProjection B false j v)
    rw [PhysicalClockResolution.negative_eq_mate B j (A v),
      PhysicalClockResolution.negative_eq_mate B j v]
    change M (S (M (A v))) = A (M (S (M v)))
    rw [← hMate v, hPos, hMate]
  change P * A = A * P
  rw [lateProjection_halfSum]
  exact (show Commute S A from ContinuousLinearMap.ext hPos).add_left
    (show Commute N A from ContinuousLinearMap.ext hNeg)

private theorem late_released_absorbs : P * Qrel = Qrel := by
  rw [lateProjection_halfSum, signedReleasedProject, add_mul, mul_add, mul_add,
    positiveReleasedProject_supported, negativeReleasedProject_supported]
  have h₁ : signedLateProjection B true j * negativeReleasedProject a hj = 0 := by
    rw [← negativeReleasedProject_supported, ← mul_assoc, signed_apart', zero_mul]
  have h₂ : signedLateProjection B false j * positiveReleasedProject a hj = 0 := by
    rw [← positiveReleasedProject_supported, ← mul_assoc, signed_apart, zero_mul]
  rw [h₁, h₂, zero_add, add_zero]

private theorem released_late_commute : Commute Qrel P := by
  have hp := late_released_absorbs (a := a) (hj := hj)
  have ho := congrArg star hp
  rw [star_mul, (lateProjection_project B.clock j).1.star_eq,
    signedReleasedProject_star.isSelfAdjoint.star_eq] at ho
  exact ho.trans hp.symm

private theorem signedReleased_fixed_under (D : Op x.H)
    (hpos : ∀ g : LateRange a hj, ∃ u : LateRange a hj,
      D (physicalReleased g) = physicalReleased u)
    (hneg : ∀ g : LateRange a hj, ∃ u : LateRange a hj,
      D (M (physicalReleased g)) = M (physicalReleased u))
    (v : x.H.E) (hv : Qrel v = v) : Qrel (D v) = D v := by
  let g := ambientNativeLateRead a hj v
  let k := ambientNativeLateRead a hj (M v)
  have he : physicalReleased g + M (physicalReleased k) = v := by
    rw [← hv]
    change physicalReleased g + M (physicalReleased k) =
      positiveReleasedProject a hj v + negativeReleasedProject a hj v
    rw [negativeReleasedProject, mateConjugate_apply, positiveReleasedProject_apply,
      positiveReleasedProject_apply]
  obtain ⟨u, hu⟩ := hpos g
  obtain ⟨z, hz⟩ := hneg k
  have hD : D v = physicalReleased u + M (physicalReleased z) := by
    rw [← he, map_add, hu, hz]
  rw [hD, map_add, signedReleasedProject_onReleased, signedReleasedProject_mate,
    signedReleasedProject_onReleased]

/-- It suffices to check invariance of both original signed release
ranges under the physical action and its adjoint. -/
theorem signedReleasedProject_commutes_of_actions (D : Op x.H)
    (hpos : ∀ g : LateRange a hj, ∃ u : LateRange a hj,
      D (physicalReleased g) = physicalReleased u)
    (hneg : ∀ g : LateRange a hj, ∃ u : LateRange a hj,
      D (M (physicalReleased g)) = M (physicalReleased u))
    (hposAdj : ∀ g : LateRange a hj, ∃ u : LateRange a hj,
      D.adjoint (physicalReleased g) = physicalReleased u)
    (hnegAdj : ∀ g : LateRange a hj, ∃ u : LateRange a hj,
      D.adjoint (M (physicalReleased g)) = M (physicalReleased u)) :
    Commute D Qrel := by
  have hQ : IsStarProjection Qrel := signedReleasedProject_star
  have left : Qrel * (D * Qrel) = D * Qrel := by
    ext v
    exact signedReleased_fixed_under D hpos hneg (Qrel v)
      (DFunLike.congr_fun hQ.isIdempotentElem.eq v)
  have right : Qrel * (D.adjoint * Qrel) = D.adjoint * Qrel := by
    ext v
    exact signedReleased_fixed_under D.adjoint hposAdj hnegAdj (Qrel v)
      (DFunLike.congr_fun hQ.isIdempotentElem.eq v)
  have hr := congrArg star right
  have hd : star D.adjoint = D := adjoint_adjoint D
  simp only [star_mul, hQ.isSelfAdjoint.star_eq, hd, mul_assoc] at hr
  exact left.symm.trans hr

/-- Transfer a commuting action through the change in the opening spectrum. The released
projector, original supported multiplier and full late projector are tested on the same
physical carrier. -/
theorem openingSpectrum_supported_commutes (D : Op x.H) {k : ClockLabel → ℂ}
    (hk : IsBoundedBorel k) (hQ : Commute D Qrel) (hP : Commute D P)
    (hOld : Commute D (R.spectral.bounded k * P)) :
    Commute D ((openingSpectrum R).bounded k * P) := by
  rw [openingSpectrum_bounded_split R hk, add_mul, smul_mul_assoc,
    mul_assoc, released_late_commute.eq, ← mul_assoc]
  exact (hOld.mul_right hQ).add_right
    (((Commute.one_right D).sub_right hQ).mul_right hP |>.smul_right _)

/-- In particular, the original momentum cuts, scalar sign and rest
rotations pass to the repaired opening if they reduce the signed
released projector and the full late projector. -/
theorem openingSpectrum_angularActions {k : ClockLabel → ℂ} (hk : IsBoundedBorel k)
    (hQ : AngularActions Qrel) (hP : AngularActions P)
    (hOld : AngularActions (R.spectral.bounded k * P)) :
    AngularActions ((openingSpectrum R).bounded k * P) := by
  have transfer (U : Unitary x.H x.H)
      (hq : Function.Commute Qrel U) (hp : Function.Commute P U)
      (ho : Function.Commute (R.spectral.bounded k * P) U) :
      Function.Commute ((openingSpectrum R).bounded k * P) U := by
    have asOperator {F₀ : Op x.H} (h : Function.Commute F₀ U) : Commute (unitaryOp U) F₀ := by
      ext v
      exact (h v).symm
    have hh := openingSpectrum_supported_commutes R (unitaryOp U) hk
      (asOperator hq) (asOperator hp) (asOperator ho)
    intro v
    exact DFunLike.congr_fun hh.eq.symm v
  refine ⟨?_, transfer _ hQ.scalar hP.scalar hOld.scalar, ?_⟩
  · intro U hU
    exact (openingSpectrum_supported_commutes R _ hk
      (hQ.momentum U hU).symm (hP.momentum U hU).symm (hOld.momentum U hU).symm).symm
  · intro L hL
    exact transfer _ (hQ.rotation L hL) (hP.rotation L hL) (hOld.rotation L hL)

/-- The signed mate covariance follows from real-valued calculus and the
same full late projection. -/
theorem openingSpectrum_supported_mate {k : ClockLabel → ℂ} (hk : IsBoundedBorel k)
    (hreal : ∀ y, conj (k y) = k y) :
    Function.Commute ((openingSpectrum R).bounded k * P) M := by
  have h := bounded_real_commutes_mate (openingSpectrum R)
    (fun _ hE => openingSpectrum_mate R hE) hk hreal
  intro v
  change (openingSpectrum R).bounded k (P (M v)) = M ((openingSpectrum R).bounded k (P v))
  have hm : P (M v) = M (P v) := PhysicalClockResolution.late_commutes_mate B j v
  rw [hm]
  exact h (P v)

end QG.Scalar.Microscopic.OpeningInactiveStore
