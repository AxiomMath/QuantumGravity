import QG.Scalar.Scattering.Reserves.PhysicalDirectionRealOperators
import QG.Scalar.Scattering.Reserves.MeasurableRealReserveSplice
import QG.Scalar.Scattering.Reserves.MeasurableReserveSplice
import QG.Scalar.Scattering.Reserves.RealReserveSpliceIdentities

/-! A deterministic reserve splice commuting with a fixed antiunitary
involution. The two replacement maps are selected in its real fixed space. -/

noncomputable section
open Function MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace QG.Scalar.Scattering.DirectionReal

open private AnnularFrame.conjugationFixed AnnularFrame.conjugationFixed_complete
  AnnularFrame.conjugationRealPart AnnularFrame.conjugationImagPart
  AnnularFrame.conjugationFixed_inner from QG.Scalar.Scattering.AnnularFrames.CellAnnularConjugateBasis
open private continuous_realPart continuous_imagPart from QG.Scalar.Scattering.Reserves.PhysicalDirectionRealOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
attribute [local instance] AnnularFrame.conjugationFixed_complete

variable (C : H ≃ₗᵢ⋆[ℂ] H) (hCC : Involutive C)

/-- A real reserve configuration with respect to the fixed conjugation. -/
structure SpliceInputs (D : ReserveSpliceData ℂ H) : Prop where
  trial : Function.Commute C D.trial
  target : Function.Commute C D.target
  reserve : Function.Commute C D.reserve
  retained : Function.Commute C D.retained
  polar : Function.Commute C D.polar
  first : ∀ i, C (D.first i) = D.first i
  second : ∀ i, C (D.second i) = D.second i

omit [CompleteSpace H] in
private theorem restrict_mul_eq {A B P : H →L[ℂ] H}
    (hA : Function.Commute C A) (hB : Function.Commute C B) (hP : Function.Commute C P) (h : A * B = P) :
    restrict C A hA * restrict C B hB = restrict C P hP := by
  ext x
  exact DFunLike.congr_fun h (x : H)

omit [CompleteSpace H] in
private theorem restrict_mul_eq_zero {A B : H →L[ℂ] H}
    (hA : Function.Commute C A) (hB : Function.Commute C B) (h : A * B = 0) :
    restrict C A hA * restrict C B hB = 0 := by
  ext x
  exact DFunLike.congr_fun h (x : H)

include hCC in
private theorem restrict_projection {P : H →L[ℂ] H} (hP : Function.Commute C P) (h : IsStarProjection P) :
    IsStarProjection (restrict C P hP) := by
  refine ⟨restrict_mul_eq C hP hP hP h.isIdempotentElem.eq, ?_⟩
  change (restrict C P hP).adjoint = restrict C P hP
  rw [restrict_adjoint C hCC P hP]
  exact congrArg (fun A => restrict C A.1 A.2)
    (Subtype.ext (show P.adjoint = P from h.isSelfAdjoint.star_eq) :
      (⟨P.adjoint, adjoint_commutes C hCC P hP⟩ : {A : H →L[ℂ] H // Function.Commute C A}) = ⟨P, hP⟩)

omit [CompleteSpace H] in
private theorem orthonormal_fixed {u : ℕ → H} (hu : ∀ i, C (u i) = u i)
    (h : Orthonormal ℂ u) : Orthonormal ℝ (fun i => (⟨u i, hu i⟩ : AnnularFrame.conjugationFixed C)) := by
  rw [orthonormal_iff_ite] at h ⊢
  intro i j
  apply Complex.ofReal_injective
  rw [← AnnularFrame.conjugationFixed_inner]
  change ⟪u i, u j⟫_ℂ = _
  rw [h i j]
  split_ifs <;> simp

/-- The original complex reserve data restricted to the fixed real space. -/
private def restrictSpliceData (D : ReserveSpliceData ℂ H) (h : SpliceInputs C D) :
    RealReserveSpliceData (AnnularFrame.conjugationFixed C) where
  trial := restrict C D.trial h.trial
  target := restrict C D.target h.target
  reserve := restrict C D.reserve h.reserve
  retained := restrict C D.retained h.retained
  polar := restrict C D.polar h.polar
  trial_proj := restrict_projection C hCC h.trial D.trial_proj
  target_proj := restrict_projection C hCC h.target D.target_proj
  reserve_proj := restrict_projection C hCC h.reserve D.reserve_proj
  retained_proj := restrict_projection C hCC h.retained D.retained_proj
  trial_reserve := restrict_mul_eq C h.trial h.reserve h.reserve D.trial_reserve
  trial_retained := restrict_mul_eq C h.trial h.retained h.retained D.trial_retained
  target_reserve := restrict_mul_eq C h.target h.reserve h.reserve D.target_reserve
  retained_reserve := restrict_mul_eq_zero C h.retained h.reserve D.retained_reserve
  polar_initial := by
    rw [restrict_adjoint C hCC D.polar h.polar]
    exact restrict_mul_eq C (adjoint_commutes C hCC D.polar h.polar) h.polar h.retained D.polar_initial
  polar_target := restrict_mul_eq C h.target h.polar h.polar D.polar_target
  polar_reserve := restrict_mul_eq_zero C h.reserve h.polar D.polar_reserve
  first i := ⟨D.first i, h.first i⟩
  second i := ⟨D.second i, h.second i⟩
  first_orthonormal := orthonormal_fixed C h.first D.first_orthonormal
  second_orthonormal := orthonormal_fixed C h.second D.second_orthonormal
  first_reserve i := Subtype.ext (D.first_reserve i)
  second_reserve i := Subtype.ext (D.second_reserve i)
  first_second i j := by
    apply Complex.ofReal_injective
    rw [← AnnularFrame.conjugationFixed_inner, Complex.ofReal_zero]
    exact D.first_second i j

variable [SeparableSpace H]

/-- Select the splice in the fixed real Hilbert space and extend it complex-linearly. -/
def splice (D : ReserveSpliceData ℂ H) (h : SpliceInputs C D) : H →L[ℂ] H :=
  extend C hCC (restrictSpliceData C hCC D h).splice

theorem splice_initial (D : ReserveSpliceData ℂ H) (h : SpliceInputs C D) :
    (splice C hCC D h).adjoint * splice C hCC D h = D.trial := by
  let R := restrictSpliceData C hCC D h
  change (extend C hCC R.splice).adjoint * extend C hCC R.splice = _
  rw [← extend_adjoint, ← extend_mul, R.splice_initial]
  exact extend_restrict C hCC D.trial h.trial

theorem splice_final (D : ReserveSpliceData ℂ H) (h : SpliceInputs C D) :
    splice C hCC D h * (splice C hCC D h).adjoint = D.target := by
  let R := restrictSpliceData C hCC D h
  change extend C hCC R.splice * (extend C hCC R.splice).adjoint = _
  rw [← extend_adjoint, ← extend_mul, R.splice_final]
  exact extend_restrict C hCC D.target h.target

theorem splice_retained (D : ReserveSpliceData ℂ H) (h : SpliceInputs C D) :
    splice C hCC D h * D.retained = D.polar := by
  let R := restrictSpliceData C hCC D h
  have hr : extend C hCC R.retained = D.retained := extend_restrict C hCC D.retained h.retained
  change extend C hCC R.splice * D.retained = _
  rw [← hr, ← extend_mul, R.splice_retained]
  exact extend_restrict C hCC D.polar h.polar

theorem splice_commutes (D : ReserveSpliceData ℂ H) (h : SpliceInputs C D) :
    Function.Commute C (splice C hCC D h) :=
  extend_commutes C hCC _

theorem splice_eq {D E : ReserveSpliceData ℂ H} (hD : SpliceInputs C D) (hE : SpliceInputs C E)
    (h : D = E) : splice C hCC D hD = splice C hCC E hE := by
  subst E
  rfl

/-- The selected map depends only on the five operators and the two lanes. -/
theorem splice_eq_of_fields {D E : ReserveSpliceData ℂ H}
    (hD : SpliceInputs C D) (hE : SpliceInputs C E)
    (hTrial : D.trial = E.trial) (hTarget : D.target = E.target)
    (hReserve : D.reserve = E.reserve) (hRetained : D.retained = E.retained)
    (hPolar : D.polar = E.polar) (hFirst : D.first = E.first) (hSecond : D.second = E.second) :
    splice C hCC D hD = splice C hCC E hE := by
  apply splice_eq C hCC hD hE
  cases D
  cases E
  simp_all only

variable {A : Type*} [MeasurableSpace A] [MeasurableSpace H] [BorelSpace H]
  {D : A → ReserveSpliceData ℂ H}

omit [SeparableSpace H] [BorelSpace H] in
private theorem restrictSpliceData_measurable (h : ∀ a, SpliceInputs C (D a))
    (hD : ReserveSpliceData.MeasurableData D) :
    RealReserveSpliceData.MeasurableData (fun a => restrictSpliceData C hCC (D a) (h a)) where
  trial x := (hD.trial (x : H)).subtype_mk
  target x := (hD.target (x : H)).subtype_mk
  reserve x := (hD.reserve (x : H)).subtype_mk
  retained x := (hD.retained (x : H)).subtype_mk
  polar x := (hD.polar (x : H)).subtype_mk
  polarAdjoint x := by
    change Measurable (fun a => (restrict C (D a).polar (h a).polar).adjoint x)
    simp_rw [restrict_adjoint C hCC]
    exact (hD.polarAdjoint (x : H)).subtype_mk
  first i := (hD.first i).subtype_mk

/-- Forward application of the selected complex splice on a measurable section. -/
theorem measurable_splice_apply (h : ∀ a, SpliceInputs C (D a))
    (hD : ReserveSpliceData.MeasurableData D) {x : A → H} (hx : Measurable x) :
    Measurable (fun a => splice C hCC (D a) (h a) (x a)) := by
  let R (a : A) := restrictSpliceData C hCC (D a) (h a)
  have hR : RealReserveSpliceData.MeasurableData R := restrictSpliceData_measurable C hCC h hD
  have hr := RealReserveSpliceData.measurable_splice_apply hR
    ((continuous_realPart C hCC).measurable.comp hx)
  have hi := RealReserveSpliceData.measurable_splice_apply hR
    ((continuous_imagPart C hCC).measurable.comp hx)
  simp only [splice, extend_apply]
  exact (measurable_subtype_coe.comp hr).add ((measurable_subtype_coe.comp hi).const_smul Complex.I)

/-- Adjoint application of the selected complex splice on a measurable section. -/
theorem measurable_splice_adjoint_apply (h : ∀ a, SpliceInputs C (D a))
    (hD : ReserveSpliceData.MeasurableData D) {x : A → H} (hx : Measurable x) :
    Measurable (fun a => (splice C hCC (D a) (h a)).adjoint (x a)) := by
  let R (a : A) := restrictSpliceData C hCC (D a) (h a)
  have hR : RealReserveSpliceData.MeasurableData R := restrictSpliceData_measurable C hCC h hD
  have hr := RealReserveSpliceData.measurable_splice_adjoint_apply hR
    ((continuous_realPart C hCC).measurable.comp hx)
  have hi := RealReserveSpliceData.measurable_splice_adjoint_apply hR
    ((continuous_imagPart C hCC).measurable.comp hx)
  simp only [splice, ← extend_adjoint, extend_apply]
  exact (measurable_subtype_coe.comp hr).add ((measurable_subtype_coe.comp hi).const_smul Complex.I)

end QG.Scalar.Scattering.DirectionReal
