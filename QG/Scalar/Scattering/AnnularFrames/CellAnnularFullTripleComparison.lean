import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleRestCutActions

/-! Onto rest comparison from both triple cuts to the velocity extension of
the entire physical rest coefficient sum in each scalar parity. -/

noncomputable section

open Function MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open QG.Scalar.Binding

open private parityScalar from QG.Scalar.Scattering.AnnularFrames.CellAnnularBodyParity
open private bodyTripleInclusion bodyTripleInclusion_rotation
  bodyTripleInclusion_mate bodyTripleInclusion_parity
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleRestCutActions

private abbrev singleTriple (f : UnitRestOccupation 1) : UnitRestCoefficient :=
  lp.single (E := UnitRestOccupation) 2 1 f

private theorem singleTriple_action (U : ∀ n, UnitRestOccupation n → UnitRestOccupation n)
    (hzero : ∀ n, U n 0 = 0) (v : UnitRestOccupation 1) (n : ℕ) :
    singleTriple (U 1 v) n = U n (singleTriple v n) := by
  by_cases hn : n = 1
  · subst n
    rw [singleTriple, lp.single_apply_self, lp.single_apply_self]
  · rw [singleTriple, lp.single_apply_ne _ _ _ hn, lp.single_apply_ne _ _ _ hn, hzero]

private theorem singleTriple_parity (b odd : Bool) (f : tripleBodyParity b odd) :
    singleTriple (bodyTripleInclusion b f.val) ∈ fullRestParity odd := by
  rw [mem_fullRestParity]
  apply lp.ext
  funext n
  rw [fullRestSign_apply, ← singleTriple_action (fun n => occupationScalarSign n)
    (fun n => (occupationScalarSign n).map_zero)]
  rw [bodyTripleInclusion_parity b odd f]
  exact congrArg (fun v : UnitRestCoefficient => v n)
    (lp.single_smul (E := UnitRestOccupation) 2 1 _ _)

/-- Include a physical triple cut at occupation three in the full scalar parity. -/
def fullRestTripleCutInclusion (b odd : Bool) : tripleBodyParity b odd →ₗᵢ[ℂ] fullRestParity odd where
  toLinearMap :=
    ((lp.singleContinuousLinearMap ℂ UnitRestOccupation 2 1).toLinearMap.comp
      ((bodyTripleInclusion b).toLinearMap.comp (tripleBodyParity b odd).subtype)).codRestrict
      (fullRestParity odd) (singleTriple_parity b odd)
  norm_map' f := by
    change ‖singleTriple (bodyTripleInclusion b f.val)‖ = ‖f.val‖
    exact (lp.norm_single (E := UnitRestOccupation) (p := 2) (by norm_num) 1
      (bodyTripleInclusion b f.val)).trans ((bodyTripleInclusion b).norm_map f.val)

theorem fullRestTripleCutInclusion_rotation (b odd : Bool) (g : VacancySO3)
    (f : tripleBodyParity b odd) :
    fullRestTripleCutInclusion b odd (tripleParityRotation b odd g f) =
      fullRestParityRotation odd g (fullRestTripleCutInclusion b odd f) := by
  apply Subtype.ext
  apply lp.ext
  funext n
  change singleTriple (bodyTripleInclusion b (tripleBodyRotation b g f.val)) n =
    fullRestRotation g (singleTriple (bodyTripleInclusion b f.val)) n
  rw [bodyTripleInclusion_rotation, fullRestRotation_apply]
  exact singleTriple_action (fun n => restOccupationRotation n g)
    (fun n => (restOccupationRotation n g).map_zero) _ n

theorem fullRestTripleCutInclusion_mate (b odd : Bool) (f : tripleBodyParity b odd) :
    fullRestTripleCutInclusion b odd (tripleParityMate b odd f) =
      fullRestParityMate odd (fullRestTripleCutInclusion b odd f) := by
  apply Subtype.ext
  apply lp.ext
  funext n
  change singleTriple (bodyTripleInclusion b (tripleBodyMate b f.val)) n =
    fullRestMate (singleTriple (bodyTripleInclusion b f.val)) n
  rw [bodyTripleInclusion_mate, fullRestMate_apply]
  exact singleTriple_action (fun n => restOccupationMate n)
    (fun n => (restOccupationMate n).map_zero) _ n

/-- An onto rotation- and reversal-intertwining comparison with the full rest
sum as coefficient space, for each prescribed pair of cuts and scalar parity. -/
theorem exists_fullRestVelocityCutComparison (b odd : Bool) :
    ∃ E : tripleBodyParity b odd ≃ₗᵢ[ℂ] RestVelocityCut b (fullRestParity odd),
      (∀ g f, E (tripleParityRotation b odd g f) =
        restVelocityRotation b g (fullRestParityRotation odd g) (E f)) ∧
      (∀ f, E (tripleParityMate b odd f) =
        restVelocityMate b (fullRestParityMate odd) (fullRestParityMate_involutive odd) (E f)) :=
  exists_restVelocityCutComparison b odd (fullRestParityRotation odd) (fullRestParityMate odd)
    (measurable_fullRestParityRotation odd) (fullRestParityRotation_mul odd)
    (fullRestParityMate_involutive odd) (fullRestParityMate_commutes odd)
    (fullRestTripleCutInclusion b odd) (fullRestTripleCutInclusion_rotation b odd)
    (fullRestTripleCutInclusion_mate b odd)

/-- Choose the comparison for one cut, using the full rest coefficient space. -/
def fullRestVelocityCutComparison (b odd : Bool) :
    tripleBodyParity b odd ≃ₗᵢ[ℂ] RestVelocityCut b (fullRestParity odd) :=
  Classical.choose (exists_fullRestVelocityCutComparison b odd)

/-- The two prescribed velocity cuts with coefficients in the full scalar parity. -/
abbrev FullRestVelocityCuts (odd : Bool) :=
  PiLp 2 (fun b : Bool => RestVelocityCut b (fullRestParity odd))

/-- The onto rest comparison with both cuts retained. -/
def fullRestActiveUnitary (odd : Bool) :
    TripleRestParity odd ≃ₗᵢ[ℂ] FullRestVelocityCuts odd :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun b => fullRestVelocityCutComparison b odd)

theorem fullRestActiveUnitary_rotation (odd : Bool) (g : VacancySO3) (f : TripleRestParity odd) :
    fullRestActiveUnitary odd (tripleRestRotation odd g f) =
      WithLp.toLp 2 (fun b =>
        restVelocityRotation b g (fullRestParityRotation odd g) ((fullRestActiveUnitary odd f).ofLp b)) := by
  apply WithLp.ofLp_injective 2
  exact funext fun b => (Classical.choose_spec (exists_fullRestVelocityCutComparison b odd)).1 g (f.ofLp b)

theorem fullRestActiveUnitary_mate (odd : Bool) (f : TripleRestParity odd) :
    fullRestActiveUnitary odd (tripleRestMate odd f) =
      WithLp.toLp 2 (fun b => restVelocityMate b (fullRestParityMate odd)
        (fullRestParityMate_involutive odd) ((fullRestActiveUnitary odd f).ofLp b)) := by
  apply WithLp.ofLp_injective 2
  exact funext fun b => (Classical.choose_spec (exists_fullRestVelocityCutComparison b odd)).2 (f.ofLp b)

end QG.Scalar.Scattering.AnnularFrame
