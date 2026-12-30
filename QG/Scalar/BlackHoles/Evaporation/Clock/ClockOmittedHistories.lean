import QG.Scalar.BlackHoles.Evaporation.Clock.ClockFiniteColumns

/-! Omitted strict histories are measured in the coherent output before
a physical receiver or a chronological restriction is applied. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Evaporation.ClockOmittedHistories

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Scalar.Microscopic StrictMixerPath
open ClockEntangledMean (GridWord gridContact)
open ClockFiniteColumns (BodyDim BodyClock)

variable {s : IdleLaw.Setting} {d : Mesh s} (D : Allocation d) (F : Barrier)
  {J : Finset ℕ} {start : J}
  {ι : ClockTest → J → Type*} [∀ j t, Fintype (ι j t)]
  {E : ClockTest → J → Type*} [∀ j t, NormedAddCommGroup (E j t)]
  [∀ j t, InnerProductSpace ℂ (E j t)]

abbrev Coefficients (d : Mesh s) (start : J) (ι : ClockTest → J → Type*)
    (E : ClockTest → J → Type*) := ∀ j t, ι j t → Fin (BodyDim d start) → E j t

variable (path : ∀ j t, ι j t → StrictMixerPath GridWord start t)
  (e : Coefficients d start ι E)
  (accept : ∀ j t, ι j t → Prop)

/-- The exact coefficient restriction, fixed before the mixer draw. -/
def included : Coefficients d start ι E :=
  fun j t i a => if accept j t i then e j t i a else 0

/-- The coherent complement uses the same actual path coefficients. -/
def omitted : Coefficients d start ι E :=
  fun j t i a => if accept j t i then 0 else e j t i a

/-- Multiplication by the fixed history mask splits the complete coherent
column by an exact subtraction. -/
theorem full_sub_included (j : ClockTest) (U : MixerTuple (BodyDim d (J := J))) :
    ClockFiniteColumns.column D F path e j U -
      ClockFiniteColumns.column D F path (included e accept) j U =
      ClockFiniteColumns.column D F path (omitted e accept) j U := by
  rw [ClockFiniteColumns.column_sub]
  congr 1
  funext j t i a
  by_cases h : accept j t i <;> simp [included, omitted, h]

/-- The omitted mean on the common mixer draw is the original numerical
mass of precisely those omitted histories, with the incident spectator
norm weights retained. -/
theorem omitted_integral (hp : ∀ j t, Function.Injective (path j t)) (j : ClockTest) :
    (∫ U, ‖ClockFiniteColumns.column D F path (omitted e accept) j U‖ ^ 2
      ∂mixerTupleHaar (BodyDim d (J := J))) =
      ∑ t, ∑ i : ι j t, if accept j t i then 0 else
        (numericalWeight (gridContact D F) (path j t i)).re * ∑ a, ‖e j t i a‖ ^ 2 := by
  rw [ClockFiniteColumns.integral_norm_sq D F path _ hp]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : accept j t i <;> simp [omitted, h]

/-- Any contractive physical placement can reuse the same numerical
omission budget on the original finite law. -/
theorem placed_omitted_integral_le
    (hp : ∀ j t, Function.Injective (path j t)) (j : ClockTest)
    {X : Type*} [NormedAddCommGroup X]
    (place : MixerTuple (BodyDim d (J := J)) → BodyClock d (E j) → X)
    (hplace : ∀ U a, ‖place U a‖ ≤ ‖a‖)
    (hint : Integrable (fun U => ‖place U (ClockFiniteColumns.column D F path
      (omitted e accept) j U)‖ ^ 2) (mixerTupleHaar (BodyDim d (J := J)))) :
    (∫ U, ‖place U (ClockFiniteColumns.column D F path (omitted e accept) j U)‖ ^ 2
      ∂mixerTupleHaar (BodyDim d (J := J))) ≤
      ∑ t, ∑ i : ι j t, if accept j t i then 0 else
        (numericalWeight (gridContact D F) (path j t i)).re * ∑ a, ‖e j t i a‖ ^ 2 := by
  rw [← omitted_integral D F path e accept hp]
  apply integral_mono hint
    (((ClockFiniteColumns.column_continuous D F path (omitted e accept) j).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  intro U
  exact pow_le_pow_left₀ (norm_nonneg _) (hplace U _) 2

end QG.Scalar.Evaporation.ClockOmittedHistories
