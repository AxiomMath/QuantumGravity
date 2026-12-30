import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationEvents
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexShellOperator

/-! The physical projection precedes the ordered averages on the sharp events. -/

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

variable {H : Hilbert} (S : Sectors H)

/-- The actual normalized-Haar, scalar-even and mate-odd shell, followed
by the free-energy average and then the squared-energy average. -/
def wickVertexDyadic_projectedShell (ħ wE wSq : ℝ) (T : Op H) : Op H :=
  relativeEntry_countOrderedAverages (S.fock ħ).energy
    ((relativeEntry_countSquareEnergy ħ).spectral S) wE wSq
    (wickVertexDyadic_physicalSymmetry S T) wickVertexPlateauWindow_integrable

theorem wickVertexDyadic_projectedShell_norm (ħ wE wSq : ℝ) (T : Op H) :
    ‖wickVertexDyadic_projectedShell S ħ wE wSq T‖ ≤
      (∫ t, ‖wickVertexPlateauWindow t‖)^2 * ‖T‖ := by
  refine (relativeEntry_countOrderedAverages_norm (S.fock ħ).energy
    ((relativeEntry_countSquareEnergy ħ).spectral S) wE wSq
    (wickVertexDyadic_physicalSymmetry S T) wickVertexPlateauWindow_integrable).trans ?_
  exact mul_le_mul_of_nonneg_left (wickVertexDyadic_symmetryProjection_norm S _ _ _ T) (sq_nonneg _)

/-- The two independent radial events are preserved in the exact
physical order of Haar, parity and the two energy averages. -/
theorem wickVertexDyadic_projectedShell_radialBlock (ħ wE wSq : ℝ)
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (A : ShellObservable X) (B : ShellObservable Y)
    {p : Set X} {q : Set Y} (hp : MeasurableSet p) (hq : MeasurableSet q)
    (hP : ∀ n (k l : Shell n), (∀ i, ‖k i‖ = ‖l i‖) →
      (A.value n k ∈ p ↔ A.value n l ∈ p))
    (hQ : ∀ n (k l : Shell n), (∀ i, ‖k i‖ = ‖l i‖) →
      (B.value n k ∈ q ↔ B.value n l ∈ q))
    (T : Op H) :
    let P := (A.spectral S).P p
    let Q := (B.spectral S).P q
    P.comp (T.comp Q) = 0 → P.comp ((wickVertexDyadic_projectedShell S ħ wE wSq T).comp Q) = 0 := by
  intro P Q hZero
  exact relativeEntry_countPhysicalAverage_zero_block S ħ wE wSq A B hp hq
    (wickVertexDyadic_physicalSymmetry S T) wickVertexPlateauWindow_integrable
    (wickVertexDyadic_physicalSymmetry_radialBlock S A hp hP B hq hQ T hZero)

private theorem wickVertexDyadic_time_value (ħ : ℝ) {n : ℕ} (k l : Shell n)
    (h : ∀ i, ‖k i‖ = ‖l i‖) : (freeTotal ħ k).1 = (freeTotal ħ l).1 := by
  simp only [freeTotal_time, h]

private theorem wickVertexDyadic_square_value (ħ : ℝ) {n : ℕ} (k l : Shell n)
    (h : ∀ i, ‖k i‖ = ‖l i‖) :
    (relativeEntry_countSquareEnergy ħ).value n k = (relativeEntry_countSquareEnergy ħ).value n l := by
  simp only [relativeEntry_countSquareEnergy, h]

/-- In particular the original sharp free-energy clips on both sides of a physical
count-cut shell survive the full projection. -/
theorem wickVertexDyadic_projectedShell_energyBlock (ħ wE wSq : ℝ)
    {p q : Set ℝ} (hp : MeasurableSet p) (hq : MeasurableSet q) (T : Op H) :
    let E := (S.fock ħ).energy
    (E.P p).comp (T.comp (E.P q)) = 0 →
      (E.P p).comp ((wickVertexDyadic_projectedShell S ħ wE wSq T).comp (E.P q)) = 0 :=
  wickVertexDyadic_projectedShell_radialBlock S ħ wE wSq
    (ShellObservable.charge ħ) (ShellObservable.charge ħ)
    (measurable_fst hp) (measurable_fst hq)
    (fun _ k l h => by change ((freeTotal ħ k).1 ∈ p ↔ (freeTotal ħ l).1 ∈ p)
                       rw [wickVertexDyadic_time_value ħ k l h])
    (fun _ k l h => by change ((freeTotal ħ k).1 ∈ q ↔ (freeTotal ħ l).1 ∈ q)
                       rw [wickVertexDyadic_time_value ħ k l h]) T

theorem wickVertexDyadic_projectedShell_squareBlock (ħ wE wSq : ℝ)
    {p q : Set ℝ} (hp : MeasurableSet p) (hq : MeasurableSet q) (T : Op H) :
    let Sq := (relativeEntry_countSquareEnergy ħ).spectral S
    (Sq.P p).comp (T.comp (Sq.P q)) = 0 →
      (Sq.P p).comp ((wickVertexDyadic_projectedShell S ħ wE wSq T).comp (Sq.P q)) = 0 :=
  wickVertexDyadic_projectedShell_radialBlock S ħ wE wSq
    (relativeEntry_countSquareEnergy ħ) (relativeEntry_countSquareEnergy ħ) hp hq
    (fun _ k l h => by rw [wickVertexDyadic_square_value ħ k l h])
    (fun _ k l h => by rw [wickVertexDyadic_square_value ħ k l h]) T

/-- The physical active-annulus count projection on the right and the
ordinary free-energy event on the left use the same clipped operator. -/
theorem wickVertexDyadic_projectedShell_energyCountBlock (ħ wE wSq : ℝ)
    {p q J : Set ℝ} (hp : MeasurableSet p) (hq : MeasurableSet q) (hJ : MeasurableSet J) (T : Op H) :
    let ann := {k : Space3 | ‖k‖ ∈ J}
    let E := (S.fock ħ).energy
    let N := (relativeEntry_countBandNumber ann (hJ.preimage continuous_norm.measurable)).spectral S
    (E.P p).comp (T.comp (N.P q)) = 0 →
      (E.P p).comp ((wickVertexDyadic_projectedShell S ħ wE wSq T).comp (N.P q)) = 0 :=
  wickVertexDyadic_projectedShell_radialBlock S ħ wE wSq (ShellObservable.charge ħ)
    (relativeEntry_countBandNumber _ (hJ.preimage continuous_norm.measurable))
    (measurable_fst hp) hq
    (fun _ k l h => by change ((freeTotal ħ k).1 ∈ p ↔ (freeTotal ħ l).1 ∈ p)
                       rw [wickVertexDyadic_time_value ħ k l h])
    (fun n k l h => by
      change (∑ i : Fin n, if ‖k i‖ ∈ J then (1 : ℝ) else 0) ∈ q ↔
        (∑ i : Fin n, if ‖l i‖ ∈ J then (1 : ℝ) else 0) ∈ q
      simp only [h]) T

end QG.Scalar.Fields
