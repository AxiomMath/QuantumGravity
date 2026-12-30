import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftedRow
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFieldGenerators

/-! The actual primary marker is the fixed multiplier on the positioned filling chart. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open QG.Canonical.ReserveFibre
open QG.Canonical.BindingRanges (shape)
open scoped Classical BigOperators

namespace QG.Scalar.Binding.MovingPhysicalMarkerFactor

open MovingFilling (size)
open MovingFillingFamilies
open private index Positioned fillingMomentum primaryMomentum secondaryMomentum momentum_split
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
open private chartMultiplicity from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftedRow

abbrev OrderedShell (a : Cell) (t : ℕ) := Shell t × Shell a.hardCount × Shell (size a)

/-- Pointwise data left after replacing the primary triple by its total momentum. -/
structure Observation (a : Cell) (t : ℕ) where
  travelling : Shell t
  hard : Shell a.hardCount
  digits : Fin (a.scaleIndex ^ 8) × Fin 2 → Space3
  secondary : Shell 3
  primaryMomentum : Space3

/-- Read the residual point in the original ordering of the filling chart. -/
def observe (c : Constants) (a : Cell) {t : ℕ} (k : OrderedShell a t) : Observation a t where
  travelling := k.1
  hard := k.2.1
  digits := fun j => k.2.2 (index a (.inl j))
  secondary := fun j => k.2.2 (index a (.inr (.inr j)))
  primaryMomentum := primaryMomentum c a k.2.2

/-- The independent hard energy and centre momentum are recovered from the observation. -/
def observedBase (c : Constants) {a : Cell} {t : ℕ} (v : Observation a t) : ℝ × Space3 :=
  (Body.energy c v.hard,
    Body.momentum c v.hard + (c.length • (∑ j, v.digits j) +
      (v.primaryMomentum + Body.momentum c v.secondary)))

/-- The physical graph base on the full ordered shell. -/
def physicalBase (c : Constants) (a : Cell) {t : ℕ} (k : OrderedShell a t) : ℝ × Space3 :=
  (Body.energy c k.2.1, Body.momentum c k.2.1 + Body.momentum c k.2.2)

theorem physicalBase_observe (c : Constants) (a : Cell) {t : ℕ} (k : OrderedShell a t) :
    physicalBase c a k = observedBase c (observe c a k) := by
  rw [physicalBase, momentum_split c a k.2.2]
  rfl

/-- Actual three-leg primary marker amplitude, cut to the positioned chart. -/
def markerMultiplier (c : Constants) (a : Cell) {t : ℕ} (k : OrderedShell a t) : ℂ :=
  if Positioned c a k.2.2 then
    Complex.ofReal (∏ j : Fin 3,
      Body.marker a.scale true (frequency c (k.2.2 (index a (.inr (.inl j))))))
  else 0

/-- The positioned chart coefficient at one fixed travelling and filling spin. -/
def positionedValue (c : Constants) (a : Cell) {t : ℕ}
    (g : OrderedShell a t → ℂ) (k : OrderedShell a t) : ℂ :=
  if Positioned c a k.2.2 then g k / (chartMultiplicity a : ℂ) else 0

theorem positionedChart_append (c : Constants) (a : Cell) {t : ℕ}
    (g : OrderedShell a t → Spins t → Spins (size a) → ℂ) (k : OrderedShell a t)
    (σ : Spins t) (ρ : Spins (size a)) :
    MovingShiftedRow.positionedChart c a (MovingBlockSymmetrization.orderedCoefficient g)
      (Fin.append k.1 (Fin.append k.2.1 k.2.2)) (Fin.append σ (Fin.append (fun _ => sc) ρ)) =
    positionedValue c a (fun k' => g k' σ ρ) k := by
  have htail : MovingShiftedRow.fillingTail a (Fin.append k.1 (Fin.append k.2.1 k.2.2)) =
      k.2.2 := by
    funext j
    simp [MovingShiftedRow.fillingTail, Function.comp_apply]
  rw [MovingShiftedRow.positionedChart, htail, MovingBlockSymmetrization.orderedCoefficient_append]
  rfl

/-- An ordered occupation with the chosen travelling and filling spins. -/
def ordered (a : Cell) {t : ℕ} (σ : Spins t) (ρ : Spins (size a)) (k : OrderedShell a t) :
    Occupation × (Shell a.hardCount × Occupation) :=
  (⟨t, k.1, σ⟩, k.2.1, ⟨size a, k.2.2, ρ⟩)

/-- The physical graph embedding restricted to this occupation and spin branch. -/
def graphPoint (c : Constants) (a : Cell) {t : ℕ} (σ : Spins t) (ρ : Spins (size a))
    (k : OrderedShell a t) : (ℝ × Space3) × (Occupation × (Shell a.hardCount × Occupation)) :=
  (physicalBase c a k, ordered a σ ρ k)

theorem graphPoint_base (c : Constants) (a : Cell) {t : ℕ} (σ : Spins t) (ρ : Spins (size a))
    (k : OrderedShell a t) :
    (graphPoint c a σ ρ k).1 = observedBase c (observe c a k) :=
  physicalBase_observe c a k

section Generator

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b}
  {C τ : ℝ} {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)

private def fillingDigit (i : MovingComplement.Index (N (rowCell a))) : Fin (N (rowCell a)) :=
  ⟨i.1.1, i.2.1⟩

private def fillingResidual {t : ℕ} (i : MovingComplement.Index (N (rowCell a)))
    (ρ : Spins (size a.val)) (v : Observation a.val t) : ℂ :=
  if ρ = vacancyScalarSpin (size a.val) then
    (MovingMarkerFilling.residualWeight c a.val C τ (F.bin a (fillingDigit a i))
      v.primaryMomentum v.digits v.secondary : ℂ)
  else 0

private theorem filling_factor {t : ℕ} (k : OrderedShell a.val t) (hk : Positioned c a.val k.2.2)
    (i : MovingComplement.Index (N (rowCell a))) (ρ : Spins (size a.val)) :
    MovingMarkerFilling.fill F c a (size a.val) i.1.1 k.2.2 ρ =
      markerMultiplier c a.val k * fillingResidual (c := c) F a i ρ (observe c a.val k) := by
  let d := fillingDigit a i
  change MovingMarkerFilling.fill F c a (size a.val) d k.2.2 ρ = _
  rw [MovingMarkerFilling.fill_at_size]
  by_cases h : ρ = vacancyScalarSpin (size a.val)
  · subst ρ
    simp only [markerMultiplier, ite_eq_left hk, fillingResidual, ite_true]
    exact MovingMarkerFilling.factor_ordered (F.bands (rowCell a)) hk
  · simp [MovingMarkerFilling.wave, vacancyScalarSector, fillingResidual, h]

/-- The explicit generator on the physical branch, before restricting to the
positioned chart. -/
def explicitRead (first : ℕ) {t : ℕ} (travel : x.H.E) (i : MovingComplement.Index (N (rowCell a)))
    (σ : Spins t) (ρ : Spins (size a.val)) (k : OrderedShell a.val t) : ℂ :=
  let z := physicalBase c a.val k
  if a.val.fibreDomain first z.1 z.2 then
    a.val.phase b.b z.1 * (OccupationRead.read x travel ⟨t, k.1, σ⟩ *
      (((MovingHardGeometry.hardMeasure c a.val).halfDensity k.2.1 : ℂ) *
        MovingMarkerFilling.fill F c a (size a.val) i.1.1 k.2.2 ρ *
          MovingComplement.hard c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape k.2.1)))
  else 0

/-- The residual coefficient in the observed coordinates. The constant chart
divisor is included here, so the multiplier is the literal marker product. -/
def generatorResidual (first : ℕ) {t : ℕ} (travel : x.H.E)
    (i : MovingComplement.Index (N (rowCell a))) (σ : Spins t) (ρ : Spins (size a.val))
    (v : Observation a.val t) : ℂ :=
  let z := observedBase c v
  if a.val.fibreDomain first z.1 z.2 then
    (a.val.phase b.b z.1 * (OccupationRead.read x travel ⟨t, v.travelling, σ⟩ *
      (((MovingHardGeometry.hardMeasure c a.val).halfDensity v.hard : ℂ) *
        fillingResidual (c := c) F a i ρ v *
          MovingComplement.hard c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape v.hard)))) /
      (chartMultiplicity a.val : ℂ)
  else 0

theorem positioned_explicitRead_factor (first : ℕ) {t : ℕ} (travel : x.H.E)
    (i : MovingComplement.Index (N (rowCell a))) (σ : Spins t) (ρ : Spins (size a.val))
    (k : OrderedShell a.val t) :
    positionedValue c a.val (explicitRead x F a first travel i σ ρ) k =
      markerMultiplier c a.val k * generatorResidual x F a first travel i σ ρ (observe c a.val k) := by
  by_cases hk : Positioned c a.val k.2.2
  · rw [positionedValue, ite_eq_left hk]
    simp only [explicitRead, generatorResidual]
    rw [← physicalBase_observe c a.val k]
    simp only [observe]
    split
    · rw [filling_factor F a k hk i ρ]
      simp only [observe]
      ring
    · simp
  · simp [positionedValue, markerMultiplier, hk]

theorem generatorRead_graphPoint (first : ℕ) {t : ℕ} (travel : x.H.E)
    (i : MovingComplement.Index (N (rowCell a))) (σ : Spins t) (ρ : Spins (size a.val))
    (k : OrderedShell a.val t) :
    MovingFieldGenerators.generatorRead (first := first) x F a travel i
      (graphPoint c a.val σ ρ k) = explicitRead x F a first travel i σ ρ k := rfl

/-- Each actual graph generator has the literal marker product on the positioned chart. -/
theorem positioned_generatorRead_factor (first : ℕ) {t : ℕ} (travel : x.H.E)
    (i : MovingComplement.Index (N (rowCell a))) (σ : Spins t) (ρ : Spins (size a.val))
    (k : OrderedShell a.val t) :
    positionedValue c a.val
      (fun z => MovingFieldGenerators.generatorRead (first := first) x F a travel i
        (graphPoint c a.val σ ρ z)) k =
      markerMultiplier c a.val k * generatorResidual x F a first travel i σ ρ (observe c a.val k) :=
  positioned_explicitRead_factor x F a first travel i σ ρ k

/-- This is the same factor on the frozen whole-shell positioned chart. -/
theorem positionedChart_generatorRead_factor (first : ℕ) {t : ℕ} (travel : x.H.E)
    (i : MovingComplement.Index (N (rowCell a))) (σ : Spins t) (ρ : Spins (size a.val))
    (k : OrderedShell a.val t) :
    MovingShiftedRow.positionedChart c a.val
      (MovingBlockSymmetrization.orderedCoefficient fun z σ' ρ' =>
        MovingFieldGenerators.generatorRead (first := first) x F a travel i
          (graphPoint c a.val σ' ρ' z))
      (Fin.append k.1 (Fin.append k.2.1 k.2.2)) (Fin.append σ (Fin.append (fun _ => sc) ρ)) =
      markerMultiplier c a.val k * generatorResidual x F a first travel i σ ρ (observe c a.val k) := by
  rw [positionedChart_append]
  exact positioned_generatorRead_factor x F a first travel i σ ρ k

/-- The representative selected for each dense pair has the same fixed multiplier. -/
theorem positioned_pairRead_factor (first : ℕ) (hN : 0 < N (rowCell a))
    (v : MovingFieldGenerators.pairGenerators (first := first) x a hN) {t : ℕ}
    (σ : Spins t) (ρ : Spins (size a.val)) :
    ∃ g : Observation a.val t → ℂ, ∀ k : OrderedShell a.val t,
      positionedValue c a.val
        (fun z => MovingFieldGenerators.pairRead (first := first) x F a hN v
          (graphPoint c a.val σ ρ z)) k = markerMultiplier c a.val k * g (observe c a.val k) :=
  ⟨generatorResidual x F a first v.property.choose.1 v.property.choose.2 σ ρ,
    positioned_generatorRead_factor x F a first v.property.choose.1 v.property.choose.2 σ ρ⟩

end Generator

end QG.Scalar.Binding.MovingPhysicalMarkerFactor
