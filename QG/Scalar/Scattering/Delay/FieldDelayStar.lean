import QG.Scalar.Scattering.Delay.FieldDelayStarColumns
import QG.Scalar.Scattering.Products.FieldClockForm
import QG.Scalar.Scattering.LowerClock.FieldFamilyCut
import QG.Scalar.Scattering.Delay.DelayStarGenerator

/-! Field action of the piece projection and the installed delay operators. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical Canonical.RadialDelay Canonical.LogMass

open private delaySinglePieceSet from QG.Scalar.Scattering.Delay.DelayPieceProjection
open private delayStarGenerator_inner from QG.Scalar.Scattering.Delay.DelayStarGenerator
open private originalActiveCutQuartic originalPairWeightedMarginals
  from QG.Scalar.Scattering.Delay.DelayStarForms
open private pairSlotMeasure activeCutQuartic_apply from QG.Scalar.Scattering.Delay.DelayStarQuartic
open private pairSlotTerm from QG.Scalar.Scattering.Delay.DelayStarSchur
open private shellEnergySet measurableSet_shellEnergySet leftCartesian rightCartesian
  from QG.Scalar.Scattering.LowerClock.LiftIntegrability
open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private LowerClockSlotAbsoluteBound lowerClock_slotBound_of_absolute
  lowerClock_slotForm lowerClock_slotForm_apply lowerClock_slotMeasure lowerClock_slotTerm
  lowerClock_slotLeft lowerClock_slotRight from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private lowerClock_cutKernel lowerClock_pairSlot_bound
  from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private fieldDelayColumn fieldDelayColumns fieldDelayColumn_apply
  fieldDelayColumn_forward fieldDelayColumn_dual from QG.Scalar.Scattering.Delay.FieldDelayStarColumns

variable {c : Constants} {x : Realized c} {M : UpperMesh}
set_option autoImplicit false
set_option maxHeartbeats 850000

/-- The occupation and delay-piece projection preserves the field families. -/
theorem fieldDelayPna (x : Realized c) (d : Design c M) (n : ℕ) (a : ℤ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (Pna x d n a) := by
  classical
  apply fieldFamilies_diagonal
  intro m
  refine ⟨fun q => if q ∈ delaySinglePieceSet c d n a m then 1 else 0, fun v => ?_⟩
  filter_upwards [delayPna_wave x d n a v m] with q hq
  rw [hq]
  by_cases h : q ∈ delaySinglePieceSet c d n a m <;> simp [h]

private theorem delaySlot_integral (p : Packets x) (K : KernelRS 2 2)
    (D : ℝ) (n : ℕ) (i j : Spins 2) (u v : LowerClockCartesianL2 0 n) :
    (∫ z, lowerClock_slotTerm c (m := 0) (l := 0) (n := n) (lowerClock_cutKernel D K) i j u v z
      ∂lowerClock_slotMeasure p 0 0 n) =
    ∫ z, pairSlotTerm c K i j u v z ∂pairSlotMeasure p D n := by
  let ν : Measure (Shell n) := volume
  let μ := p.measure 2 2
  let U := shellEnergySet 2 2 D
  let Z := (Prod.snd : Shell n × (Shell 2 × Shell 2) → Shell 2 × Shell 2) ⁻¹' U
  have hZ : MeasurableSet Z := measurable_snd (measurableSet_shellEnergySet 2 2 D)
  have hμ := p.coarea 2 2 (by decide) (by decide)
  let : SigmaFinite μ := conservation_sigmaFinite hμ
  have hcut : pairSlotMeasure p D n = (ν.prod μ).restrict Z := by
    dsimp only [pairSlotMeasure, Z]
    rw [← univ_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hcut, ← integral_indicator hZ]
  apply integral_congr_ae
  have hc := (quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae hμ.1
  filter_upwards [hc] with z hz
  by_cases hD : (total z.2.1).1 ≤ D
  · have hz' : z ∈ Z := ⟨hD, hz.2.2 ▸ hD⟩
    simp only [indicator_of_mem hz', pairSlotTerm, lowerClock_slotTerm, lowerClock_cutKernel,
      hD, ite_true, lowerClock_slotLeft, lowerClock_slotRight, leftCartesian, rightCartesian]
    rfl
  · have hz' : z ∉ Z := fun hz' => hD hz'.1
    simp only [indicator_of_notMem hz', lowerClock_slotTerm, lowerClock_cutKernel, hD,
      ite_false, mul_zero, zero_mul]

private theorem fieldForm_delayQuartic (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (n : ℕ) (a : ℤ) (leftStar rightStar out : Bool) :
    let P := Pna x d (2+n) a
    let D := delayPieceEnergyCap c d.windows (2+n) a
    FieldForm x out (fun u v => originalActiveCutQuartic p A D n
      (fieldDelayColumns ϑ d.windows n leftStar (P u))
      (fieldDelayColumns ϑ d.windows n rightStar (P v))) := by
  intro P D
  let K := pairKernel A c false
  let hK := measurable_pairKernel A c false
  let hW := originalPairWeightedMarginals p A D
  let C (i j : Spins 2) := Real.sqrt ((hW i j).choose) * Real.sqrt ((hW i j).choose_spec.choose)
  have hC (i j : Spins 2) :
      LowerClockSlotAbsoluteBound p (m := 0) (l := 0) (lowerClock_cutKernel D K) n i j (C i j) :=
    lowerClock_pairSlot_bound p K hK D n i j (hW i j).choose_spec.choose_spec
  let Q (i j : Spins 2) :=
    lowerClock_slotForm p (m := 0) (l := 0) (lowerClock_cutKernel D K) n i j
      (lowerClock_slotBound_of_absolute p (m := 0) (l := 0) _ n i j (hC i j))
  let L := fun b i => fieldDelayColumn x ϑ d.windows (n := n) b i leftStar
  let R := fun b j => fieldDelayColumn x ϑ d.windows (n := n) b j rightStar
  have h : FieldForm x out (fun u v => ∑ b : Spins n, ∑ i : Spins 2, ∑ j : Spins 2,
      Q i j (L b i u) (R b j v)) := by
    apply FieldForm.sum
    intro b _
    apply FieldForm.sum
    intro i _
    apply FieldForm.sum
    intro j _
    exact fieldForm_slot p (m := 0) (l := 0) (n := n) _ i j (hC i j) (fieldDelayColumn_forward x ϑ d.windows b i leftStar out)
      (fieldDelayColumn_dual x ϑ d.windows b j rightStar out)
  have hP : FieldAction out (fieldFamilies x) (fieldFamilies x) P := fieldDelayPna x d (2+n) a out
  have hP' : P.adjoint = P := (delayPna_selfAdjoint x d (2+n) a).adjoint_eq
  refine ((FieldForm.mul (RadialForms.coefficient 2 2 n : ℂ) h).cut hP (by rwa [hP'])).congr ?_
  intro u v
  rw [originalActiveCutQuartic, activeCutQuartic_apply]
  congr 1
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  dsimp only [Q, L, R]
  rw [lowerClock_slotForm_apply, delaySlot_integral, fieldDelayColumn_apply, fieldDelayColumn_apply]

/-- The installed exact star generator preserves the split field families. -/
theorem fieldDelayStar (p : Packets x) (A : CollisionData) (d : Design c M) (ϑ : Cutoff)
    (n : ℕ) (a : ℤ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (delayStarGenerator p A d ϑ n a) := by
  have h₁ := fieldForm_delayQuartic p A d ϑ n a false true out
  have h₂ := fieldForm_delayQuartic p A d ϑ n a true false out
  apply (FieldForm.mul (1/4) (h₁.sub h₂)).action
  intro u v
  rw [delayStarGenerator_inner]
  simp only [fieldDelayColumns]
  ring

/-- The original piece quartic compressed on both sides preserves the split
field families. -/
theorem fieldDelayQuartic (p : Packets x) (A : CollisionData) (d : Design c M) (ϑ : Cutoff)
    (n : ℕ) (a : ℤ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (Pna x d (2+n) a * delayPieceQuartic p A d (2+n) a * Pna x d (2+n) a) := by
  apply (fieldForm_delayQuartic p A d ϑ n a false false out).action
  intro u v
  exact (delayActiveCutQuartic_piece p A d n a u v).symm

end QG.Scalar.Scattering
