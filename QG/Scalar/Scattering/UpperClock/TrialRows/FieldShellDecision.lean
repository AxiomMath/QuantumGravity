import QG.Scalar.Scattering.UpperClock.TrialRows.FieldRoundedDecision
import QG.Scalar.Scattering.UpperClock.TrialRows.FieldSecondDecision
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalAssembly

/-! The physical shell assembly with both field actions on the actual rounded rows. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral QG.Canonical
open scoped Topology

namespace QG.Scalar.Scattering

open QG.Scalar.Binding
open BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_operator)
open private coarseFreeEnergy_selfAdjoint coarseTrialEnergy_selfAdjoint from
  QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private coarseFreeEnergy_commutes_of_events energyCut_commutes_spatial from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialJointCommutation
open private active_commutes_charge from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveDecision
open private shellRowBoundary shellCompression_active shellCompression_spatial from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellAssembly

set_option autoImplicit false

/-- Zero ambient point projection excludes the same point on a reducing row. -/
private theorem secondTrialRow_point_eq_zero {H : Hilbert} (D : FixedRowHilbertSum H) (i : ℕ)
    (E C : Op H) (hE : IsSelfAdjoint E) (hC : IsSelfAdjoint C) (s b : ℝ)
    (hAtom : (boundedSpectrum (secondTrialBlock (D.row i) E C s)
      (secondTrialBlock_selfAdjoint (D.rowProjection i) hE hC s)).P {b} = 0) :
    (boundedSpectrum (secondTrialRowOperator D (some i) E C hE hC s)
      (secondTrialRowOperator_selfAdjoint D (some i) E C hE hC s)).P {b} = 0 := by
  apply boundedSpectrum_point_eq_zero_of_noEigen
  intro v hv
  have hAmbient : secondTrialBlock (D.row i) E C s v.val = (b : ℂ) • v.val :=
    congrArg Subtype.val hv
  let T := secondTrialBlock (D.row i) E C s
  let R := boundedSpectrum T (secondTrialBlock_selfAdjoint (D.rowProjection i) hE hC s)
  have hGraph : Graph R.operator v.val (b • v.val) := by
    change Graph (boundedSpectrum T _).operator v.val (b • v.val)
    rw [boundedSpectrum_operator, everywhereGraph]
    exact hAmbient
  have hFixed := (eigenProjection R b v.val).mp hGraph
  change R.P {b} = 0 at hAtom
  rw [hAtom, zero_apply] at hFixed
  exact Subtype.ext hFixed.symm

variable {c : Constants} (x : Realized c)
variable {W : RadialDelay.Windows} {a : ℝ} {m : ℕ} (A : CellRegion.Data x W a m)
variable {r ζ : ℝ} {C : ℕ → Op x.H} (S : TrialShellBounds x.F.energy C r ζ)

set_option maxHeartbeats 1200000 in
/-- The coarse and second coefficients are chosen on the same physical rows
and both signed field closures. The physical joint resolution retains its
energy, spatial, inactive and row-coordinate laws. -/
theorem exists_fieldShellDecision (d cell : ℕ → ℝ)
    (hd : ∀ i, 16 ≤ d i) (hcell : ∀ j, 0 < cell j)
    (hSep : ∀ i, 2 * d i ≤ d (i+1) / 2) (hLim : Tendsto d atTop atTop)
    (hζ : ζ ≤ 1/200)
    (hCA : ∀ j, Commute (C j) A.active)
    (hCP : ∀ j B, MeasurableSet B → Commute (C j) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hCact : ∀ i out, FieldAction out (fieldFamilies x) (fieldFamilies x)
      (S.compression (32*d i))) :
    let hd₀ : ∀ i, 0 < d i := fun i => by linarith [hd i]
    let C₀ i := S.compression (32*d i)
    ∃ (s₀ s₁ : ℕ → ℝ) (D : FixedRowHilbertSum x.H) (J : Spectral x.H Four)
        (R : ∀ i : Option ℕ, Spectral (D.block i) Four),
      D.fixed = 1 ∧
      D.row = coarseTrialRow (fun i => coarseRoundedTrialCut x (hd₀ i) (S.compression_selfAdjoint (32*d i)) (s₀ i)) ∧
      (∀ i, x.F.energy.P (Iio (2 * d i)) * D.row i = D.row i) ∧
      (∀ i, 0 < s₀ i ∧ ‖(s₀ i : ℂ) • (C₀ i * C₀ i)‖ ≤ Real.exp (-d i) ∧
        (boundedSpectrum (coarseTrialEnergy x (d i) (C₀ i) (s₀ i))
          (coarseTrialEnergy_selfAdjoint x (hd₀ i) (S.compression_selfAdjoint (32*d i)) (s₀ i))).P {d i} = 0) ∧
      (∀ i, 0 < s₁ i ∧
        ‖(s₁ i : ℂ) • secondTrialGram (D.row i) (coarseFreeEnergy x (d i)) (C₀ i)‖ ≤ Real.exp (-d i) ∧
        ∀ j, (R (some i)).P (Prod.fst ⁻¹' {d j}) = 0 ∧
          (R (some i)).P (Prod.fst ⁻¹' {cell j}) = 0) ∧
      (∀ i U, MeasurableSet U → (R i).P (Prod.fst ⁻¹' U) =
        (boundedSpectrum (shellSecondTrialRow x S D d hd₀ s₁ i)
          (shellSecondTrialRow_selfAdjoint x S D d hd₀ s₁ i)).P U) ∧
      (∀ B : Set Space3, MeasurableSet B →
        J.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B)) ∧
      (∀ B, MeasurableSet B → Commute A.active (J.P B)) ∧
      (∀ B, MeasurableSet B →
        J.P B * (1 - A.active) = x.F.charge.P B * (1 - A.active)) ∧
      (∀ i : ℕ, ∀ B, MeasurableSet B → ∀ v,
        D.coordinates (J.P B (A.active v)) (some i) =
          (R (some i)).P (coarseRowTrialCharge d i ⁻¹' B) (D.coordinates (A.active v) (some i))) ∧
      (∀ i out, FieldAction out (fieldFamilies x) (fieldFamilies x) (D.row i)) ∧
      (∀ i p, p ∈ range cell ∪ range d → ∀ out,
        FieldAction out (fieldFamilies x) (fieldFamilies x)
          ((boundedSpectrum (secondTrialBlock (D.row i) (coarseFreeEnergy x (d i)) (C₀ i) (s₁ i))
            (secondTrialBlock_selfAdjoint (D.rowProjection i) (coarseFreeEnergy_selfAdjoint x (hd₀ i))
              (S.compression_selfAdjoint (32*d i)) (s₁ i))).P (Iio p))) := by
  intro hd₀ C₀
  have hCoarseSpatial (i : ℕ) : Commute (C₀ i) (coarseSpatialCut x (d i)) :=
    shellCompression_spatial x S hCP (32*d i) _ (measurableSet_lt continuous_norm.measurable measurable_const)
  obtain ⟨s₀, hFirst, hRounded⟩ := exists_fieldRoundedShellRows x S d hd₀ hCoarseSpatial hCact
  have hTails (i : ℕ) := coarseShellTrial_roundingTail_exp x S (hd i) (s₀ i) hζ (hFirst i).2.1
  obtain ⟨D, hFixed, hRows, hSupport, hRowA, hRowP⟩ :=
    exists_roundedPhysicalCoarseRows x A d hd₀ hSep hLim C₀ s₀
      (fun _ => S.compression_selfAdjoint _) (fun i => shellCompression_active x A S hCA (32*d i))
      (fun i => shellCompression_spatial x S hCP (32*d i)) hTails
  let boundaries : ℕ ⊕ ℕ → ℝ := Sum.elim d cell
  have hBoundaries (j : ℕ ⊕ ℕ) : 0 < boundaries j := by
    cases j with
    | inl i => exact hd₀ i
    | inr i => exact hcell i
  have hRowAct (i : ℕ) (out : Bool) :
      FieldAction out (fieldFamilies x) (fieldFamilies x) (D.row i) := by
    rw [hRows]
    exact hRounded i out
  choose s₁ hs₁ hCost₁ hSecond using fun i =>
    exists_fieldSecondDecision x (D.rowProjection i) (S.compression_selfAdjoint (32*d i))
      (hd₀ i) (hSupport i) (hRowAct i) (hCact i) boundaries hBoundaries
  let E (i : Option ℕ) := coarseFreeEnergy x (shellRowBoundary d i)
  let K (i : Option ℕ) := S.compression (32 * shellRowBoundary d i)
  have hEA (i : Option ℕ) : Commute (E i) A.active := by
    apply coarseFreeEnergy_commutes_of_events x (hd₀ _)
    intro B hB
    rw [x.F.totalEnergy B hB]
    exact active_commutes_charge x A (measurable_fst hB)
  have hEP (i : Option ℕ) (B : Set Space3) (hB : MeasurableSet B) :
      Commute (E i) (x.F.charge.P (Prod.snd ⁻¹' B)) := by
    apply coarseFreeEnergy_commutes_of_events x (hd₀ _)
    intro U hU
    exact (energyCut_commutes_spatial x hU hB).symm
  obtain ⟨J, R, hSpatial, hActive, hOutside, hEnergy, _, hCut⟩ :=
    exists_secondRoundedTrialSpectrum x A D d E K (fun i => s₁ (i.getD 0))
      (fun i => coarseFreeEnergy_selfAdjoint x (hd₀ (i.getD 0))) (fun _ => S.compression_selfAdjoint _)
      hRowA hRowP hEA (fun i => shellCompression_active x A S hCA (32 * shellRowBoundary d i))
      hEP (fun i => shellCompression_spatial x S hCP (32 * shellRowBoundary d i))
  refine ⟨s₀, s₁, D, J, R, hFixed, hRows, hSupport, hFirst, ?_,
    hEnergy, hSpatial, hActive, hOutside, hCut, hRowAct, ?_⟩
  · intro i
    refine ⟨hs₁ i, hCost₁ i, fun j => ⟨?_, ?_⟩⟩
    · rw [hEnergy (some i) _ (measurableSet_singleton _)]
      exact secondTrialRow_point_eq_zero D i _ _ _ _ _ _ (hSecond i (Sum.inl j)).1
    · rw [hEnergy (some i) _ (measurableSet_singleton _)]
      exact secondTrialRow_point_eq_zero D i _ _ _ _ _ _ (hSecond i (Sum.inr j)).1
  · intro i p hp out
    rcases hp with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact (hSecond i (Sum.inr j)).2 out
    · exact (hSecond i (Sum.inl j)).2 out

end QG.Scalar.Scattering
