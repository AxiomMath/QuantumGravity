import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseAtoms
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialSecondAtoms

/-! One physical assembly with the coarse and second-block coefficients
chosen on the same shell data and actual coarse rows. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral QG.Canonical
open scoped Topology

namespace QG.Scalar.Scattering

open QG.Scalar.Binding
open BoundedBlockSpectrum (boundedSpectrum)
open private coarseFreeEnergy_selfAdjoint coarseTrialEnergy_selfAdjoint from
  QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private coarseFreeEnergy_commutes_of_events energyCut_commutes_spatial from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialJointCommutation
open private active_commutes_charge from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveDecision
open private shellRowBoundary shellCompression_active shellCompression_spatial from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellAssembly

variable {c : Constants} (x : Realized c)
variable {W : RadialDelay.Windows} {a : ℝ} {m : ℕ} (A : CellRegion.Data x W a m)
variable {r ζ : ℝ} {C : ℕ → Op x.H} (S : TrialShellBounds x.F.energy C r ζ)

set_option maxHeartbeats 1200000 in
/-- The physical shell assembly with both perturbations chosen on the same
operators occurring in the result. Each first coefficient meets the
rounding tails and excludes an atom at its coarse decision. Each second
coefficient excludes every positive coarse and supplied fine boundary on its
actual row before clipping. The joint spectrum supplies the physical
fine-reserve theorem through its exact spatial and inactive laws. -/
theorem exists_shellRoundedTrialSpectrum_noPhysicalAtoms (d cell : ℕ → ℝ)
    (hd : ∀ i, 16 ≤ d i) (hcell : ∀ j, 0 < cell j)
    (hSep : ∀ i, 2 * d i ≤ d (i+1) / 2) (hLim : Tendsto d atTop atTop)
    (hζ : ζ ≤ 1/200)
    (hCA : ∀ j, Commute (C j) A.active)
    (hCP : ∀ j B, MeasurableSet B → Commute (C j) (x.F.charge.P (Prod.snd ⁻¹' B))) :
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
          (R (some i)).P (coarseRowTrialCharge d i ⁻¹' B) (D.coordinates (A.active v) (some i))) := by
  intro hd₀ C₀
  have hFirst (i : ℕ) := exists_coarseShellTrial_roundingCoefficient x S (hd i) hζ
  choose s₀ hs₀ hCost₀ hAtom₀ hTails using hFirst
  obtain ⟨D, hFixed, hRows, hSupport, hRowA, hRowP⟩ :=
    exists_roundedPhysicalCoarseRows x A d hd₀ hSep hLim C₀ s₀
      (fun _ => S.compression_selfAdjoint _) (fun i => shellCompression_active x A S hCA (32*d i))
      (fun i => shellCompression_spatial x S hCP (32*d i)) hTails
  let boundaries : ℕ ⊕ ℕ → ℝ := Sum.elim d cell
  have hBoundaries (j : ℕ ⊕ ℕ) : 0 < boundaries j := by
    cases j with
    | inl i => exact hd₀ i
    | inr i => exact hcell i
  have hSecond (i : ℕ) := exists_shellSecondRow_noAtoms x S D i (hd₀ i) (hSupport i) boundaries hBoundaries
  choose s₁ hs₁ hCost₁ hAtom₁ using hSecond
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
  refine ⟨s₀, s₁, D, J, R, hFixed, hRows, hSupport, fun i => ⟨hs₀ i, hCost₀ i, hAtom₀ i⟩,
    ?_, hEnergy, hSpatial, hActive, hOutside, hCut⟩
  intro i
  refine ⟨hs₁ i, hCost₁ i, fun j => ⟨?_, ?_⟩⟩
  · rw [hEnergy (some i) _ (measurableSet_singleton _)]
    exact hAtom₁ i (Sum.inl j)
  · rw [hEnergy (some i) _ (measurableSet_singleton _)]
    exact hAtom₁ i (Sum.inr j)

end QG.Scalar.Scattering
