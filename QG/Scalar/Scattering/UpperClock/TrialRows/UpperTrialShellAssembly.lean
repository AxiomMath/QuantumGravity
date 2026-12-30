import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarsePartition
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialSecondBlock
import QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseShellTrial

/-! The shell interaction supplies both of the bounded physical columns
on each rounded coarse row. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral QG.Canonical
open scoped Topology

namespace QG.Scalar.Scattering

open QG.Scalar.Binding
open BoundedBlockSpectrum (boundedSpectrum)
open private coarseFreeEnergy_selfAdjoint from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private coarseFreeEnergy_commutes_of_events energyCut_commutes_spatial from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialJointCommutation
open private active_commutes_charge from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveDecision

variable {c : Constants} (x : Realized c)
variable {W : RadialDelay.Windows} {a : ℝ} {m : ℕ} (A : CellRegion.Data x W a m)
variable {r ζ : ℝ} {C : ℕ → Op x.H} (S : TrialShellBounds x.F.energy C r ζ)

/-- On the whole two-sided shell input region, the bounded free energy and
interaction agree with their physical graphs. The interaction equality
includes the output outside the input row. -/
theorem shellSecondTrialColumns {d : ℝ} (hd : 0 < d) (v : x.H.E)
    (hv : x.F.energy.P (Iio (2*d)) v = v) :
    ∃ hE : Graph x.F.energy.operator v (coarseFreeEnergy x d v),
      S.compression (32*d) v = S.interaction ⟨v, hE.choose⟩ := by
  have hCut (L : ℝ) (hL : 2*d ≤ L) : x.F.energy.P (Iic L) v = v := by
    have hSub : Iio (2*d) ⊆ Iic L := fun _ he => he.le.trans hL
    have hAbsorb : x.F.energy.P (Iic L) * x.F.energy.P (Iio (2*d)) = x.F.energy.P (Iio (2*d)) := by
      rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iio, inter_eq_right.mpr hSub]
    simpa only [mul_apply_eq_comp, hv] using DFunLike.congr_fun hAbsorb v
  have hE := coarseFreeEnergy_graph x hd v
  rw [hCut (32*d) (by linarith)] at hE
  exact ⟨hE, S.compression_eq_interaction (ℓ := 2*d) (by linarith) (by linarith)
    ⟨v, hE.choose⟩ (hCut (2*d) le_rfl)⟩

private def shellRowBoundary (d : ℕ → ℝ) (i : Option ℕ) : ℝ := d (i.getD 0)

/-- Bounded second operator of the shell trial. The complementary row
has zero carrier when the coarse cuts exhaust the Hilbert space. -/
def shellSecondTrialRow (D : FixedRowHilbertSum x.H) (d : ℕ → ℝ) (hd : ∀ i, 0 < d i)
    (s : ℕ → ℝ) (i : Option ℕ) : Op (D.block i) :=
  secondTrialRowOperator D i (coarseFreeEnergy x (shellRowBoundary d i))
    (S.compression (32 * shellRowBoundary d i))
    (coarseFreeEnergy_selfAdjoint x (hd _)) (S.compression_selfAdjoint _) (s (i.getD 0))

theorem shellSecondTrialRow_selfAdjoint (D : FixedRowHilbertSum x.H) (d : ℕ → ℝ) (hd : ∀ i, 0 < d i)
    (s : ℕ → ℝ) (i : Option ℕ) : IsSelfAdjoint (shellSecondTrialRow x S D d hd s i) :=
  secondTrialRowOperator_selfAdjoint D i _ _ _ _ _

private theorem shellCompression_active (hCA : ∀ j, Commute (C j) A.active) (L : ℝ) :
    Commute (S.compression L) A.active := by
  apply S.compression_commutes L _ hCA
  rw [x.F.totalEnergy _ measurableSet_Iic]
  exact (active_commutes_charge x A (measurable_fst measurableSet_Iic)).symm

private theorem shellCompression_spatial
    (hCP : ∀ j B, MeasurableSet B → Commute (C j) (x.F.charge.P (Prod.snd ⁻¹' B))) (L : ℝ)
    (B : Set Space3) (hB : MeasurableSet B) :
    Commute (S.compression L) (x.F.charge.P (Prod.snd ⁻¹' B)) :=
  S.compression_commutes L (energyCut_commutes_spatial x measurableSet_Iic hB) (fun i => hCP i B hB)

/-- Conditional physical shell assembly. The supplied coarse tails yield the
actual orthogonal rows, and shell support makes the second bounded column
equal to the full physical interaction on every such row. The coefficients
of the two spectral perturbations are supplied by the caller. -/
theorem exists_shellRoundedTrialSpectrum (d : ℕ → ℝ) (hd : ∀ i, 0 < d i)
    (hSep : ∀ i, 2 * d i ≤ d (i+1) / 2) (hLim : Tendsto d atTop atTop)
    (s₀ s₁ : ℕ → ℝ)
    (hCA : ∀ j, Commute (C j) A.active)
    (hCP : ∀ j B, MeasurableSet B → Commute (C j) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hTails : ∀ i,
      let P := coarseTrialJointCut x (hd i) (S.compression_selfAdjoint (32*d i)) (s₀ i)
      ‖(1 - P) * x.F.energy.P (Iio (d i / 2))‖ + ‖P * x.F.energy.P (Ici (2 * d i))‖ < 1 / 32) :
    ∃ D : FixedRowHilbertSum x.H, ∃ J : Spectral x.H Four,
      ∃ R : ∀ i : Option ℕ, Spectral (D.block i) Four,
      D.fixed = 1 ∧ D.row = coarseTrialRow (fun i =>
        coarseRoundedTrialCut x (hd i) (S.compression_selfAdjoint (32*d i)) (s₀ i)) ∧
      (∀ i (v : (D.block (some i)).E),
        ∃ hE : Graph x.F.energy.operator v.val (coarseFreeEnergy x (d i) v.val),
          S.compression (32 * d i) v.val = S.interaction ⟨v.val, hE.choose⟩) ∧
      (∀ B : Set Space3, MeasurableSet B →
        J.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B)) ∧
      (∀ B, MeasurableSet B → Commute A.active (J.P B)) ∧
      (∀ B, MeasurableSet B →
        J.P B * (1 - A.active) = x.F.charge.P B * (1 - A.active)) ∧
      (∀ i U, MeasurableSet U → (R i).P (Prod.fst ⁻¹' U) =
        (boundedSpectrum (shellSecondTrialRow x S D d hd s₁ i)
          (shellSecondTrialRow_selfAdjoint x S D d hd s₁ i)).P U) ∧
      (∀ i : ℕ, ∀ B, MeasurableSet B → ∀ v,
        D.coordinates (J.P B (A.active v)) (some i) =
          (R (some i)).P (coarseRowTrialCharge d i ⁻¹' B) (D.coordinates (A.active v) (some i))) := by
  obtain ⟨D, hFixed, hRows, hSupport, hRowA, hRowP⟩ := exists_roundedPhysicalCoarseRows x A d hd hSep hLim
    (fun i => S.compression (32*d i)) s₀ (fun i => S.compression_selfAdjoint _)
    (fun i => shellCompression_active x A S hCA (32*d i))
    (fun i => shellCompression_spatial x S hCP (32*d i)) hTails
  have hEA (i : Option ℕ) : Commute (coarseFreeEnergy x (shellRowBoundary d i)) A.active := by
    apply coarseFreeEnergy_commutes_of_events x (hd _)
    intro B hB
    rw [x.F.totalEnergy B hB]
    exact active_commutes_charge x A (measurable_fst hB)
  have hEP (i : Option ℕ) (B : Set Space3) (hB : MeasurableSet B) :
      Commute (coarseFreeEnergy x (shellRowBoundary d i)) (x.F.charge.P (Prod.snd ⁻¹' B)) := by
    apply coarseFreeEnergy_commutes_of_events x (hd _)
    intro U hU
    exact (energyCut_commutes_spatial x hU hB).symm
  obtain ⟨J, R, hSpatial, hActive, hOutside, hEnergy, _, hCut⟩ :=
    exists_secondRoundedTrialSpectrum x A D d (fun i => coarseFreeEnergy x (shellRowBoundary d i))
      (fun i => S.compression (32 * shellRowBoundary d i)) (fun i => s₁ (i.getD 0))
      (fun i => coarseFreeEnergy_selfAdjoint x (hd (i.getD 0))) (fun _ => S.compression_selfAdjoint _)
      hRowA hRowP hEA (fun i => shellCompression_active x A S hCA (32 * shellRowBoundary d i))
      hEP (fun i => shellCompression_spatial x S hCP (32 * shellRowBoundary d i))
  refine ⟨D, J, R, hFixed, hRows, ?_, hSpatial, hActive, hOutside, hEnergy, hCut⟩
  intro i v
  obtain ⟨u, hu⟩ := v.property
  apply shellSecondTrialColumns x S (hd i) v.val
  rw [← hu]
  exact DFunLike.congr_fun (hSupport i) u

end QG.Scalar.Scattering
