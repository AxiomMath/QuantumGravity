import QG.Scalar.Scattering.UpperClock.TrialRows.FittedCartesianSymmetryDilation
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockMomentum
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegBose
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpinKernelAverage

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set QG.ScalarModel QG.Recognition QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
namespace FittedCartesianSymmetry

open QG.Scalar.Binding
open Canonical.CellFrame (atSpatial)
open private ae_trialAnnularAppend trialAnnularInput_ae_all
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularFockInput
open private spectatorChart spectatorChart_preserving annularSpectator_restrict
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier
open private changedLegAppend changedLegAppend_preserving changedLegChart changedLegChart_preserving
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegCarrier
open private spectatorIncoming_preserving spectatorOutgoing spectatorOutgoing_preserving
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorRow
open private trialAnnularChangedLegMap compressRow
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegRow
open private trialCartesianAnnularRow trialUnchangedEnergy_measurable
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries

abbrev Spectator (s d : ℕ) := ((Shell d × Spins d) × Shell s) × Spins s

abbrev spectatorMeasure (V : Set Space3) (s d : ℕ) : Measure (Spectator s d) :=
  trialChangedLegSpectators (trialAnnularSpectators V d) s

def shellTuple {s d j : ℕ} (z : Spectator s d × Shell j) : Shell (s+j+d) :=
  Fin.append (Fin.append z.1.1.2 z.2) z.1.1.1.1

def spinTuple {s d j : ℕ} (z : Spectator s d) (e : Spins j) : Spins (s+j+d) :=
  Fin.append (Fin.append z.2 e) z.1.1.2

def inputWave {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) (V : Set Space3)
    {s d j : ℕ} (v : H.E) (z : Spectator s d × Shell j) (e : Spins j) : ℂ :=
  if Fin.append z.1.1.2 z.2 ∈ trialLegSet V (s+j) then
    (Real.sqrt ((s+j+d).choose (s+j) : ℝ) : ℂ) * F.wave (s+j+d) v (shellTuple z) (spinTuple z.1 e)
  else 0

private theorem annularInput_ae {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {V : Set Space3} (hV : MeasurableSet V) (p d : ℕ) (v : H.E) :
    ∀ᵐ z ∂(trialAnnularSpectators V d).prod (volume : Measure (Shell p)), ∀ e,
      trialAnnularCarrier hV p d (trialAnnularFockLabelledInput F hV p d v) z e =
        if z.2 ∈ trialLegSet V p then
          (Real.sqrt ((p+d).choose p : ℝ) : ℂ) *
            F.wave (p+d) v (Fin.append z.2 z.1.1) (Fin.append e z.1.2) else 0 := by
  let u := trialAnnularFockLabelledInput F hV p d v
  have hA : MeasurableSet (Prod.snd ⁻¹' trialLegSet V p : Set ((Shell d × Spins d) × Shell p)) :=
    measurable_snd (trialLegSet_measurable hV p)
  have hp := (quasiMeasurePreserving_fst (ν := (count : Measure (Spins d)))).comp
      (spectatorChart_preserving V p d).quasiMeasurePreserving
  have h := hp.ae (trialAnnularInput_ae_all (V := V) F p d v)
  rw [← annularSpectator_restrict V p d] at h
  filter_upwards [trialAnnularCarrier_ae_eq hV p d u, (ae_restrict_iff' hA).mp h] with z hz hu e
  rw [hz e]
  by_cases he : z.2 ∈ trialLegSet V p
  · rw [indicator_of_mem (show z ∈ Prod.snd ⁻¹' trialLegSet V p from he), ite_eq_left he]
    exact hu he (e,z.1.2)
  · rw [indicator_of_notMem (show z ∉ Prod.snd ⁻¹' trialLegSet V p from he), ite_eq_right he]

private theorem changedLegPull_ae {V : Set Space3} (s d j : ℕ)
    {P : (Shell d × Spins d) × Shell (s+j) → Prop}
    (h : ∀ᵐ z ∂(trialAnnularSpectators V d).prod volume, P z) :
    ∀ᵐ z : Spectator s d × Shell j ∂(spectatorMeasure V s d).prod volume,
      P (z.1.1.1, Fin.append z.1.1.2 z.2) := by
  let τ := trialAnnularSpectators V d
  have ha := (changedLegAppend_preserving τ s j).quasiMeasurePreserving
  have hb := (changedLegChart_preserving τ s j).quasiMeasurePreserving
  have hfst := quasiMeasurePreserving_fst
    (μ := τ.prod ((volume : Measure (Shell s)).prod (volume : Measure (Shell j))))
    (ν := (count : Measure (Spins s)))
  have he := (ha.comp (hfst.comp hb)).ae h
  filter_upwards [he] with z hz
  change P (z.1.1.1, trialAnnularAppend s j (z.1.1.2,z.2)) at hz
  simpa only [trialAnnularAppend_apply] using hz

theorem changedLegInput_ae {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {V : Set Space3} (hV : MeasurableSet V) (s d j : ℕ) (v : H.E) :
    ∀ᵐ z ∂(spectatorMeasure V s d).prod (volume : Measure (Shell j)), ∀ e,
      trialAnnularFockChangedLegInput F hV s d j v z e = inputWave F V v z e := by
  let u := trialAnnularCarrier hV (s+j) d (trialAnnularFockLabelledInput F hV (s+j) d v)
  filter_upwards [trialChangedLegCarrier_ae_eq (trialAnnularSpectators V d) s j u,
    changedLegPull_ae s d j (annularInput_ae F hV (s+j) d v)] with z hz hu e
  change trialChangedLegCarrier (trialAnnularSpectators V d) s j u z e = _
  rw [hz e]
  exact hu (Fin.append z.1.2 e)

theorem shellTuple_pull_ae {V : Set Space3} (hV : MeasurableSet V) (s d j : ℕ)
    {P : Shell (s+j+d) → Prop} (h : ∀ᵐ k ∂volume, P k) :
    ∀ᵐ z : Spectator s d × Shell j ∂(spectatorMeasure V s d).prod volume,
      Fin.append z.1.1.2 z.2 ∈ trialLegSet V (s+j) → P (shellTuple z) := by
  let p := s+j
  have hA : MeasurableSet (Prod.snd ⁻¹' trialLegSet V p : Set ((Shell d × Spins d) × Shell p)) :=
    measurable_snd (trialLegSet_measurable hV p)
  have hp := (quasiMeasurePreserving_fst (ν := (count : Measure (Spins d)))).comp
      (spectatorChart_preserving V p d).quasiMeasurePreserving
  have he := hp.ae (ae_trialAnnularAppend hV p d h)
  rw [← annularSpectator_restrict V p d] at he
  exact changedLegPull_ae s d j ((ae_restrict_iff' hA).mp he)

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
variable {m n : ℕ} {R C : ℝ}
variable {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
variable (hR : 0 ≤ R) (hmK : ∀ a b, Measurable (K a b)) (hC : ∀ a b z, ‖K a b z‖ ≤ C)
variable (hK : ∀ a b {z}, K a b z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

abbrev totalRow (s d : ℕ) :=
  spatialTrialActiveSpinRow c (spectatorMeasure V s d) (trialUnchangedEnergy_measurable s d) hR hmK hC hK 0

theorem cartesianSlice_eq (s d : ℕ) (r : ℝ) :
    trialAnnularFockSlice x.F hV (m+2) (n+2) s d r
      (trialCartesianAnnularRow hV c hR hmK hC hK 0 s d) =
      (trialDividedLadderFactor r (m+2) (n+2) s : ℂ) •
        (trialAnnularFockChangedLegInput x.F hV s d (m+2)).adjoint.comp
          ((totalRow (c := c) (V := V) hR hmK hC hK s d).comp
            (trialAnnularFockChangedLegInput x.F hV s d (n+2))) := by
  simp only [trialAnnularFockSlice, trialCartesianAnnularRow, trialAnnularChangedLegRow,
    compressRow, trialAnnularFockChangedLegInput, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_assoc]

end FittedCartesianSymmetry
end QG.Scalar.Scattering
