import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveSpinRelabel
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrierAction
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularLabelledBose
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegRow

/-! The normalized physical count inputs are fixed by changed-slot Bose permutations. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set

namespace QG.Scalar.Scattering
open ScalarModel
open private spinMomentumPerm spinMomentumPerm_preserving from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairRelabel
open private spectatorChart spectatorChart_preserving annularSpectator_restrict
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier
open private trialBlockPerm trialBlockPerm_append from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularExtension
open private changedLegAppend changedLegAppend_preserving changedLegChart changedLegChart_preserving
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegCarrier
open private trialAnnularChangedLegMap from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegRow

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) {V : Set Space3} (hV : MeasurableSet V)

private theorem trialAnnularFockCarrier_bose (p q : ℕ) (σ : Equiv.Perm (Fin p)) (v : H.E) :
    ∀ᵐ z ∂(trialAnnularSpectators V q).prod (volume : Measure (Shell p)), ∀ i : Spins p,
      trialAnnularCarrier hV p q (trialAnnularFockLabelledInput F hV p q v)
        (z.1,trialShellPerm σ z.2) (i ∘ σ) =
      trialAnnularCarrier hV p q (trialAnnularFockLabelledInput F hV p q v) z i := by
  let ν := (trialAnnularSpectators V q).prod (volume : Measure (Shell p))
  let D : Set ((Shell q × Spins q) × Shell p) := Prod.snd ⁻¹' trialLegSet V p
  let u := trialAnnularFockLabelledInput F hV p q v
  let e := spinMomentumPerm (S := Shell q × Spins q) σ
  have he := spinMomentumPerm_preserving (trialAnnularSpectators V q) σ
  have hD : MeasurableSet D := measurable_snd (trialLegSet_measurable hV p)
  have hchart := (quasiMeasurePreserving_fst (ν := (count : Measure (Spins q)))).comp
    (spectatorChart_preserving V p q).quasiMeasurePreserving
  have hBose : ∀ᵐ z ∂ν.restrict D, ∀ i : Spins p,
      u (z.2 ∘ σ,z.1.1) (i ∘ σ,z.1.2) = u (z.2,z.1.1) (i,z.1.2) := by
    rw [show ν.restrict D = (trialAnnularSpectators V q).prod
      (volume.restrict (trialLegSet V p)) from annularSpectator_restrict V p q]
    filter_upwards [hchart.ae (trialAnnularFockLabelledInput_bose F hV p q σ v)] with z hz i
    exact hz (i,z.1.2)
  have hσ (k : Shell p) : trialShellPerm σ k = k ∘ σ := funext (trialShellPerm_apply σ k)
  have hDσ (z : (Shell q × Spins q) × Shell p) : e z ∈ D ↔ z ∈ D := by
    change trialShellPerm σ z.2 ∈ trialLegSet V p ↔ z.2 ∈ trialLegSet V p
    rw [hσ]
    exact trialLegSet_perm_iff σ z.2
  have hu := trialAnnularCarrier_ae_eq hV p q u
  filter_upwards [hu, he.quasiMeasurePreserving.ae hu, (ae_restrict_iff' hD).mp hBose]
    with z hz hz' hb i
  change trialAnnularCarrier hV p q u (e z) (i ∘ σ) = trialAnnularCarrier hV p q u z i
  rw [hz' (i ∘ σ), hz i]
  by_cases h : z ∈ D
  · rw [indicator_of_mem ((hDσ z).mpr h), indicator_of_mem h]
    change u (trialShellPerm σ z.2,z.1.1) (i ∘ σ,z.1.2) = _
    rw [hσ]
    exact hb h i
  · rw [indicator_of_notMem (fun h' => h ((hDσ z).mp h')), indicator_of_notMem h]

local notation "τ[" s "," d "]" => trialChangedLegSpectators (trialAnnularSpectators V d) s

/-- The input of the measured Cartesian row at a physical count pair. -/
def trialAnnularFockChangedLegInput (s d j : ℕ) : H.E →L[ℂ] TrialActiveSpinL2 τ[s,d] j :=
  (trialAnnularChangedLegMap s d hV j).comp (trialAnnularFockLabelledInput F hV (s+j) d)

/-- Paired Bose invariance on the images of the physical restrictions. -/
def TrialAnnularFockChangedLegBose (s d j : ℕ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin j)) (u : H.E),
    trialActiveSpinPerm τ[s,d] σ (trialSpinSlotPerm σ) (trialAnnularFockChangedLegInput F hV s d j u) =
      trialAnnularFockChangedLegInput F hV s d j u

/-- The changed-leg carrier retains the original Bose symmetry on every
physical count, with the unchanged active and inactive labels fixed. -/
theorem trialAnnularFockChangedLeg_bose (s d j : ℕ) : TrialAnnularFockChangedLegBose F hV s d j := by
  intro σ u
  let ν := trialAnnularSpectators V d
  let v := trialAnnularCarrier hV (s+j) d (trialAnnularFockLabelledInput F hV (s+j) d u)
  let w := trialChangedLegCarrier ν s j v
  let ζ := trialBlockPerm (Equiv.refl (Fin s)) σ
  let e := spinMomentumPerm (S := ((Shell d × Spins d) × Shell s) × Spins s) σ
  let a := changedLegAppend (S := Shell d × Spins d) s j
  let b := changedLegChart (S := Shell d × Spins d) s j
  have he := spinMomentumPerm_preserving τ[s,d] σ
  have ha := changedLegAppend_preserving ν s j
  have hb := changedLegChart_preserving ν s j
  have hp := ha.quasiMeasurePreserving.comp
    ((quasiMeasurePreserving_fst (ν := (count : Measure (Spins s)))).comp hb.quasiMeasurePreserving)
  have hB := hp.ae (trialAnnularFockCarrier_bose F hV (s+j) d ζ u)
  have hw := trialChangedLegCarrier_ae_eq ν s j v
  have hLift {X : Type} (x : Fin s → X) (y : Fin j → X) :
      Fin.append x y ∘ ζ = Fin.append x (y ∘ σ) := by
    simpa only [ζ, Function.comp_def, Equiv.refl_apply] using trialBlockPerm_append (Equiv.refl (Fin s)) σ x y
  have hσ (k : Shell j) : trialShellPerm σ k = k ∘ σ := funext (trialShellPerm_apply σ k)
  change trialActiveSpinPerm τ[s,d] σ (trialSpinSlotPerm σ) w = w
  apply Lp.ext
  filter_upwards [trialActiveSpinPerm_ae τ[s,d] σ (trialSpinSlotPerm σ) w,
    hw, he.quasiMeasurePreserving.ae hw, hB] with z hz hwz hwe hBz
  ext i
  rw [hz i]
  change w (e z) (i ∘ σ) = w z i
  rw [hwe (i ∘ σ), hwz i]
  have hx := hBz (Fin.append z.1.2 i)
  have hAppend : (⇑a ∘ Prod.fst ∘ ⇑b) z = (z.1.1.1, Fin.append z.1.1.2 z.2) := by
    change (z.1.1.1,trialAnnularAppend s j (z.1.1.2,z.2)) = _
    rw [trialAnnularAppend_apply]
  rw [hAppend, show trialShellPerm ζ (Fin.append z.1.1.2 z.2) =
    Fin.append z.1.1.2 z.2 ∘ ζ from funext (trialShellPerm_apply ζ _)] at hx
  change v (z.1.1.1, (Fin.append z.1.1.2 z.2) ∘ ζ) ((Fin.append z.1.2 i) ∘ ζ) =
    v (z.1.1.1, Fin.append z.1.1.2 z.2) (Fin.append z.1.2 i) at hx
  rw [hLift, hLift] at hx
  change v (z.1.1.1, Fin.append z.1.1.2 (trialShellPerm σ z.2)) (Fin.append z.1.2 (i ∘ σ)) = _
  rw [hσ]
  exact hx

end QG.Scalar.Scattering
