import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrierAction
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularLabelledFree
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegCarrier

/-! The spectator reindexing preserves the full incoming free phase. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set QG.Recognition

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private spectatorChart spectatorChart_preserving annularSpectator_restrict
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier
open private changedLegAppend changedLegAppend_preserving changedLegChart changedLegChart_preserving
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegCarrier

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)

private theorem trialAnnularCartesianInput_free (p q : ℕ) (t : ℝ) (v : x.H.E) :
    ∀ᵐ z ∂(trialAnnularSpectators V q).prod (volume : Measure (Shell p)), ∀ d,
      trialAnnularCarrier hV p q (trialAnnularFockLabelledInput x.F hV p q (x.F.free t v)) z d =
        forward c.hbar t (freeTotal c.hbar (Fin.append z.2 z.1.1)).1 *
          trialAnnularCarrier hV p q (trialAnnularFockLabelledInput x.F hV p q v) z d := by
  have hA : MeasurableSet (Prod.snd ⁻¹' trialLegSet V p : Set ((Shell q × Spins q) × Shell p)) :=
    measurable_snd (trialLegSet_measurable hV p)
  let u' := trialAnnularFockLabelledInput x.F hV p q (x.F.free t v)
  let u := trialAnnularFockLabelledInput x.F hV p q v
  have he := ((quasiMeasurePreserving_fst (ν := (count : Measure (Spins q)))).comp
      (spectatorChart_preserving V p q).quasiMeasurePreserving).ae
    (trialAnnularFockLabelledInput_free_ae x hV p q t v)
  have he' : ∀ᵐ z ∂((trialAnnularSpectators V q).prod (volume : Measure (Shell p))).restrict
      (Prod.snd ⁻¹' trialLegSet V p),
      ∀ d : Spins p, u' (z.2,z.1.1) (d,z.1.2) =
        forward c.hbar t (freeTotal c.hbar (Fin.append z.2 z.1.1)).1 * u (z.2,z.1.1) (d,z.1.2) := by
    rw [annularSpectator_restrict V p q]
    filter_upwards [he] with z hz d
    exact hz (d,z.1.2)
  filter_upwards [trialAnnularCarrier_ae_eq hV p q u', trialAnnularCarrier_ae_eq hV p q u,
      (ae_restrict_iff' hA).mp he'] with z hz' hz hez d
  rw [hz' d, hz d]
  by_cases hzA : z ∈ Prod.snd ⁻¹' trialLegSet V p
  · rw [indicator_of_mem hzA, indicator_of_mem hzA]
    exact hez hzA d
  · rw [indicator_of_notMem hzA, indicator_of_notMem hzA, mul_zero]

private theorem trialChangedLegEnergy (c : Constants) {s d j : ℕ}
    (k : Shell s) (l : Shell j) (u : Shell d) :
    (freeTotal c.hbar (Fin.append (Fin.append k l) u)).1 =
      c.hbar * (((∑ i, ‖u i‖) + ∑ i, ‖k i‖) + ∑ i, ‖l i‖) := by
  simp only [Boson.freeTotal_time, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    mul_add, Finset.mul_sum]
  abel

/-- The label and momentum coordinates used by a finite Cartesian row
retain the exact Fock free action, including both groups of spectators. -/
theorem trialAnnularChangedLegInput_free_ae (s d j : ℕ) (t : ℝ) (v : x.H.E) :
    let τ := trialAnnularSpectators V d
    let f := fun u : x.H.E => trialChangedLegCarrier τ s j
      (trialAnnularCarrier hV (s+j) d (trialAnnularFockLabelledInput x.F hV (s+j) d u))
    ∀ᵐ z ∂(trialChangedLegSpectators τ s).prod (volume : Measure (Shell j)), ∀ e,
      f (x.F.free t v) z e =
        cis (-(t * (((∑ k, ‖z.1.1.1.1 k‖) + ∑ k, ‖z.1.1.2 k‖) + ∑ k, ‖z.2 k‖))) * f v z e := by
  let τ := trialAnnularSpectators V d
  let u := fun w : x.H.E => trialAnnularCarrier hV (s+j) d (trialAnnularFockLabelledInput x.F hV (s+j) d w)
  let a := changedLegAppend (S := Shell d × Spins d) s j
  let b := changedLegChart (S := Shell d × Spins d) s j
  have ha := (changedLegAppend_preserving τ s j).quasiMeasurePreserving
  have hb := (changedLegChart_preserving τ s j).quasiMeasurePreserving
  have hfst := quasiMeasurePreserving_fst
    (μ := τ.prod ((volume : Measure (Shell s)).prod (volume : Measure (Shell j))))
    (ν := (count : Measure (Spins s)))
  have he := (ha.comp (hfst.comp hb)).ae (trialAnnularCartesianInput_free x hV (s+j) d t v)
  dsimp only
  filter_upwards [trialChangedLegCarrier_ae_eq τ s j (u (x.F.free t v)),
    trialChangedLegCarrier_ae_eq τ s j (u v), he] with z hz' hz h d'
  rw [hz' d', hz d']
  have h' := h (Fin.append z.1.2 d')
  change u (x.F.free t v) (z.1.1.1, trialAnnularAppend s j (z.1.1.2,z.2)) (Fin.append z.1.2 d') =
      forward c.hbar t (freeTotal c.hbar
        (Fin.append (trialAnnularAppend s j (z.1.1.2,z.2)) z.1.1.1.1)).1 *
        u v (z.1.1.1, trialAnnularAppend s j (z.1.1.2,z.2)) (Fin.append z.1.2 d') at h'
  rw [trialAnnularAppend_apply] at h'
  rw [h']
  congr 1
  rw [trialChangedLegEnergy]
  have cancel (w : ℝ) : t * (c.hbar * w) / c.hbar = t*w := by
    field_simp [c.quantum.ne']
  simp only [forward, cis, cancel, Complex.ofReal_neg, mul_neg, neg_mul]

end QG.Scalar.Scattering
