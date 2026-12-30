import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCount
import QG.Scalar.Scattering.Radial.OccupationRestWaveLp

/-! The normalized annular occupation slice in the active and inactive Cartesian coordinates. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

/-- The labelled pattern with all active legs before the inactive legs. -/
def trialAnnularPattern (p q : ℕ) : Finset (Fin (p + q)) :=
  Finset.univ.map (Fin.castAddEmb q)

@[simp] theorem card_trialAnnularPattern (p q : ℕ) : (trialAnnularPattern p q).card = p := by
  simp [trialAnnularPattern]

/-- Cartesian tuples with every leg in a given set. -/
def trialLegSet (V : Set Space3) (p : ℕ) : Set (Shell p) := {k | ∀ i, k i ∈ V}

theorem trialLegSet_measurable {V : Set Space3} (hV : MeasurableSet V) (p : ℕ) :
    MeasurableSet (trialLegSet V p) := by
  have he : trialLegSet V p = ⋂ i : Fin p, (fun k : Shell p => k i) ⁻¹' V := by
    ext k
    simp [trialLegSet]
  rw [he]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) hV

/-- The exact measurable equivalence underlying the active and inactive decomposition. -/
def trialAnnularAppend (p q : ℕ) : Shell p × Shell q ≃ᵐ Shell (p+q) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => Space3)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (p+q) => Space3) finSumFinEquiv)

theorem trialAnnularAppend_apply (p q : ℕ) (z : Shell p × Shell q) :
    trialAnnularAppend p q z = Fin.append z.1 z.2 := by
  funext i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)).surjective i
  change MeasurableEquiv.piCongrLeft (fun _ : Fin (p+q) => Space3) finSumFinEquiv
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => Space3)).symm z)
    (finSumFinEquiv j) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases j <;> simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]

private theorem trialAnnularPattern_castAdd (p q : ℕ) (i : Fin p) :
    i.castAdd q ∈ trialAnnularPattern p q :=
  Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

private theorem trialAnnularPattern_natAdd (p q : ℕ) (i : Fin q) :
    i.natAdd p ∉ trialAnnularPattern p q := by
  rintro hi
  obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hi
  have hv := congrArg Fin.val hk
  simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

/-- The labelled pattern is exactly the product of annular tuples and tuples
from the complement, with no restriction on either occupation. -/
theorem trialAnnularAppend_preimage (V : Set Space3) (p q : ℕ) :
    trialAnnularAppend p q ⁻¹' trialActivePattern V (trialAnnularPattern p q) =
      trialLegSet V p ×ˢ trialLegSet Vᶜ q := by
  ext z
  change trialAnnularAppend p q z ∈ trialActivePattern V (trialAnnularPattern p q) ↔ _
  rw [trialAnnularAppend_apply]
  change trialActiveLegs V (Fin.append z.1 z.2) = trialAnnularPattern p q ↔
    (∀ i : Fin p, z.1 i ∈ V) ∧ (∀ i : Fin q, z.2 i ∉ V)
  simp only [Finset.ext_iff, trialActiveLegs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ⟨fun i => (by simpa only [Fin.append_left] using
      (h (i.castAdd q)).mpr (trialAnnularPattern_castAdd p q i)), fun i => by
        have he := (h (i.natAdd p)).not.mpr (trialAnnularPattern_natAdd p q i)
        simpa only [Fin.append_right] using he⟩
  · rintro ⟨hp, hq⟩ j
    refine Fin.addCases ?_ ?_ j
    · intro i
      rw [Fin.append_left]
      exact iff_of_true (hp i) (trialAnnularPattern_castAdd p q i)
    · intro i
      rw [Fin.append_right]
      exact iff_of_false (hq i) (trialAnnularPattern_natAdd p q i)

/-- Product measure of active and inactive tuples, pushed to the exact
labelled pattern on the Cartesian shell. -/
theorem trialAnnularAppend_measurePreserving {V : Set Space3} (hV : MeasurableSet V) (p q : ℕ) :
    MeasurePreserving (trialAnnularAppend p q)
      ((volume.restrict (trialLegSet V p)).prod (volume.restrict (trialLegSet Vᶜ q)))
      (volume.restrict (trialActivePattern V (trialAnnularPattern p q))) := by
  have hp : MeasurePreserving (trialAnnularAppend p q) volume volume := by
    convert fin_append_volume_preserving (V := Space3) p q using 1
    funext z
    exact trialAnnularAppend_apply p q z
  rw [Measure.prod_restrict, ← trialAnnularAppend_preimage V p q]
  exact hp.restrict_preimage (trialActivePattern_measurable hV _)

/-- The active and inactive Cartesian coordinates supply exactly the complete
count-class norm, including the Bose normalization of the single pattern. -/
theorem trialAnnularAppend_sector_norm {V : Set Space3} (hV : MeasurableSet V) {p q : ℕ}
    {f : Sector (p+q)} (hf : SymmetricSector f) :
    ∫⁻ z in {z | (trialActiveLegs V z).card = p}, trialSectorDensity f z =
      ∫⁻ z : Shell p × Shell q, trialSectorDensity
        (fun k i => (Real.sqrt ((p+q).choose p : ℝ) : ℂ) * f k i) (Fin.append z.1 z.2)
        ∂((volume.restrict (trialLegSet V p)).prod (volume.restrict (trialLegSet Vᶜ q))) := by
  let g : Sector (p+q) := fun k i => (Real.sqrt ((p+q).choose p : ℝ) : ℂ) * f k i
  calc
    _ = ∫⁻ z in trialActivePattern V (trialAnnularPattern p q), trialSectorDensity g z := by
      simpa only [card_trialAnnularPattern, g] using
        trialActiveCount_sector_norm (p+q) hV (trialAnnularPattern p q) hf
    _ = _ := by
      rw [← (trialAnnularAppend_measurePreserving hV p q).lintegral_comp_emb
        (trialAnnularAppend p q).measurableEmbedding]
      simp only [g, trialAnnularAppend_apply]

end QG.Scalar.Scattering
