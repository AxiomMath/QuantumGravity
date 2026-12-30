import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularInverse
import QG.Scalar.Scattering.Radial.FockRadialAssembly

/-! Orthogonal active-count slices of the physical Fock sectors. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set

namespace QG.Scalar.Scattering
open ScalarModel
open private trialActivePattern_perm from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCount
open private fockSectorCoordinates from QG.Scalar.Scattering.Radial.FockRadialAssembly

/-- The event of exactly p active particles in the labelled sector. -/
def trialActiveCountEvent (V : Set Space3) (n p : ℕ) : Set (Shell n) :=
  { k | (trialActiveLegs V k).card = p }

theorem trialActiveCountEvent_measurable {V : Set Space3} (hV : MeasurableSet V) (n p : ℕ) :
    MeasurableSet (trialActiveCountEvent V n p) := by
  have he : trialActiveCountEvent V n p =
      ⋃ I : Finset (Fin n), ⋃ (_h : I.card = p), trialActivePattern V I := by
    ext k
    change (trialActiveLegs V k).card = p ↔ _
    simp only [mem_iUnion]
    constructor
    · intro h
      exact ⟨_, h, rfl⟩
    · rintro ⟨I, hI, h⟩
      exact (congrArg Finset.card (show trialActiveLegs V k = I from h)).trans hI
  rw [he]
  exact MeasurableSet.iUnion fun I => MeasurableSet.iUnion fun _ => trialActivePattern_measurable hV I

/-- Active count is an observable on the original, untruncated Bose space. -/
def trialActiveCountObservable {V : Set Space3} (hV : MeasurableSet V) :
    Boson.ShellObservable ℕ where
  value _ k := (trialActiveLegs V k).card
  measurable n := measurable_to_countable' fun p => trialActiveCountEvent_measurable hV n p
  perm n σ k := by
    let I := trialActiveLegs V (k ∘ σ)
    have h : trialActiveLegs V k = I.map σ.toEmbedding :=
      (trialActivePattern_perm V I σ k).mp rfl
    rw [h, Finset.card_map]

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) {V : Set Space3} (hV : MeasurableSet V)

/-- Occupation in the physical annulus, retaining all other particles. -/
def trialActiveCountSpectrum : Spectral H ℕ :=
  (trialActiveCountObservable hV).spectral (fockSectorCoordinates F)

theorem trialActiveCountSpectrum_wave (n p : ℕ) (v : H.E) :
    F.wave n ((trialActiveCountSpectrum F hV).P {p} v) =ᵐ[volume]
      (trialActiveCountEvent V n p).indicator (F.wave n v) := by
  have h := (trialActiveCountObservable hV).spectral_event (fockSectorCoordinates F)
    {p} (measurableSet_singleton p) n v
  filter_upwards [h] with k hk
  change F.wave n ((trialActiveCountSpectrum F hV).P {p} v) k = _ at hk
  by_cases hkp : k ∈ trialActiveCountEvent V n p
  · rw [indicator_of_mem hkp]
    exact hk.trans (ite_eq_left (show (trialActiveLegs V k).card = p from hkp))
  · rw [indicator_of_notMem hkp]
    exact hk.trans (ite_eq_right (show (trialActiveLegs V k).card ≠ p from hkp))

include hV in
/-- The complete physical sector decomposes into exactly its finitely
many active-count masses. No bound on the total occupation is applied
across the Fock sectors. -/
theorem sum_trialActiveCountEvent_mass {n : ℕ} {w : Sector n} (hw : SymmetricSector w) :
    ∑ p ∈ Finset.range (n+1), (Boson.sectorMass w).real (trialActiveCountEvent V n p) =
      (sectorInner w w).re := by
  let μ := Boson.sectorMass w
  let : IsFiniteMeasure μ := Boson.sectorMass_finite hw
  let A := trialActiveCountEvent V n
  have hdisj : (Finset.range (n+1) : Set ℕ).PairwiseDisjoint A := by
    intro p _ q _ hpq
    refine Set.disjoint_left.mpr fun k hk hq => hpq ?_
    exact (show (trialActiveLegs V k).card = p from hk).symm.trans hq
  have hu : (⋃ p ∈ Finset.range (n+1), A p) = univ := by
    refine eq_univ_of_forall fun k => ?_
    have hk : (trialActiveLegs V k).card ≤ n := by
      simpa using Finset.card_le_univ (trialActiveLegs V k)
    simp only [mem_iUnion, Finset.mem_range]
    exact ⟨_, Nat.lt_succ_of_le hk, rfl⟩
  change ∑ p ∈ Finset.range (n+1), μ.real (A p) = _
  rw [← Boson.sectorMass_univ hw]
  change _ = μ.real univ
  rw [← hu, measureReal_def, measure_biUnion_finset hdisj (fun p _ => trialActiveCountEvent_measurable hV n p)]
  exact (ENNReal.toReal_sum (fun p _ => measure_ne_top μ (A p))).symm

/-- The mass of a physical count cut is the corresponding sector mass. -/
theorem trialActiveCountSpectrum_sectorMass (n p : ℕ) (v : H.E) :
    let w := (trialActiveCountSpectrum F hV).P {p} v
    (sectorInner (F.wave n w) (F.wave n w)).re =
      (Boson.sectorMass (F.wave n v)).real (trialActiveCountEvent V n p) := by
  dsimp only
  have h := trialActiveCountSpectrum_wave F hV n p v
  rw [Boson.sectorInner_congr h h, Boson.sectorMass_mask (F.valid n v)
    (trialActiveCountEvent_measurable hV n p), Complex.ofReal_re]

end QG.Scalar.Scattering
