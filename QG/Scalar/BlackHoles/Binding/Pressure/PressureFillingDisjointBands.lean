import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalBalanced

/-! Exact separation of disjoint radial frequency intervals for the actual motion. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingDisjointBands

open QG.ScalarModel.BH (frequency)
open QG.Scalar.Microscopic (visitSectors visitOccupationVector visitOccupationVector_support)
open PressureFillingNeutralSpectral (spatial rotation translation)
open PressureFillingPhysicalBalanced (motionAmp motionAmp_valid motionAmp_pair motionCompression
  motionCompression_entry motion_occupation)
open private restLorentz from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral
open private occupationList from QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave
open private list_get_count from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalBalanced

/-- A one-particle amplitude vanishes Lebesgue almost everywhere outside
the specified physical radial frequencies. -/
def FrequencySupported (c : Constants) (I : Set ℝ) (f : Amp) : Prop :=
  ∀ᵐ p ∂volume, frequency c p ∉ I → f p = 0

/-- The original proper rotation and translation preserve radial support.
The incoming momentum for every component is the inverse spatial rotation
of the outgoing momentum. -/
theorem motionAmp_frequencySupported {c : Constants} {I : Set ℝ} {f : Amp}
    (hf : FrequencySupported c I f) (q : VacancySO3 × Space3) :
    FrequencySupported c I (motionAmp c q f) := by
  let R := (spatial q.1).symm
  filter_upwards [R.measurePreserving.quasiMeasurePreserving.ae hf] with p hp
  intro hout
  have hp₀ := hp (by simpa only [Function.comp_apply, frequency, R.norm_map] using hout)
  have hinv : ((restLorentz q.1).L.symm (nullVec p)).2 = R p := rfl
  ext a
  rcases a with ⟨i, j⟩ | ⟨⟩ <;>
    simp only [motionAmp, transformAmp, hinv, spaceAmp, hp₀, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero]

/-- Pairing between radial amplitudes with disjoint support is zero. -/
theorem pairAmp_zero_of_disjoint {c : Constants} {I J : Set ℝ} {f g : Amp}
    (hIJ : Disjoint I J) (hf : FrequencySupported c I f) (hg : FrequencySupported c J g) :
    pairAmp f g = 0 := by
  unfold pairAmp
  apply integral_eq_zero_of_ae
  filter_upwards [hf, hg] with p hp hq
  by_cases h : frequency c p ∈ I
  · rw [hq (fun h' => Set.disjoint_left.mp hIJ h h')]
    simp
  · rw [hp h]
    simp

/-- Disjoint radial intervals have zero cross pairing for every original
rotation and translation. -/
theorem motionAmp_pair_zero_of_disjoint {c : Constants} {I J : Set ℝ} {f g : Amp}
    (hIJ : Disjoint I J) (hf : FrequencySupported c I f) (hg : FrequencySupported c J g)
    (q : VacancySO3 × Space3) :
    pairAmp f (motionAmp c q g) = 0 :=
  pairAmp_zero_of_disjoint hIJ hf (motionAmp_frequencySupported hg q)

section Compression

variable {κ ι : Type} [Fintype κ] [DecidableEq κ]

/-- A basis entry of the physical compression vanishes across distinct bins. -/
theorem motionCompression_entry_zero_of_ne_bin {c : Constants} (q : VacancySO3 × Space3)
    (bin : κ → ι) (I : ι → Set ℝ) (hI : Pairwise fun a b => Disjoint (I a) (I b))
    (e : κ → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hBand : ∀ i, FrequencySupported c (I (bin i)) (e i)) {i j : κ} (hij : bin i ≠ bin j) :
    ⟪EuclideanSpace.basisFun κ ℂ i,
      motionCompression c q e he ho (EuclideanSpace.basisFun κ ℂ j)⟫_ℂ = 0 := by
  rw [motionCompression_entry]
  exact motionAmp_pair_zero_of_disjoint (hI hij) (hBand i) (hBand j) q

/-- On arbitrary finite-bank vectors, each output coordinate reads only
input coordinates in its own radial bin. -/
theorem motionCompression_apply_same_bin {c : Constants} (q : VacancySO3 × Space3)
    (bin : κ → ι) (I : ι → Set ℝ) (hI : Pairwise fun a b => Disjoint (I a) (I b))
    (e : κ → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hBand : ∀ i, FrequencySupported c (I (bin i)) (e i)) (u : EuclideanSpace ℂ κ) (i : κ) :
    motionCompression c q e he ho u i =
      ∑ j ∈ Finset.univ.filter (fun j => bin j = bin i),
        u j * pairAmp (e i) (motionAmp c q (e j)) := by
  classical
  let F := EuclideanSpace.basisFun κ ℂ
  let U := motionCompression c q e he ho
  calc
    U u i = ⟪F i, U u⟫_ℂ := (EuclideanSpace.basisFun_inner κ ℂ (U u) i).symm
    _ = ∑ j, u j * pairAmp (e i) (motionAmp c q (e j)) := by
      conv_lhs => rw [← F.sum_repr u, map_sum, inner_sum]
      simp only [map_smul, inner_smul_right, F, EuclideanSpace.basisFun_repr, U,
        motionCompression_entry]
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      have hij : bin i ≠ bin j := by simpa [eq_comm] using hj
      rw [motionAmp_pair_zero_of_disjoint (hI hij) (hBand i) (hBand j) q, mul_zero]

end Compression

section Occupations

variable {κ ι : Type}

private theorem card_occupation_bin (bin : κ → ι) (a : κ →₀ ℕ) (t : ι) :
    Fintype.card {j : Fin (occupationList a).length // bin ((occupationList a).get j) = t} =
      a.mapDomain bin t := by
  rw [Fintype.card_subtype, Finset.card_filter]
  have hc := list_get_count ((occupationList a).map bin) t
  have hmap := Finsupp.count_toMultiset (a.mapDomain bin) t
  rw [← Finsupp.toMultiset_map, ← Multiset.coe_toList a.toMultiset, Multiset.map_coe,
    Multiset.coe_count] at hmap
  rw [← hmap, ← hc]
  let p := finCongr (List.length_map (f := bin) (as := occupationList a))
  rw [← p.symm.sum_comp]
  simp [p]

variable [Fintype κ] [DecidableEq κ]

/-- Every nonzero original Fock wave coefficient has the bin counts of
the occupied one-particle labels, including their multiplicities. -/
theorem occupationWave_bin_count {c : Constants} (x : Realized c)
    (bin : κ → ι) (I : ι → Set ℝ) (hI : Pairwise fun a b => Disjoint (I a) (I b))
    (e : κ → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hBand : ∀ i, FrequencySupported c (I (bin i)) (e i)) (a : κ →₀ ℕ) (n : ℕ) :
    ∀ᵐ k : Shell n ∂volume, ∀ σ,
      (visitSectors x).wave n (visitOccupationVector (visitSectors x) e he ho a) k σ ≠ 0 →
      ∀ t, Fintype.card {j : Fin n // frequency c (k j) ∈ I t} = a.mapDomain bin t := by
  classical
  let good (n : ℕ) (k : Shell n) :=
    ∀ (j : Fin n) (i : κ), frequency c (k j) ∉ I (bin i) → e i (k j) = 0
  let P (n : ℕ) (k : Shell n) (_ : Spins n) :=
    good n k → ∀ t, Fintype.card {j : Fin n // frequency c (k j) ∈ I t} = a.mapDomain bin t
  have hP (k : Shell (occupationList a).length) (σ : Spins (occupationList a).length)
      (π : Equiv.Perm (Fin (occupationList a).length))
      (hnz : ∀ j, e ((occupationList a).get j) (k (π j)) (σ (π j)) ≠ 0) :
      P _ k σ := by
    intro hg t
    have hLeg (j : Fin (occupationList a).length) :
        frequency c (k (π j)) ∈ I (bin ((occupationList a).get j)) := by
      by_contra hj
      exact hnz j (congrFun (hg (π j) ((occupationList a).get j) hj) _)
    have hEquiv (j : Fin (occupationList a).length) :
        bin ((occupationList a).get j) = t ↔ frequency c (k (π j)) ∈ I t := by
      constructor
      · intro hj
        rw [← hj]
        exact hLeg j
      · intro hj
        by_contra hne
        exact Set.disjoint_left.mp (hI hne) (hLeg j) hj
    exact (Fintype.card_congr (π.subtypeEquiv hEquiv)).symm.trans (card_occupation_bin bin a t)
  have hg : ∀ᵐ k : Shell n ∂volume, good n k :=
    ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => (volume : Measure Space3)) j).ae (ae_all_iff.mpr hBand)
  filter_upwards [visitOccupationVector_support (visitSectors x) e he ho a P hP n, hg]
    with k hk hkg σ hσ
  exact hk σ hσ hkg

/-- The original physical motion preserves the occupied number of legs
in every radial bin at the level of almost-everywhere wave support. -/
theorem motion_occupation_wave_bin_count {c : Constants} (x : Realized c)
    (q : VacancySO3 × Space3) (bin : κ → ι) (I : ι → Set ℝ)
    (hI : Pairwise fun a b => Disjoint (I a) (I b))
    (e : κ → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hBand : ∀ i, FrequencySupported c (I (bin i)) (e i)) (a : κ →₀ ℕ) (n : ℕ) :
    ∀ᵐ k : Shell n ∂volume, ∀ σ,
      (visitSectors x).wave n
        (rotation x q.1 (translation x q.2 (visitOccupationVector (visitSectors x) e he ho a)))
        k σ ≠ 0 →
      ∀ t, Fintype.card {j : Fin n // frequency c (k j) ∈ I t} = a.mapDomain bin t := by
  rw [motion_occupation x q e he ho a]
  let g := motionAmp c q ∘ e
  let hg (i : κ) := motionAmp_valid (c := c) q (he i)
  let hgo (i j : κ) := (motionAmp_pair (c := c) q (he i) (he j)).trans (ho i j)
  exact occupationWave_bin_count x bin I hI g hg hgo
    (fun i => motionAmp_frequencySupported (hBand i) q) a n

/-- The physical rotation after translation has zero matrix elements
between occupations with different numbers of legs in a radial bin. -/
theorem motion_occupation_zero_of_ne_bin_count {c : Constants} (x : Realized c)
    (q : VacancySO3 × Space3) (bin : κ → ι) (I : ι → Set ℝ)
    (hI : Pairwise fun a b => Disjoint (I a) (I b))
    (e : κ → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hBand : ∀ i, FrequencySupported c (I (bin i)) (e i)) (a b : κ →₀ ℕ)
    (hne : a.mapDomain bin ≠ b.mapDomain bin) :
    ⟪visitOccupationVector (visitSectors x) e he ho a,
      rotation x q.1 (translation x q.2 (visitOccupationVector (visitSectors x) e he ho b))⟫_ℂ =
      0 := by
  classical
  let S := visitSectors x
  let v := visitOccupationVector S e he ho a
  let w := rotation x q.1 (translation x q.2 (visitOccupationVector S e he ho b))
  change ⟪v, w⟫_ℂ = 0
  have hzero (n : ℕ) : sectorInner (S.wave n v) (S.wave n w) = 0 := by
    have hv := occupationWave_bin_count x bin I hI e he ho hBand a n
    have hw := motion_occupation_wave_bin_count x q bin I hI e he ho hBand b n
    unfold sectorInner
    apply integral_eq_zero_of_ae
    filter_upwards [hv, hw] with k hkv hkw
    apply Finset.sum_eq_zero
    intro σ _
    by_cases h : S.wave n v k σ = 0
    · simp [h]
    · have hz : S.wave n w k σ = 0 := by
        by_contra hnz
        apply hne
        ext t
        exact (hkv σ h t).symm.trans (hkw σ hnz t)
      simp [hz]
  exact (S.inner v w).unique (hasSum_zero.congr_fun hzero)

end Occupations

end QG.Scalar.Binding.PressureFillingDisjointBands
