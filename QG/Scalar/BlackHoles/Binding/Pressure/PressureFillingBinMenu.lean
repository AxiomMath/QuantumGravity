import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingBinAggregation
import QG.Canonical.BlackHoles.BodyPlacement

/-! The original Fock menu of independently selected balanced occupations in disjoint radial bins. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingBinMenu

open QG.ScalarModel.BH (frequency)
open QG.Canonical.BodyPlacement (Supported)
open QG.Scalar.Microscopic (visitSectors visitOccupationVector visitOccupationVector_inner visitOccupationVector_support)
open PressureFillingBinAggregation (FullIndex mergeAmplitude mergeAmplitude_valid mergeAmplitude_pair
  fullCompression fullCompression_bounds)
open PressureFillingDisjointBands (FrequencySupported occupationWave_bin_count)
open PressureFillingPhysicalBalanced (motionAmp motionCompression motionCompression_entry
  motionCompression_contraction rotationTrace_balanced_lower rotationTrace_near_one)
open PressureFillingNeutralSpectral (rotationTrace)
open PressureFillingBankCompression (bankDiagonal bankDiagonal_contraction bankDiagonal_entry)
open PressureFillingBalancedTrace (pairedOccupationMatrix)
open private occupationList occupationWave_representatives wave_sum_support from
  QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave

variable {B : Type} {κ ι : B → Type}

/-- The occupation choices are independent in the two global signs and in
each radial bin. -/
abbrev MenuIndex (ι : B → Type) := (∀ b, ι b) × (∀ b, ι b)

/-- The radial bin of a full index, independent of its sign. -/
def radialBin : FullIndex κ → B := Sum.elim Sigma.fst Sigma.fst

variable [Fintype B]

/-- Merge the occupations of the individual bins in one sign bank. -/
def mergeOccupation (occ : ∀ b, ι b → κ b →₀ ℕ) (p : ∀ b, ι b) : (Σ b, κ b) →₀ ℕ :=
  ∑ b, (occ b (p b)).mapDomain (Sigma.mk b)

theorem mergeOccupation_apply (occ : ∀ b, ι b → κ b →₀ ℕ) (p : ∀ b, ι b) (b : B) (j : κ b) :
    mergeOccupation occ p ⟨b, j⟩ = occ b (p b) j := by
  rw [mergeOccupation, Finsupp.finsetSum_apply, Finset.sum_eq_single b]
  · exact Finsupp.mapDomain_apply_of_injective (fun _ _ h => by simpa using h) _ _
  · intro a _ hab
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨k, hk⟩
    exact hab (congrArg Sigma.fst hk)
  · simp

/-- Merge the two independently chosen signs in the actual Fock label type. -/
def balancedOccupation (occ : ∀ b, ι b → κ b →₀ ℕ) (p : MenuIndex ι) : FullIndex κ →₀ ℕ :=
  (mergeOccupation occ p.1).sumElim (mergeOccupation occ p.2)

private theorem occupationList_length {α : Type} (a : α →₀ ℕ) :
    (occupationList a).length = a.sum (fun _ n => n) := by
  rw [occupationList, Multiset.length_toList, Finsupp.card_toMultiset]
  rfl

private theorem mergeOccupation_degree [∀ b, Fintype (κ b)]
    (occ : ∀ b, ι b → κ b →₀ ℕ) (n : B → ℕ)
    (hn : ∀ b i, (occ b i).sum (fun _ m => m) = n b) (p : ∀ b, ι b) :
    (occupationList (mergeOccupation occ p)).length = ∑ b, n b := by
  rw [occupationList_length, Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun b _ => by
    simp only [mergeOccupation_apply]
    exact (Finsupp.sum_fintype (occ b (p b)) (fun _ m => m) (fun _ => rfl)).symm.trans (hn b (p b))

/-- Every merged column has exactly twice the summed per-sign degree. -/
theorem balancedOccupation_degree [∀ b, Fintype (κ b)]
    (occ : ∀ b, ι b → κ b →₀ ℕ) (n : B → ℕ)
    (hn : ∀ b i, (occ b i).sum (fun _ m => m) = n b) (p : MenuIndex ι) :
    (balancedOccupation occ p).sum (fun _ m => m) = 2 * ∑ b, n b := by
  rw [balancedOccupation, Finsupp.sum_sumElim]
  change (mergeOccupation occ p.1).sum (fun _ m => m) +
    (mergeOccupation occ p.2).sum (fun _ m => m) = _
  rw [← occupationList_length, ← occupationList_length, mergeOccupation_degree occ n hn,
    mergeOccupation_degree occ n hn, two_mul]

private theorem mergeOccupation_bin (occ : ∀ b, ι b → κ b →₀ ℕ) (p : ∀ b, ι b) (b : B) :
    (mergeOccupation occ p).mapDomain (Sigma.fst : (Σ b, κ b) → B) b =
      (occ b (p b)).sum (fun _ m => m) := by
  rw [mergeOccupation, Finsupp.mapDomain_finsetSum, Finsupp.finsetSum_apply, Finset.sum_eq_single b]
  · rw [← Finsupp.mapDomain_fun_comp]
    change ((occ b (p b)).mapDomain (fun _ => b)) b = _
    rw [Finsupp.mapDomain_apply]
    exact Finsupp.sum_congr fun _ _ => Finsupp.single_eq_same
  · intro a _ hab
    rw [← Finsupp.mapDomain_fun_comp]
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨j, hj⟩
    exact hab hj
  · simp

/-- Forgetting the sign and the local mode keeps exactly the prescribed
number of particles in every radial bin. -/
theorem balancedOccupation_bin_count (occ : ∀ b, ι b → κ b →₀ ℕ) (n : B → ℕ)
    (hn : ∀ b i, (occ b i).sum (fun _ m => m) = n b) (p : MenuIndex ι) (b : B) :
    (balancedOccupation occ p).mapDomain radialBin b = 2 * n b := by
  rw [balancedOccupation, Finsupp.sumElim_eq_add, Finsupp.mapDomain_add, Finsupp.add_apply,
    ← Finsupp.mapDomain_fun_comp, ← Finsupp.mapDomain_fun_comp]
  change (mergeOccupation occ p.1).mapDomain Sigma.fst b +
    (mergeOccupation occ p.2).mapDomain Sigma.fst b = _
  rw [mergeOccupation_bin, mergeOccupation_bin, hn, hn, two_mul]

private theorem balancedOccupation_injective (occ : ∀ b, ι b → κ b →₀ ℕ)
    (hOcc : ∀ b, Function.Injective (occ b)) : Function.Injective (balancedOccupation occ) := by
  intro p r h
  apply Prod.ext
  · funext b
    apply hOcc b
    ext j
    simpa only [balancedOccupation, Finsupp.sumElim_inl, mergeOccupation_apply] using
      congrArg (fun a : FullIndex κ →₀ ℕ => a (Sum.inl ⟨b, j⟩)) h
  · funext b
    apply hOcc b
    ext j
    simpa only [balancedOccupation, Finsupp.sumElim_inr, mergeOccupation_apply] using
      congrArg (fun a : FullIndex κ →₀ ℕ => a (Sum.inr ⟨b, j⟩)) h

section Physical

variable [DecidableEq B] [∀ b, DecidableEq (κ b)]
variable {c : Constants} (x : Realized c)
variable (I : B → Set ℝ) (hI : Pairwise fun b d => Disjoint (I b) (I d))
variable (f : ∀ b, κ b ⊕ κ b → Amp) (hv : ∀ b i, Amplitude (f b i))
variable (ho : ∀ b (i j : κ b ⊕ κ b), pairAmp (f b i) (f b j) = if i = j then 1 else 0)
variable (hBand : ∀ b i, FrequencySupported c (I b) (f b i))
variable (occ : ∀ b, ι b → κ b →₀ ℕ)

/-- The original occupation vector, with the merged physical amplitudes
and balanced choices in each bin. -/
def menuVector (p : MenuIndex ι) : x.H.E :=
  visitOccupationVector (visitSectors x) (mergeAmplitude f) (mergeAmplitude_valid f hv)
    (mergeAmplitude_pair I hI f ho hBand) (balancedOccupation occ p)

/-- Distinct local occupation choices give an orthonormal global Fock menu. -/
theorem orthonormal_menuVector (hOcc : ∀ b, Function.Injective (occ b)) :
    Orthonormal ℂ (menuVector x I hI f hv ho hBand occ) := by
  rw [orthonormal_iff_ite]
  intro p r
  rw [menuVector, menuVector, visitOccupationVector_inner]
  simp only [(balancedOccupation_injective occ hOcc).eq_iff]

omit [Fintype B] [DecidableEq B] [∀ b, DecidableEq (κ b)] in
include hBand in
private theorem merged_support (i : FullIndex κ) :
    FrequencySupported c (I (radialBin i)) (mergeAmplitude f i) := by
  rcases i with ⟨b, j⟩ | ⟨b, j⟩
  · exact hBand b (Sum.inl j)
  · exact hBand b (Sum.inr j)

variable [∀ b, Fintype (κ b)]

/-- Each nonzero wave coefficient of an original menu column has the
prescribed radial occupation count and lies in the common Fock degree. -/
theorem menuVector_wave_profile (n : B → ℕ) (hn : ∀ b i, (occ b i).sum (fun _ m => m) = n b)
    (p : MenuIndex ι) (k : ℕ) :
    ∀ᵐ z : Shell k ∂volume, ∀ σ, x.F.wave k (menuVector x I hI f hv ho hBand occ p) z σ ≠ 0 →
      k = 2 * (∑ b, n b) ∧
        ∀ b, Fintype.card {j : Fin k // frequency c (z j) ∈ I b} = 2 * n b := by
  let S := visitSectors x
  let e := mergeAmplitude f
  let he := mergeAmplitude_valid f hv
  let hoe := mergeAmplitude_pair I hI f ho hBand
  let a := balancedOccupation occ p
  have hw := occupationWave_representatives S e he hoe a
  have hc := occupationWave_bin_count x radialBin I hI e he hoe (merged_support I f hBand) a k
  have hdegree : (occupationList a).length = 2 * (∑ b, n b) :=
    (occupationList_length a).trans (balancedOccupation_degree occ n hn p)
  by_cases hk : k = (occupationList a).length
  · filter_upwards [hc] with z hz σ hσ
    exact ⟨hk.trans hdegree, fun b => (hz σ hσ b).trans (balancedOccupation_bin_count occ n hn p b)⟩
  · filter_upwards [hw.2 k hk] with z hz σ hσ
    exact (hσ (congrFun hz σ)).elim

/-- In a nonzero menu coefficient, every original shell leg belongs to
one of the selected radial intervals. -/
theorem menuVector_wave_leg_support (p : MenuIndex ι) (k : ℕ) :
    ∀ᵐ z : Shell k ∂volume, ∀ σ, x.F.wave k (menuVector x I hI f hv ho hBand occ p) z σ ≠ 0 →
      ∀ j, ∃ b, frequency c (z j) ∈ I b := by
  let S := visitSectors x
  let e := mergeAmplitude f
  let he := mergeAmplitude_valid f hv
  let hoe := mergeAmplitude_pair I hI f ho hBand
  let a := balancedOccupation occ p
  let Good (m : ℕ) (z : Shell m) :=
    ∀ (j : Fin m) (i : FullIndex κ), (∀ b, frequency c (z j) ∉ I b) → e i (z j) = 0
  let P (m : ℕ) (z : Shell m) (_ : Spins m) :=
    Good m z → ∀ j, ∃ b, frequency c (z j) ∈ I b
  have hP (z : Shell (occupationList a).length) (σ : Spins (occupationList a).length)
      (π : Equiv.Perm (Fin (occupationList a).length))
      (hnz : ∀ j, e ((occupationList a).get j) (z (π j)) (σ (π j)) ≠ 0) :
      P _ z σ := by
    intro hg j
    by_contra! hj
    exact hnz (π.symm j) (congrFun (hg _ _ (by simpa using hj)) _)
  have hAmpAll : ∀ᵐ z : Space3 ∂volume, ∀ i : FullIndex κ,
      (∀ b, frequency c z ∉ I b) → e i z = 0 := by
    apply ae_all_iff.mpr
    intro i
    exact (merged_support I f hBand i).mono fun _ hi h => hi (h (radialBin i))
  have hGood : ∀ᵐ z : Shell k ∂volume, Good k z :=
    ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin k => (volume : Measure Space3)) j).ae hAmpAll
  filter_upwards [visitOccupationVector_support S e he hoe a P hP k, hGood] with z hz hg σ hσ
  exact hz σ hσ hg

/-- The common degree, interval membership and radial multiplicities
of the selected balanced occupations. -/
def RadialProfile (c : Constants) (I : B → Set ℝ) (n : B → ℕ) (k : ℕ) (z : Shell k) : Prop :=
  k = 2 * (∑ b, n b) ∧ (∀ j, ∃ b, frequency c (z j) ∈ I b) ∧
    ∀ b, Fintype.card {j : Fin k // frequency c (z j) ∈ I b} = 2 * n b

/-- The common radial profile holds for every finite superposition of
original menu vectors. -/
theorem menuSum_supported (n : B → ℕ) (hn : ∀ b i, (occ b i).sum (fun _ m => m) = n b)
    (s : Finset (MenuIndex ι)) (w : MenuIndex ι → ℂ) :
    Supported x (∑ p ∈ s, w p • menuVector x I hI f hv ho hBand occ p)
      (fun k z _ => RadialProfile c I n k z) := by
  intro k
  refine wave_sum_support (visitSectors x) s (menuVector x I hI f hv ho hBand occ) w
    (fun z _ => RadialProfile c I n k z) ?_
  intro p _
  filter_upwards [menuVector_wave_profile x I hI f hv ho hBand occ n hn p k,
    menuVector_wave_leg_support x I hI f hv ho hBand occ p k] with z hp hs σ hσ
  exact ⟨(hp σ hσ).1, hs σ hσ, (hp σ hσ).2⟩

variable [∀ b, Fintype (ι b)] [∀ b, Nonempty (ι b)]

set_option maxHeartbeats 1000000 in
/-- The original normalized trace inherits the common per-bin cross
and displacement bounds with the total occupation degree as its cost. -/
theorem menuVector_trace_bounds (q : VacancySO3 × Space3) (n : B → ℕ)
    (hn : ∀ b i, (occ b i).sum (fun _ m => m) = n b)
    (hMate : ∀ b (i : κ b), f b (Sum.inr i) =ᵐ[volume] realMate (f b (Sum.inl i)))
    {d ε : ℝ} (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (hOffset : ∀ b, ‖motionCompression c q (f b) (hv b) (ho b) - 1‖ ≤ d)
    (hCross : ∀ b, let T := motionCompression c q (f b) (hv b) (ho b)
      ‖T - bankDiagonal T‖ ≤ ε) :
    let degree : ℕ := ∑ b, n b
    let trace := rotationTrace x (menuVector x I hI f hv ho hBand occ) q;
    -(2 * (degree : ℝ)) * ε ≤ trace ∧ |trace - 1| ≤ (2 * (degree : ℝ)) * d := by
  dsimp only
  let e := mergeAmplitude f
  let he := mergeAmplitude_valid f hv
  let hoe := mergeAmplitude_pair I hI f ho hBand
  let T := fullCompression q I hI f hv ho hBand
  let N := ∑ b, n b
  have hM (i : Σ b, κ b) : e (Sum.inr i) =ᵐ[volume] realMate (e (Sum.inl i)) := by
    obtain ⟨b, i⟩ := i
    exact hMate b i
  obtain ⟨hT, hX⟩ := fullCompression_bounds q I hI f hv ho hBand hd hε hOffset hCross
  have hD : ‖bankDiagonal T‖ ≤ 1 :=
    bankDiagonal_contraction T (motionCompression_contraction q e he hoe)
  have hBlock :
      let F := EuclideanSpace.basisFun (FullIndex κ) ℂ
      let A : Matrix (Σ b, κ b) (Σ b, κ b) ℂ := Matrix.of fun i j =>
        pairAmp (e (Sum.inl i)) (motionAmp c q (e (Sum.inl j)))
      let C : Matrix (Σ b, κ b) (Σ b, κ b) ℂ := Matrix.of fun i j =>
        pairAmp (e (Sum.inr i)) (motionAmp c q (e (Sum.inr j)))
      ∀ i j, ⟪F i, bankDiagonal T (F j)⟫_ℂ = pairedOccupationMatrix A C i j := by
    simpa only [T, fullCompression, e, he, hoe, motionCompression_entry] using bankDiagonal_entry T
  have hDegree (p : MenuIndex ι) : (occupationList (balancedOccupation occ p)).length ≤ 2 * N :=
    ((occupationList_length _).trans (balancedOccupation_degree occ n hn p)).le
  refine ⟨rotationTrace_balanced_lower x q e he hoe hM (mergeOccupation occ)
    (mergeOccupation_degree occ n hn) (bankDiagonal T) hD hBlock hX, ?_⟩
  have hNear := rotationTrace_near_one x q e he hoe (balancedOccupation occ) (2 * N) hDegree hT
  change |rotationTrace x (fun p : MenuIndex ι =>
    visitOccupationVector (visitSectors x) e he hoe (balancedOccupation occ p)) q - 1| ≤ _
  simpa only [Nat.cast_mul, Nat.cast_ofNat, N] using hNear

end Physical

end QG.Scalar.Binding.PressureFillingBinMenu
