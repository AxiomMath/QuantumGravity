import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerHistoryProduct
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPacketOccupation
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerOutgoingFrame
import QG.Scalar.Scattering.Shifts.HardShiftSymmetricPairing
import QG.Boson.GraphCore
import QG.Scalar.Fields.Occupation.SpatialEnergy

/-! The first additive frequency moment of the literal ordinary and partner
occupation waves. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Boson QG.Canonical QG.Recognition
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPartnerHistoryMean

open private occupationList occupationWave occupationNormalization
  occupationWave_representatives from QG.Scalar.BlackHoles.Microscopic.Partners.VisitOccupationWave

/-- Multiply one physical momentum leg by the supplied real frequency. -/
def weightedAmp (ω : Space3 → ℝ) (f : Amp) : Amp := fun k σ => (ω k : ℂ) * f k σ

/-- The same multiplier summed over the actual occupied shell. -/
def weightedSector (ω : Space3 → ℝ) {n : ℕ} (f : Sector n) : Sector n :=
  fun k σ => (∑ j, (ω (k j) : ℂ)) * f k σ

private theorem weightedSector_product (ω : Space3 → ℝ) {n : ℕ} (g : Fin n → Amp) :
    weightedSector ω (productSector g) =
      ∑ j, productSector (Function.update g j (weightedAmp ω (g j))) := by
  funext k σ
  simp only [weightedSector, Finset.sum_mul, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hupdate :
      (fun i => Function.update g j (weightedAmp ω (g j)) i (k i) (σ i)) =
        Function.update (fun i => g i (k i) (σ i)) j (weightedAmp ω (g j) (k j) (σ j)) := by
    funext i
    by_cases h : i = j
    · subst i
      simp
    · simp [Function.update_of_ne h]
  simp only [productSector]
  rw [hupdate, Finset.prod_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
  simp only [weightedAmp]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  ring

private theorem pair_finsetSum_right {κ : Type*} {n : ℕ}
    (I : Finset κ) (f : Sector n) (g : κ → Sector n)
    (hf : ∀ σ, MemLp (fun k => f k σ) 2 volume)
    (hg : ∀ j ∈ I, ∀ σ, MemLp (fun k => g j k σ) 2 volume) :
    sectorInner f (∑ j ∈ I, g j) = ∑ j ∈ I, sectorInner f (g j) := by
  unfold sectorInner
  rw [← integral_finsetSum _ (fun j hj => sector_integrable hf (hg j hj))]
  apply integral_congr_ae
  refine Eventually.of_forall fun k => ?_
  simp only [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem update_valid {n : ℕ} (ω : Space3 → ℝ) (g : Fin n → Amp)
    (hg : ∀ j, Amplitude (g j)) (hw : ∀ j, Amplitude (weightedAmp ω (g j))) (j i : Fin n) :
    Amplitude (Function.update g j (weightedAmp ω (g j)) i) := by
  by_cases h : i = j
  · subst i
    simpa only [Function.update_self] using hw j
  · simpa only [Function.update_of_ne h] using hg i

private theorem weighted_product_mem {n : ℕ} (ω : Space3 → ℝ) (g : Fin n → Amp)
    (hg : ∀ j, Amplitude (g j)) (hw : ∀ j, Amplitude (weightedAmp ω (g j))) (σ : Spins n) :
    MemLp (fun k => weightedSector ω (productSector g) k σ) 2 volume := by
  simp only [weightedSector_product, Finset.sum_apply]
  exact memLp_finsetSum _ fun j _ => product_mem (update_valid ω g hg hw j) σ

/-- The weighted leg uses the one-particle frequency pairing. Every untouched
leg contributes its ordinary Gram entry. -/
theorem weighted_product_pair {n : ℕ} (ω : Space3 → ℝ) (f g : Fin n → Amp)
    (hf : ∀ j, Amplitude (f j)) (hg : ∀ j, Amplitude (g j))
    (hw : ∀ j, Amplitude (weightedAmp ω (g j))) :
    sectorInner (productSector f) (weightedSector ω (productSector g)) =
      ∑ j, pairAmp (f j) (weightedAmp ω (g j)) *
        ∏ i ∈ Finset.univ.erase j, pairAmp (f i) (g i) := by
  rw [weightedSector_product, pair_finsetSum_right _ _ _ (product_mem hf)
    (fun j _ => product_mem (update_valid ω g hg hw j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [product_inner, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  rw [Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private theorem weightedSector_symmetrize {n : ℕ} (ω : Space3 → ℝ) (f : Sector n) :
    weightedSector ω (symmetrize f) = symmetrize (weightedSector ω f) := by
  funext k σ
  simp only [weightedSector, symmetrize, ← mul_div_assoc, Finset.mul_sum, Function.comp_apply]
  apply congrArg (fun z : ℂ => z / n.factorial)
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Equiv.sum_comp π (fun j => (ω (k j) : ℂ))]

private theorem product_permutation {n : ℕ} (f : Fin n → Amp) (π : Equiv.Perm (Fin n))
    (k : Shell n) (σ : Spins n) :
    productSector f (k ∘ π) (σ ∘ π) = productSector (f ∘ π.symm) k σ := by
  simpa [productSector, Function.comp_apply] using
    (Equiv.prod_comp π (fun j => f (π.symm j) (k j) (σ j)))

private theorem sym_product_left {n : ℕ} (f : Fin n → Amp) (w : Sector n)
    (hf : ∀ j, Amplitude (f j)) (hw : ∀ σ, MemLp (fun k => w k σ) 2 volume) :
    sectorInner (symmetrize (productSector f)) w =
      (∑ π : Equiv.Perm (Fin n), sectorInner (productSector (f ∘ π.symm)) w) /
        (n.factorial : ℂ) := by
  let read (π : Equiv.Perm (Fin n)) (k : Shell n) :=
    ∑ σ : Spins n, conj (productSector (f ∘ π.symm) k σ) * w k σ
  have hcontraction (k : Shell n) :
      (∑ σ : Spins n, conj (symmetrize (productSector f) k σ) * w k σ) =
        (∑ π : Equiv.Perm (Fin n), read π k) / (n.factorial : ℂ) := by
    simp only [symmetrize, product_permutation, map_div₀, map_sum, map_natCast,
      div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div, read]
    rw [Finset.sum_comm]
  unfold sectorInner
  rw [integral_congr_ae (Eventually.of_forall hcontraction), integral_div,
    integral_finsetSum _ (fun π _ => sector_integrable (product_mem (fun j => hf (π.symm j))) hw)]

private theorem permutation_agrees_at {n : ℕ} {ι : Type*} (a : Fin n → ι)
    (π : Equiv.Perm (Fin n)) (j : Fin n)
    (h : ∀ i ∈ Finset.univ.erase j, a (π i) = a i) : a (π j) = a j := by
  let count (i : ι) : ℕ := if i = a j then 1 else 0
  have hsum := Equiv.sum_comp π (count ∘ a)
  simp only [Function.comp_apply] at hsum
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add Finset.univ (fun i => count (a i)) (Finset.mem_univ j)] at hsum
  have herase : (∑ i ∈ Finset.univ.erase j, count (a (π i))) =
      ∑ i ∈ Finset.univ.erase j, count (a i) := by
    exact Finset.sum_congr rfl fun i hi => congrArg count (h i hi)
  rw [herase] at hsum
  have hcount := Nat.add_left_cancel hsum
  simpa [count] using hcount

private theorem weighted_permutation_pair {n : ℕ} {ι : Type*} [DecidableEq ι]
    (ω : Space3 → ℝ) (e : ι → Amp) (he : ∀ i, Amplitude (e i))
    (hw : ∀ i, Amplitude (weightedAmp ω (e i)))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (a : Fin n → ι) (π : Equiv.Perm (Fin n)) :
    sectorInner (productSector (e ∘ a ∘ π)) (weightedSector ω (productSector (e ∘ a))) =
      (∑ j, pairAmp (e (a j)) (weightedAmp ω (e (a j)))) *
        sectorInner (productSector (e ∘ a ∘ π)) (productSector (e ∘ a)) := by
  rw [weighted_product_pair ω (e ∘ a ∘ π) (e ∘ a)
      (fun i => he (a (π i))) (fun i => he (a i)) (fun i => hw (a i)),
    product_inner]
  simp only [Function.comp_apply, ho, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : ∀ i ∈ Finset.univ.erase j, a (π i) = a i
  · have hj' := permutation_agrees_at a π j hj
    rw [hj', ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    simp only [hj', ite_true, mul_one]
  · push Not at hj
    obtain ⟨i, hi, hne⟩ := hj
    have h₁ : (∏ i ∈ Finset.univ.erase j, (if a (π i) = a i then 1 else 0 : ℂ)) = 0 :=
      Finset.prod_eq_zero hi (ite_eq_right hne)
    have h₂ : (∏ i : Fin n, (if a (π i) = a i then 1 else 0 : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hne)
    rw [h₁, h₂, mul_zero, mul_zero]

private theorem weighted_sym_product_pair {n : ℕ} {ι : Type*} [DecidableEq ι]
    (ω : Space3 → ℝ) (e : ι → Amp) (he : ∀ i, Amplitude (e i))
    (hw : ∀ i, Amplitude (weightedAmp ω (e i)))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) (a : Fin n → ι) :
    let w := symmetrize (productSector (e ∘ a))
    sectorInner w (weightedSector ω w) =
      (∑ j, pairAmp (e (a j)) (weightedAmp ω (e (a j)))) * sectorInner w w := by
  have hf : ∀ j, Amplitude ((e ∘ a) j) := fun j => he (a j)
  have hg : ∀ j, Amplitude (weightedAmp ω ((e ∘ a) j)) := fun j => hw (a j)
  have hs := QG.Scalar.Scattering.ordered_symmetrize
    (u := productSector (e ∘ a)) ⟨product_mem hf, product_screen hf⟩
  dsimp only
  rw [weightedSector_symmetrize, QG.Scalar.Scattering.sectorInner_symmetrize_right hs
    (weighted_product_mem ω (e ∘ a) hf hg),
    QG.Scalar.Scattering.sectorInner_symmetrize_right hs (product_mem hf),
    sym_product_left (e ∘ a) _ hf (weighted_product_mem ω (e ∘ a) hf hg),
    sym_product_left (e ∘ a) _ hf (product_mem hf)]
  have hp (π : Equiv.Perm (Fin n)) :
      sectorInner (productSector ((e ∘ a) ∘ π.symm)) (weightedSector ω (productSector (e ∘ a))) =
        (∑ j, pairAmp (e (a j)) (weightedAmp ω (e (a j)))) *
          sectorInner (productSector ((e ∘ a) ∘ π.symm)) (productSector (e ∘ a)) :=
    weighted_permutation_pair ω e he hw ho a π.symm
  simp_rw [hp]
  rw [← Finset.mul_sum, mul_div_assoc]

private theorem weightedSector_smul {n : ℕ} (ω : Space3 → ℝ) (z : ℂ) (g : Sector n) :
    weightedSector ω (z • g) = z • weightedSector ω g := by
  funext k σ
  simp only [weightedSector, Pi.smul_apply, smul_eq_mul]
  ring

/-- On the normalized occupation wave, the first weighted pairing is the
sum of the one-leg means with their literal multiplicities. -/
theorem occupationWave_weighted_pair {ι : Type} [DecidableEq ι]
    (ω : Space3 → ℝ) (e : ι → Amp) (he : ∀ i, Amplitude (e i))
    (hw : ∀ i, Amplitude (weightedAmp ω (e i)))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) (a : ι →₀ ℕ) :
    let w : Sector (occupationList a).length := occupationWave e a
    sectorInner w (weightedSector ω w) =
      (∑ j : Fin (occupationList a).length,
        pairAmp (e ((occupationList a).get j)) (weightedAmp ω (e ((occupationList a).get j)))) *
      sectorInner w w := by
  dsimp only
  unfold occupationWave
  rw [weightedSector_smul]
  simp only [sector_smul_left, sector_smul_right]
  let w := symmetrize (productSector (e ∘ (occupationList a).get))
  let z := occupationNormalization a
  change z * (conj z * sectorInner w (weightedSector ω w)) = _ * (z * (conj z * sectorInner w w))
  rw [weighted_sym_product_pair ω e he hw ho (occupationList a).get]
  ring

private theorem weightedSector_screen {n : ℕ} (ω : Space3 → ℝ) (u : Sector n)
    (hu : ∀ᵐ k ∂volume, ∀ i j, Screen (k j) fun σ => u k (Function.update i j σ)) :
    ∀ᵐ k ∂volume, ∀ i j, Screen (k j) fun σ => weightedSector ω u k (Function.update i j σ) := by
  filter_upwards [hu] with k hk i j
  exact screen_smul _ (hk i j)

set_option maxHeartbeats 1000000 in
private theorem occupation_weighted_valid {ι : Type} (ω : Space3 → ℝ) (e : ι → Amp)
    (he : ∀ i, Amplitude (e i)) (hw : ∀ i, Amplitude (weightedAmp ω (e i))) (a : ι →₀ ℕ) :
    let w : Sector (occupationList a).length := occupationWave e a
    SymmetricSector (weightedSector ω w) := by
  let n := (occupationList a).length
  let f (j : Fin n) := e ((occupationList a).get j)
  let w := productSector f
  have hf (j : Fin n) : Amplitude (f j) := he _
  have hg (j : Fin n) : Amplitude (weightedAmp ω (f j)) := hw _
  have hvalid := QG.Scalar.Scattering.ordered_symmetrize
    (u := weightedSector ω w) ⟨weighted_product_mem ω f hf hg,
      weightedSector_screen ω w (product_screen hf)⟩
  dsimp only
  unfold occupationWave
  rw [weightedSector_smul, weightedSector_symmetrize]
  change SymmetricSector (occupationNormalization a • symmetrize (weightedSector ω w))
  refine ⟨fun σ => (hvalid.1 σ).const_smul (occupationNormalization a), fun π => ?_, ?_⟩
  · filter_upwards [hvalid.2.1 π] with k hk σ
    exact congrArg (occupationNormalization a * ·) (hk σ)
  · filter_upwards [hvalid.2.2] with k hk σ j
    exact screen_smul (occupationNormalization a) (hk σ j)

private theorem occupationList_sum {ι : Type} (a : ι →₀ ℕ) (z : ι → ℂ) :
    (∑ j : Fin (occupationList a).length, z ((occupationList a).get j)) =
      a.sum (fun i n => n • z i) := by
  rw [← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get,
    ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList,
    Finsupp.toMultiset_map, Finsupp.sum_toMultiset,
    Finsupp.sum_mapDomain_index (h := fun (z : ℂ) (n : ℕ) => n • z)
      (fun _ => zero_nsmul _) (fun _ => add_nsmul _)]


private theorem occupationList_count {ι : Type} [DecidableEq ι] (a : ι →₀ ℕ) (z : ι) :
    (∑ i : Fin (occupationList a).length, (if (occupationList a).get i = z then 1 else 0 : ℕ)) =
      a z := by
  have h := occupationList_sum a (fun i => if i = z then (1 : ℂ) else 0)
  rw [Finsupp.sum_eq_single z] at h
  · have h' : (∑ i : Fin (occupationList a).length,
        (if (occupationList a).get i = z then 1 else 0 : ℂ)) = (a z : ℂ) := by simpa using h
    exact_mod_cast h'
  · intro i _ hi
    simp [hi]
  · simp

/-- If two words differ only in a set where the frequency Gram is diagonal,
a one-leg frequency insertion has zero pairing between distinct words. -/
private theorem occupationWave_weighted_offdiag {ι : Type} [DecidableEq ι]
    (ω : Space3 → ℝ) (e : ι → Amp) (he : ∀ i, Amplitude (e i))
    (hw : ∀ i, Amplitude (weightedAmp ω (e i)))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (A : Set ι) (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → pairAmp (e i) (weightedAmp ω (e j)) = 0)
    {a b : ι →₀ ℕ} (hne : a ≠ b) (hcount : ∀ i ∉ A, a i = b i)
    (hsize : (occupationList a).length = (occupationList b).length) :
    sectorInner (cast (congrArg Sector hsize) (occupationWave e a)) (weightedSector ω (occupationWave e b)) = 0 := by
  let n := (occupationList b).length
  let l : Fin n → ι := fun i => (occupationList a).get (Fin.cast hsize.symm i)
  let r : Fin n → ι := (occupationList b).get
  have cast_product {m N : ℕ} (h : m = N) (q : Fin m → Amp) (z : ℂ) :
      cast (congrArg Sector h) (z • symmetrize (productSector q)) =
        z • symmetrize (productSector (fun j => q (Fin.cast h.symm j))) := by
    subst N
    rfl
  have hcast : cast (congrArg Sector hsize) (occupationWave e a) =
      occupationNormalization a • symmetrize (productSector (e ∘ l)) :=
    cast_product hsize (fun i => e ((occupationList a).get i)) (occupationNormalization a)
  have hright : occupationWave e b =
      occupationNormalization b • symmetrize (productSector (e ∘ r)) := rfl
  rw [hcast, hright, weightedSector_smul, sector_smul_left, sector_smul_right]
  apply mul_eq_zero_of_right
  apply mul_eq_zero_of_right
  have hl : ∀ j, Amplitude ((e ∘ l) j) := fun j => he (l j)
  have hr : ∀ j, Amplitude ((e ∘ r) j) := fun j => he (r j)
  have hwr : ∀ j, Amplitude (weightedAmp ω ((e ∘ r) j)) := fun j => hw (r j)
  have hsym := QG.Scalar.Scattering.ordered_symmetrize
    (u := productSector (e ∘ l)) ⟨product_mem hl, product_screen hl⟩
  rw [weightedSector_symmetrize, QG.Scalar.Scattering.sectorInner_symmetrize_right hsym
    (weighted_product_mem ω (e ∘ r) hr hwr),
    sym_product_left (e ∘ l) _ hl (weighted_product_mem ω (e ∘ r) hr hwr)]
  refine (congrArg (fun z : ℂ => z / n.factorial) ?_).trans (zero_div _)
  apply Finset.sum_eq_zero
  intro π _
  rw [weighted_product_pair ω ((e ∘ l) ∘ π.symm) (e ∘ r)
    (fun j => he (l (π.symm j))) hr hwr]
  apply Finset.sum_eq_zero
  intro j _
  simp only [Function.comp_apply, ho]
  by_cases hj : ∀ i ∈ Finset.univ.erase j, l (π.symm i) = r i
  · have hsum (z : ι) :
        a z + (if r j = z then 1 else 0 : ℕ) = b z + (if l (π.symm j) = z then 1 else 0) := by
      have hA :
          (∑ i : Fin n, (if l (π.symm i) = z then 1 else 0 : ℕ)) = a z := by
        rw [Equiv.sum_comp π.symm (fun i => (if l i = z then 1 else 0 : ℕ))]
        change (∑ i : Fin n, (if (occupationList a).get (Fin.cast hsize.symm i) = z then 1 else 0 : ℕ)) = _
        have hcastSum := Equiv.sum_comp (finCongr hsize.symm) (fun i =>
          (if (occupationList a).get i = z then 1 else 0 : ℕ))
        exact hcastSum.trans (occupationList_count a z)
      have hB :
          (∑ i : Fin n, (if r i = z then 1 else 0 : ℕ)) = b z := occupationList_count b z
      rw [← hA, ← hB, ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
        ← Finset.sum_erase_add Finset.univ (fun i => (if r i = z then 1 else 0 : ℕ))
          (Finset.mem_univ j)]
      rw [show (∑ i ∈ Finset.univ.erase j, (if l (π.symm i) = z then 1 else 0 : ℕ)) =
        ∑ i ∈ Finset.univ.erase j, (if r i = z then 1 else 0 : ℕ) from
          Finset.sum_congr rfl fun i hi => by rw [hj i hi]]
      omega
    have hdiff : l (π.symm j) ≠ r j := by
      intro h
      apply hne
      ext z
      exact Nat.add_right_cancel (by simpa only [h] using hsum z)
    have hleft : l (π.symm j) ∈ A := by
      by_contra hz
      have hc := hsum (l (π.symm j))
      simp only [hdiff.symm, ite_true, ite_false, hcount _ hz] at hc
      omega
    have hright : r j ∈ A := by
      by_contra hz
      have hc := hsum (r j)
      simp only [hdiff, ite_true, ite_false, hcount _ hz] at hc
      omega
    rw [hd _ hleft _ hright hdiff, zero_mul]
  · push Not at hj
    obtain ⟨i, hi, hneq⟩ := hj
    rw [Finset.prod_eq_zero hi (ite_eq_right hneq), mul_zero]


private theorem occupation_graph_image {K : Hilbert} (S : Sectors K) {ι : Type} [DecidableEq ι]
    (e : ι → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hbar : ℝ) (hw : ∀ i, Amplitude (weightedAmp (fun k => hbar * ‖k‖) (e i))) (a : ι →₀ ℕ) :
    let ω (k : Space3) := hbar * ‖k‖
    let v := visitOccupationVector S e he ho a
    ∃ w, Graph (S.fock hbar).energy.operator v w ∧
      S.wave (occupationList a).length w =ᵐ[volume] weightedSector ω (occupationWave e a) ∧
      ∀ j, j ≠ (occupationList a).length → S.wave j w =ᵐ[volume] 0 := by
  let ω (k : Space3) : ℝ := hbar * ‖k‖
  let v := visitOccupationVector S e he ho a
  let n := (occupationList a).length
  have hv := occupationWave_representatives S e he ho a
  obtain ⟨w, hw₀, hwZero⟩ := QG.Scalar.Fields.single_sector S (occupation_weighted_valid ω e he hw a)
  refine ⟨w, ?_, hw₀, hwZero⟩
  change Graph (S.fock hbar).energy.operator v w
  rw [Spectrum.operator, S.energy_graph (by fun_prop)]
  intro j
  by_cases hj : j = n
  · subst j
    dsimp only [n]
    filter_upwards [hv.1, hw₀] with k hkv hkw
    rw [hkv, hkw]
    funext σ
    simp only [weightedSector, freeTotal_time, Complex.ofReal_sum, Pi.smul_apply, smul_eq_mul, ω]
  · filter_upwards [hv.2 j hj, hwZero j hj] with k hkv hkw
    rw [hkv, hkw]
    simp

private theorem occupationWave_representative_cast {K : Hilbert} (S : Sectors K)
    {ι : Type} [DecidableEq ι] (e : ι → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (a : ι →₀ ℕ) {n : ℕ} (hn : (occupationList a).length = n) :
    S.wave n (visitOccupationVector S e he ho a) =ᵐ[volume]
      cast (congrArg Sector hn) (occupationWave e a) := by
  subst n
  exact (occupationWave_representatives S e he ho a).1

private theorem occupation_graph_pair {K : Hilbert} (S : Sectors K) {ι : Type} [DecidableEq ι]
    (e : ι → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hbar : ℝ) (hw : ∀ i, Amplitude (weightedAmp (fun k => hbar * ‖k‖) (e i)))
    (A : Set ι) (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      pairAmp (e i) (weightedAmp (fun k => hbar * ‖k‖) (e j)) = 0)
    {a b : ι →₀ ℕ} (hcount : ∀ i ∉ A, a i = b i)
    {w : K.E} (hg : Graph (S.fock hbar).energy.operator (visitOccupationVector S e he ho b) w) :
    ⟪visitOccupationVector S e he ho a, w⟫_ℂ =
      (if a = b then 1 else 0) *
        b.sum (fun i n => n • pairAmp (e i) (weightedAmp (fun k => hbar * ‖k‖) (e i))) := by
  let ω (k : Space3) := hbar * ‖k‖
  obtain ⟨w', hg', hw', hwZero⟩ := occupation_graph_image S e he ho hbar hw b
  rw [QG.Spectral.graphUnique hg hg', QG.Scalar.Fields.sector_only_pairing S hwZero]
  by_cases hab : a = b
  · subst a
    have hv := occupationWave_representatives S e he ho b
    have hunit : sectorInner (occupationWave e b) (occupationWave e b) = 1 := by
      rw [← sectorInner_congr hv.1 hv.1, ← QG.Scalar.Fields.sector_only_pairing S hv.2,
        visitOccupationVector_inner, ite_eq_left rfl]
    rw [sectorInner_congr hv.1 hw', occupationWave_weighted_pair ω e he hw ho b, hunit, mul_one,
      occupationList_sum b (fun i => pairAmp (e i) (weightedAmp ω (e i))), ite_eq_left rfl, one_mul]
  · rw [ite_eq_right hab, zero_mul]
    by_cases h : (occupationList a).length = (occupationList b).length
    · rw [sectorInner_congr (occupationWave_representative_cast S e he ho a h) hw']
      exact occupationWave_weighted_offdiag ω e he hw ho A hd hab hcount h
    · rw [sectorInner_congr ((occupationWave_representatives S e he ho a).2 _ (Ne.symm h)) hw']
      simp [sectorInner]

private theorem occupation_graph_sum {K : Hilbert} (T : PartialOp K) {κ : Type}
    (I : Finset κ) (v w : κ → K.E) (z : κ → ℂ) (h : ∀ i ∈ I, Graph T (v i) (w i)) :
    Graph T (∑ i ∈ I, z i • v i) (∑ i ∈ I, z i • w i) := by
  apply Recognition.graphMem.mpr
  have hs := T.graph.sum_mem (fun i hi =>
    T.graph.smul_mem (z i) (Recognition.graphMem.mp (h i hi)))
  convert hs using 1
  ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_mk]

/-- A finite packet in occupation modes has the common diagonal frequency
mean whenever the variable counts lie in a set with diagonal frequency Gram. -/
theorem occupationPacket_firstMoment {K : Hilbert} (S : Sectors K) {ι κ : Type} [DecidableEq ι]
    (e : ι → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hbar : ℝ) (hw : ∀ i, Amplitude (weightedAmp (fun k => hbar * ‖k‖) (e i)))
    (A : Set ι) (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      pairAmp (e i) (weightedAmp (fun k => hbar * ‖k‖) (e j)) = 0)
    (I : Finset κ) (a : κ → ι →₀ ℕ) (z : κ → ℂ) (p : ℝ)
    (hcount : ∀ j ∈ I, ∀ k ∈ I, ∀ i ∉ A, a j i = a k i)
    (hprice : ∀ j ∈ I, (a j).sum (fun i n =>
      n • pairAmp (e i) (weightedAmp (fun k => hbar * ‖k‖) (e i))) = (p : ℂ)) :
    let v := ∑ j ∈ I, z j • visitOccupationVector S e he ho (a j)
    let ν := (S.fock hbar).energy.law v
    Integrable id ν ∧ firstMoment ν id = p * (⟪v,v⟫_ℂ).re := by
  let v (j : κ) := visitOccupationVector S e he ho (a j)
  choose w hg using fun j => (occupation_graph_image S e he ho hbar hw (a j)).imp fun _ h => h.1
  have hgraph := occupation_graph_sum _ I v w z (fun j _ => hg j)
  have hpair (j) (hj : j ∈ I) (k) (hk : k ∈ I) :
      ⟪v j, w k⟫_ℂ = ⟪v j, v k⟫_ℂ * (p : ℂ) := by
    rw [occupation_graph_pair S e he ho hbar hw A hd (hcount j hj k hk) (hg k),
      hprice k hk, visitOccupationVector_inner]
  refine ⟨QG.Spectral.firstMoment hgraph, ?_⟩
  change (∫ t, t ∂(S.fock hbar).energy.law (∑ j ∈ I, z j • v j)) = _
  rw [← QG.Spectral.operatorPair hgraph]
  have hfull :
      ⟪∑ j ∈ I, z j • v j, ∑ j ∈ I, z j • w j⟫_ℂ =
        ⟪∑ j ∈ I, z j • v j, ∑ j ∈ I, z j • v j⟫_ℂ * (p : ℂ) := by
    simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hpair j hj k hk]
    ring
  rw [hfull, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]

/-- The first physical energy moment of one normalized finite occupation in
orthogonal modes. The weighted-amplitude premise holds for bounded bands. -/
theorem occupation_firstMoment {K : Hilbert} (S : Sectors K) {ι : Type} [DecidableEq ι]
    (e : ι → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hbar : ℝ) (hw : ∀ i, Amplitude (weightedAmp (fun k => hbar * ‖k‖) (e i))) (a : ι →₀ ℕ) :
    let v := visitOccupationVector S e he ho a
    let ν := (S.fock hbar).energy.law v
    Integrable id ν ∧ firstMoment ν id =
      a.sum fun i n => n * (pairAmp (e i) (weightedAmp (fun k => hbar * ‖k‖) (e i))).re := by
  let v := visitOccupationVector S e he ho a
  obtain ⟨w, hg, -, -⟩ := occupation_graph_image S e he ho hbar hw a
  have hpair := occupation_graph_pair S e he ho hbar hw (∅ : Set ι) (by simp)
    (a := a) (b := a) (fun _ _ => rfl) hg
  rw [ite_eq_left rfl, one_mul] at hpair
  refine ⟨QG.Spectral.firstMoment hg, ?_⟩
  change (∫ t, t ∂(S.fock hbar).energy.law v) = _
  rw [← QG.Spectral.operatorPair hg, hpair]
  simp only [Finsupp.sum, Complex.re_sum, nsmul_eq_mul, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero]

section TimedModes

open private visit_length_pos physical_mode_pair from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes

private def radialWeighted (f : Wave) : Wave := fun ζ => (ζ : ℂ) * f ζ

private theorem radialWeighted_support (f : Wave) : tsupport (radialWeighted f) ⊆ tsupport f := by
  apply closure_mono
  intro ζ h hzero
  exact h (by simp [radialWeighted, hzero])

private theorem radialWeighted_valid {f : Wave} (hf : positiveBand f) :
    positiveBand (radialWeighted f) :=
  ⟨fun n => Complex.ofRealCLM.contDiff.mul (hf.1 n),
    hf.2.1.of_isClosed_subset isClosed_closure (radialWeighted_support f),
    (radialWeighted_support f).trans hf.2.2⟩

private theorem frequencyWave_eq (c : Constants) {s : IdleLaw.Setting} (H : Harmonics)
    (d : Mesh s) (i : Bin) (m : ℤ) :
    weightedAmp (frequency c) (IdleLaw.wave c H d i m) =
      dilate c.length (mode H i.1 (radialWeighted (port d i.2 m))) := by
  funext k σ
  have hlength : ‖c.length • k‖ = frequency c k := by
    simp [frequency, norm_smul, abs_of_pos (visit_length_pos c)]
  simp only [weightedAmp, IdleLaw.wave, dilate, mode, radialWeighted, hlength]
  ring

/-- Multiplication by the physical frequency preserves each timed mode's
amplitude domain. -/
theorem visitWave_frequency_valid (c : Constants) {s : IdleLaw.Setting} (H : Harmonics)
    (d : Mesh s) (hs : 0 < spacing s) (i : Bin) (hi : 0 < i.2) (m : ℤ) :
    Amplitude (weightedAmp (frequency c) (IdleLaw.wave c H d i m)) := by
  rw [frequencyWave_eq]
  exact dilate_valid (visit_length_pos c) (QG.Scalar.Evaporation.positiveBand_mode_valid H i.1
    (radialWeighted_valid (visitPort_positiveBand d hs hi m)))

private theorem port_radialWeighted_self {s : IdleLaw.Setting} (d : Mesh s)
    (hs : 0 < spacing s) {j : ℕ} (hj : 0 < j) (m : ℤ) :
    waveGram (port d j m) (radialWeighted (port d j m)) = IdleLaw.mass s j := by
  let f := port d j m
  let density (t : ℝ) := ‖f t‖ ^ 2
  let center := IdleLaw.mass s j
  have hf : positiveBand f := visitPort_positiveBand d hs hj m
  have hcont : Continuous density := (hf.1 0).continuous.norm.pow 2
  have hc : HasCompactSupport density := hf.2.1.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  have hz (t : ℝ) (ht : t ∉ Set.Ioi (0 : ℝ)) : f t = 0 := by
    by_contra! hne
    exact ht (hf.2.2 (subset_tsupport _ hne))
  have hunrestricted (g : ℝ → ℝ) :
      (∫ t in Set.Ioi (0 : ℝ), g t * density t) = ∫ t, g t * density t := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      by_cases ht : t ∈ Set.Ioi (0 : ℝ) <;> simp [ht, density, hz]
  have hpair (g : Wave) (h : ∀ t, g t = (t : ℂ) * f t) :
      waveGram f g = ((∫ t, t * density t : ℝ) : ℂ) := by
    unfold waveGram
    rw [← hunrestricted (fun t => t), ← integral_complex_ofReal]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      change conj (f t) * g t = ((t * density t : ℝ) : ℂ)
      rw [h t, mul_left_comm, Complex.conj_mul']
      simp only [density, Complex.ofReal_mul, Complex.ofReal_pow]
  have hnorm : (∫ t, density t) = 1 := by
    have hu : waveGram f f = 1 := by simpa [f] using visitPort_same_bin d hs hj m m
    rw [waveGram] at hu
    simp_rw [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal] at hu
    have ht : (∫ t in Set.Ioi (0 : ℝ), density t) = 1 := by exact_mod_cast hu
    simpa only [one_mul] using (hunrestricted (fun _ => 1)).symm.trans (by simpa using ht)
  have hcenter : (∫ t, (t - center) * density t) = 0 := by
    let g (t : ℝ) := (t - center) * density t
    rw [← integral_add_right_eq_self g center]
    simpa only [g, density, f, center, add_sub_cancel_right, add_comm] using
      PartnerHistory.centeredPortMoment d j m
  have hw : Integrable (fun t => t * density t) :=
    (continuous_id.mul hcont).integrable_of_hasCompactSupport (hc.mul_left)
  have hden : Integrable density := hcont.integrable_of_hasCompactSupport hc
  have hmul : (∫ t, t * density t) = center := by
    simp_rw [sub_mul] at hcenter
    rw [integral_sub hw (hden.const_mul center), integral_const_mul, hnorm, mul_one] at hcenter
    exact sub_eq_zero.mp hcenter
  exact (hpair _ fun _ => rfl).trans (congrArg Complex.ofReal hmul)

/-- A timed physical mode has mean frequency equal to its radial port
centre, uniformly in the integer slot. -/
theorem visitWave_frequency_self (c : Constants) {s : IdleLaw.Setting} (H : Harmonics)
    (d : Mesh s) (hs : 0 < spacing s) (i : Bin) (hi : 0 < i.2) (m : ℤ) :
    pairAmp (IdleLaw.wave c H d i m) (weightedAmp (frequency c) (IdleLaw.wave c H d i m)) =
      IdleLaw.mass s i.2 := by
  rw [frequencyWave_eq, IdleLaw.wave, dilate_pair (visit_length_pos c),
    physical_mode_pair H i.1 i.1 (visitPort_positiveBand d hs hi m)
      (radialWeighted_valid (visitPort_positiveBand d hs hi m)),
    ite_eq_left rfl, mul_one, port_radialWeighted_self d hs hi m]

/-- On a common slot the frequency pairing is diagonal, by angular
orthogonality within a band and disjoint radial supports across bands. -/
theorem visitWave_frequency_same_slot (c : Constants) {s : IdleLaw.Setting} (H : Harmonics)
    (d : Mesh s) (hs : 0 < spacing s) (i j : Bin) (hi : 0 < i.2) (hj : 0 < j.2) (m : ℤ) :
    pairAmp (IdleLaw.wave c H d i m) (weightedAmp (frequency c) (IdleLaw.wave c H d j m)) =
      if i = j then (IdleLaw.mass s i.2 : ℂ) else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, visitWave_frequency_self c H d hs i hi m]
  rw [ite_eq_right h, frequencyWave_eq, IdleLaw.wave, dilate_pair (visit_length_pos c),
    physical_mode_pair H i.1 j.1 (visitPort_positiveBand d hs hi m)
      (radialWeighted_valid (visitPort_positiveBand d hs hj m))]
  by_cases ha : i.1 = j.1
  · have hb : i.2 ≠ j.2 := fun hh => h (Prod.ext ha hh)
    rw [ite_eq_left ha, mul_one, waveGram]
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun t => by
      by_cases ht : port d i.2 m t = 0
      · simp [ht]
      · have ht' : port d j.2 m t = 0 := by
          by_contra! hne
          exact Set.disjoint_left.mp (visitPort_disjoint d hs hb m m)
            (subset_tsupport _ ht) (subset_tsupport _ hne)
        simp [radialWeighted, ht']
  · rw [ite_eq_right ha, mul_zero]

end TimedModes

section ActualHistory

open private historyWord historySlot historyMode historyMode_valid historyMode_gram
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerHistoryColumns
open private slotOccupation positiveBinEmbedding from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

private theorem actualEnergy_law {c : Constants} (x : Realized c) (v : x.H.E) :
    x.F.energy.law v = ((visitSectors x).fock c.hbar).energy.law v := by
  let A := x.F.energy
  let B := ((visitSectors x).fock c.hbar).energy
  let := A.finite v
  let := B.finite v
  apply Measure.ext
  intro E hE
  have hp : A.P E v = B.P E v := by
    change x.F.energy.P E v = ((visitSectors x).fock c.hbar).energy.P E v
    rw [x.F.totalEnergy E hE, ((visitSectors x).fock c.hbar).totalEnergy E hE]
    apply (visitSectors x).ext
    intro n
    have hm : MeasurableSet ((Prod.fst : ℝ × Space3 → ℝ) ⁻¹' E) := measurable_fst hE
    filter_upwards [x.F.particles _ hm n v, ((visitSectors x).fock c.hbar).particles _ hm n v]
      with k hA hB
    exact hA.trans hB.symm
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (A.law v).real E = (B.law v).real E
  rw [A.mass v E hE, B.mass v E hE, hp]

private theorem mass_pos (c : Constants) : 0 < c.mass :=
  Real.sqrt_pos.2 (div_pos c.quantum c.gravity)

private theorem frequency_mul_mass (c : Constants) (k : Space3) :
    c.hbar * ‖k‖ = c.mass * frequency c k := by
  have h := QG.Scalar.Fields.freeTotal_div_mass c (fun _ : Fin 1 => k)
  simp only [freeTotal_time, sumEnergy, Fin.sum_univ_one, id_eq] at h
  exact ((div_eq_iff (mass_pos c).ne').mp h).trans (mul_comm _ _)

private theorem weightedAmp_mass (c : Constants) (f : Amp) :
    weightedAmp (fun k => c.hbar * ‖k‖) f = (c.mass : ℂ) • weightedAmp (frequency c) f := by
  funext k σ
  simp only [weightedAmp, Pi.smul_apply, smul_eq_mul, frequency_mul_mass, Complex.ofReal_mul, mul_assoc]

/-- The exact mean in the canonical units `e / c.mass` of the actual free
Fock energy of a normalized finite occupation. -/
theorem actualOccupation_mean {c : Constants} (x : Realized c) {ι : Type} [DecidableEq ι]
    (e : ι → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (hw : ∀ i, Amplitude (weightedAmp (frequency c) (e i))) (a : ι →₀ ℕ) :
    let v := visitOccupationVector (visitSectors x) e he ho a
    let ν := x.F.energy.law v
    Integrable (fun t => t / c.mass) ν ∧ firstMoment ν (fun t => t / c.mass) =
      a.sum fun i n => n * (pairAmp (e i) (weightedAmp (frequency c) (e i))).re := by
  let v := visitOccupationVector (visitSectors x) e he ho a
  have hw' (i : ι) : Amplitude (weightedAmp (fun k => c.hbar * ‖k‖) (e i)) := by
    rw [weightedAmp_mass]
    exact amplitude_smul _ (hw i)
  obtain ⟨hi, hm⟩ := occupation_firstMoment (visitSectors x) e he ho c.hbar hw' a
  change Integrable (fun t => t / c.mass) (x.F.energy.law v) ∧ _
  rw [actualEnergy_law x v]
  refine ⟨hi.div_const _, ?_⟩
  unfold firstMoment at hm ⊢
  change (∫ t, t ∂((visitSectors x).fock c.hbar).energy.law v) = _ at hm
  rw [integral_div, hm]
  simp only [weightedAmp_mass, pair_smul_right, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Finsupp.sum]
  have hfactor : ∀ i : ι,
      (a i : ℝ) * (c.mass * (pairAmp (e i) (weightedAmp (frequency c) (e i))).re) =
        c.mass * ((a i : ℝ) * (pairAmp (e i) (weightedAmp (frequency c) (e i))).re) := by
    intro i
    ring
  simp_rw [hfactor, ← Finset.mul_sum, mul_div_cancel_left₀ _ (mass_pos c).ne']

private theorem visitWord_price {s : IdleLaw.Setting} (u : VisitSlotWord) :
    (visitPositiveOccupation u).sum (fun i n => n * IdleLaw.mass s i.val.2) =
      IdleLaw.mass s (index u.val) := by
  have h := congrArg Subtype.val (slotOccupation.left_inv u)
  change Finsupp.embDomain positiveBinEmbedding (visitPositiveOccupation u) = u.val at h
  have hsum := Finsupp.sum_embDomain (v := visitPositiveOccupation u) (f := positiveBinEmbedding)
    (g := fun (i : Bin) (n : ℕ) => (n : ℝ) * IdleLaw.mass s i.2)
  change ((visitPositiveOccupation u).embDomain positiveBinEmbedding).sum
    (fun (i : Bin) (n : ℕ) => (n : ℝ) * IdleLaw.mass s i.2) = _ at hsum
  rw [h] at hsum
  calc
    _ = u.val.sum (fun (i : Bin) (n : ℕ) => (n : ℝ) * IdleLaw.mass s i.2) := hsum.symm
    _ = _ := by
      simp only [Finsupp.sum, index, IdleLaw.mass, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring

private theorem historyWord_price {s : IdleLaw.Setting} (N : ℕ) (u : ℕ → VisitSlotWord) :
    (historyWord u N).sum (fun i n => n * IdleLaw.mass s i.1.val.2) =
      ∑ j ∈ Finset.range N, IdleLaw.mass s (index (u j).val) := by
  rw [historyWord, ← Finsupp.sum_finsetSum_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_mul])]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.sum_embDomain]
  exact visitWord_price (u j)

/-- The literal finite ordinary history has the sum of its timed port prices
as first moment of the actual ordinary free-energy law. -/
theorem physicalHistory_mean {c : Constants} (x : Realized c) {s : IdleLaw.Setting}
    (H : Harmonics) (d : Mesh s) (hs : 0 < spacing s) (N : ℕ) (u : ℕ → VisitSlotWord) :
    let ν := x.F.energy.law (physicalHistory x H d hs N u)
    Integrable (fun t => t / c.mass) ν ∧ firstMoment ν (fun t => t / c.mass) =
      ∑ j ∈ Finset.range N, IdleLaw.mass s (index (u j).val) := by
  have h := actualOccupation_mean x (historyMode (c := c) H d)
    (historyMode_valid (c := c) H d hs) (historyMode_gram (c := c) H d hs)
    (fun i => visitWave_frequency_valid c H d hs i.1.val i.1.property i.2) (historyWord u N)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← historyWord_price (s := s) N u]
  apply Finset.sum_congr rfl
  intro i _
  change (↑(historyWord u N i) : ℝ) * (pairAmp (IdleLaw.wave c H d i.1.val i.2)
    (weightedAmp (frequency c) (IdleLaw.wave c H d i.1.val i.2))).re = _
  rw [visitWave_frequency_self c H d hs i.1.val i.1.property i.2, Complex.ofReal_re]

end ActualHistory


section ActualPartner

open private TimedBin historyWord historySlot historyMode historyMode_valid historyMode_gram
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerHistoryColumns
open private slotOccupation positiveBinEmbedding from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

private theorem visitPositiveOccupation_apply (u : VisitSlotWord) (i : VisitPositiveBin) :
    visitPositiveOccupation u i = u.val i.val :=
  Finsupp.comapDomain_apply positiveBinEmbedding u.val positiveBinEmbedding.injective.injOn i
open private partnerCoefficients partnerCoefficients_support
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerOutgoingFrame
open private center_mem_partnerPort encoded_mem_usedWords from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAppend

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier} {s : IdleLaw.Setting}
  {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  (P : PartnerPorts.Data x H F d D)

private def partnerTimedWord (a : ℕ) (w : IdleLaw.Word) : TimedBin →₀ ℕ :=
  if hw : w ∈ P.usedWords then
    (visitPositiveOccupation ⟨w, partnerUsedWords_positive P w hw⟩).embDomain (historySlot a)
  else 0

private theorem partnerTimedWord_support (a : ℕ) (w : IdleLaw.Word)
    {i : TimedBin} (hi : i ∈ (partnerTimedWord P a w).support) :
    i.2 = -(a : ℤ) ∧ i.1.val.2 ∈ P.lines := by
  unfold partnerTimedWord at hi
  split at hi
  next hw =>
    rw [Finsupp.support_embDomain] at hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    have hj' := Finsupp.mem_support_iff.mp hj
    rw [visitPositiveOccupation_apply] at hj'
    exact ⟨rfl, P.usedLines w hw _ (Finsupp.mem_support_iff.mpr hj')⟩
  next => simp at hi

private theorem historyWord_support_line (N : ℕ) (u : ℕ → VisitSlotWord)
    (hu : ∀ k < N, PartnerWalk.disjointLines P (u k).val)
    {i : TimedBin} (hi : i ∈ (historyWord u N).support) : i.1.val.2 ∉ P.lines := by
  intro hline
  apply (Finsupp.mem_support_iff.mp hi)
  unfold historyWord
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  by_contra! hn
  have hn' := Finsupp.mem_support_iff.mpr hn
  rw [Finsupp.support_embDomain] at hn'
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hn'
  have hj' := Finsupp.mem_support_iff.mp hj
  rw [visitPositiveOccupation_apply] at hj'
  have hdis := hu k (Finset.mem_range.mp hk) j.val (Finsupp.mem_support_iff.mpr hj') j.val.2 hline
  exact Set.disjoint_left.mp hdis (center_mem_partnerPort (d := d) j.val.2)
    (center_mem_partnerPort (d := d) j.val.2)

private def combinedOccupation (N : ℕ) (u : ℕ → VisitSlotWord) (a : ℕ)
    (w : IdleLaw.Word) : TimedBin →₀ ℕ :=
  historyWord u N + partnerTimedWord P a w

private def combinedVector (N : ℕ) (u : ℕ → VisitSlotWord) (a : ℕ)
    (w : IdleLaw.Word) : x.H.E :=
  visitOccupationVector (visitSectors x) (historyMode (c := c) H d)
    (historyMode_valid (c := c) H d P.spacingPositive)
    (historyMode_gram (c := c) H d P.spacingPositive) (combinedOccupation P N u a w)

private theorem combinedVector_read (N : ℕ) (u : ℕ → VisitSlotWord)
    (hu : ∀ k < N, PartnerWalk.disjointLines P (u k).val) (a : ℕ)
    (w : IdleLaw.Word) (hw : w ∈ P.usedWords) (f : Amp) (hf : Amplitude f) :
    ⟪x.F.expVec f, combinedVector P N u a w⟫_ℂ =
      ⟪x.F.expVec f, physicalHistory x H d P.spacingPositive N u⟫_ℂ *
        conj (PartnerPorts.wordOverlap c H d (-(a : ℤ)) w f) := by
  have hd : Disjoint (historyWord u N).support (partnerTimedWord P a w).support := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact historyWord_support_line P N u hu hi (partnerTimedWord_support P a w hj).2
  rw [combinedVector, ← visitSectors_expVec x f hf,
    visitOccupationVector_coherent _ _ _ _ _ hf, physicalHistory,
    visitOccupationVector_coherent _ _ _ _ _ hf]
  unfold combinedOccupation visitOccupationCoefficient
  change conj (Finsupp.prod (_ + _) _) = _
  rw [Finsupp.prod_add_index_of_disjoint hd, map_mul, partnerTimedWord, dite_eq_left hw,
    Finsupp.prod_embDomain]
  congr 1
  exact congrArg (starRingEnd ℂ) (visitPositiveOccupation_prod
    ⟨w, partnerUsedWords_positive P w hw⟩ (fun i => pairAmp (IdleLaw.wave c H d i (-(a : ℤ))) f))

private theorem combinedVector_packet (K : Hilbert) (J : Split x.H x.H K)
    (N : ℕ) (u : ℕ → VisitSlotWord) (hu : ∀ k < N, PartnerWalk.disjointLines P (u k).val)
    (a : ℕ) (j : D.Index) :
    physicalPartnerHistory P J P.spacingPositive N u a j =
      Finsupp.linearCombination ℂ (combinedVector P N u a) (partnerCoefficients P j) := by
  have htotal : Total (fun f : ValidAmp => x.F.expVec f.val) := by
    rw [totalSpan, coherent_range]
    exact x.F.total
  apply eqByTotal htotal
  rintro ⟨f, hf⟩
  rw [physicalPartnerHistory_product P J P.spacingPositive N u hu a j _ hf,
    P.expansion _ j f hf]
  unfold partnerCoefficients Finsupp.sum
  rw [map_sum, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have hr (σ : Equiv.Perm (Fin 3)) := combinedVector_read P N u hu a _
    (encoded_mem_usedWords P j τ hτ σ) f hf
  by_cases hsign : j.2.1 = true
  · simp only [PartnerPorts.signedOverlap, ite_eq_left hsign, map_smul, map_sum,
      Finsupp.linearCombination_single, inner_smul_right, inner_sum, hr]
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  · simp only [PartnerPorts.signedOverlap, ite_eq_right hsign,
      Finsupp.linearCombination_single, inner_smul_right, hr]
    ring

private theorem combinedOccupation_price (N : ℕ) (u : ℕ → VisitSlotWord)
    (a : ℕ) (w : IdleLaw.Word) (hw : w ∈ P.usedWords) :
    (combinedOccupation P N u a w).sum (fun i n => (n : ℝ) * IdleLaw.mass s i.1.val.2) =
      PartnerHistory.price d N (fun k => (u k).val) := by
  unfold combinedOccupation PartnerHistory.price
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul]),
    historyWord_price N u, partnerTimedWord, dite_eq_left hw, Finsupp.sum_embDomain]
  exact congrArg (_ + ·) ((visitWord_price (s := s) ⟨w, partnerUsedWords_positive P w hw⟩).trans
    (P.price w hw))

/-- The literal ordinary history with its first-crossing packet has the
canonical augmented price as the first mean of the installed Fock energy. -/
theorem physicalPartnerHistory_mean {K : Hilbert} (J : Split x.H x.H K)
    (N : ℕ) (u : ℕ → VisitSlotWord) (hu : ∀ k < N, PartnerWalk.disjointLines P (u k).val)
    (a : ℕ) (j : D.Index) :
    let v := physicalPartnerHistory P J P.spacingPositive N u a j
    let ν := x.F.energy.law v
    Integrable (fun t => t / c.mass) ν ∧ firstMoment ν (fun t => t / c.mass) =
      PartnerHistory.price d N (fun k => (u k).val) := by
  let A : Set TimedBin := {i | i.2 = -(a : ℤ) ∧ i.1.val.2 ∈ P.lines}
  let e := historyMode (c := c) H d
  let p := PartnerHistory.price d N (fun k => (u k).val)
  let I := (partnerCoefficients P j).support
  let z := partnerCoefficients P j
  have hvalid (i : TimedBin) : Amplitude (weightedAmp (fun k => c.hbar * ‖k‖) (e i)) := by
    rw [weightedAmp_mass]
    exact amplitude_smul _ (visitWave_frequency_valid c H d P.spacingPositive i.1.val i.1.property i.2)
  have hd (i : TimedBin) (hi : i ∈ A) (k : TimedBin) (hk : k ∈ A) (hik : i ≠ k) :
      pairAmp (e i) (weightedAmp (fun k => c.hbar * ‖k‖) (e k)) = 0 := by
    have hs : i.2 = k.2 := hi.1.trans hk.1.symm
    have hb : i.1.val ≠ k.1.val := fun h => hik (Prod.ext (Subtype.ext h) hs)
    change pairAmp (IdleLaw.wave c H d i.1.val i.2)
      (weightedAmp (fun q => c.hbar * ‖q‖) (IdleLaw.wave c H d k.1.val k.2)) = _
    rw [weightedAmp_mass, pair_smul_right, ← hs,
      visitWave_frequency_same_slot c H d P.spacingPositive i.1.val k.1.val
        i.1.property k.1.property i.2, ite_eq_right hb, mul_zero]
  have hcount (w w' : IdleLaw.Word) (i : TimedBin) (hi : i ∉ A) :
      combinedOccupation P N u a w i = combinedOccupation P N u a w' i := by
    have hz (v : IdleLaw.Word) : partnerTimedWord P a v i = 0 :=
      Finsupp.notMem_support_iff.mp (fun h => hi (partnerTimedWord_support P a v h))
    simp [combinedOccupation, hz]
  have hprice (w : IdleLaw.Word) (hw : w ∈ I) :
      (combinedOccupation P N u a w).sum (fun i n =>
        n • pairAmp (e i) (weightedAmp (fun k => c.hbar * ‖k‖) (e i))) = ((c.mass * p : ℝ) : ℂ) := by
    have hi (i : TimedBin) :
        pairAmp (e i) (weightedAmp (fun k => c.hbar * ‖k‖) (e i)) =
          (c.mass : ℂ) * (IdleLaw.mass s i.1.val.2 : ℂ) := by
      rw [weightedAmp_mass, pair_smul_right]
      exact congrArg ((c.mass : ℂ) * ·)
        (visitWave_frequency_self c H d P.spacingPositive i.1.val i.1.property i.2)
    simp only [hi, nsmul_eq_mul, Finsupp.sum, Complex.ofReal_mul]
    simp_rw [mul_left_comm _ (c.mass : ℂ), ← Finset.mul_sum]
    congr 1
    exact_mod_cast (combinedOccupation_price P N u a w (partnerCoefficients_support P j hw))
  obtain ⟨hint, hm⟩ := occupationPacket_firstMoment (visitSectors x) e
    (historyMode_valid (c := c) H d P.spacingPositive)
    (historyMode_gram (c := c) H d P.spacingPositive)
    c.hbar hvalid A hd I (combinedOccupation P N u a) z (c.mass * p)
    (fun w _ w' _ => hcount w w') hprice
  let v := physicalPartnerHistory P J P.spacingPositive N u a j
  have he : v = ∑ w ∈ I, z w • combinedVector P N u a w :=
    combinedVector_packet P K J N u hu a j
  have hnorm : ⟪v, v⟫_ℂ = 1 := by
    rw [← (partnerFrequencySplit P J).inner_map_map,
      physicalPartnerHistory_split P J P.spacingPositive N u hu a j, J.inner,
      (P.carries (-(a : ℤ))).1 j j, ite_eq_left rfl, mul_one,
      inner_self_eq_norm_sq_to_K, physicalHistory_norm]
    norm_num
  change Integrable id (((visitSectors x).fock c.hbar).energy.law
    (∑ w ∈ I, z w • combinedVector P N u a w)) at hint
  change firstMoment (((visitSectors x).fock c.hbar).energy.law
    (∑ w ∈ I, z w • combinedVector P N u a w)) id =
      c.mass * p * (⟪∑ w ∈ I, z w • combinedVector P N u a w,
        ∑ w ∈ I, z w • combinedVector P N u a w⟫_ℂ).re at hm
  rw [← he] at hint hm
  change Integrable (fun t => t / c.mass) (x.F.energy.law v) ∧ _
  rw [actualEnergy_law x v]
  refine ⟨hint.div_const _, ?_⟩
  unfold firstMoment at hm ⊢
  change (∫ t, t ∂((visitSectors x).fock c.hbar).energy.law v) = _ at hm
  rw [integral_div, hm, hnorm, Complex.one_re, mul_one, mul_div_cancel_left₀ _ (mass_pos c).ne']


open private width_pos width_mul_eps from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes

private theorem portBand_cell (hs : 0 < spacing s) (j : ℕ) :
    PartnerPorts.portBand d j =
      Set.Ioo (IdleLaw.mass s j - spacing s / 2) (IdleLaw.mass s j + spacing s / 2) := by
  ext t
  have hc := width_mul_eps d hs
  change (-(1 + d.ε) / 2 < (t - IdleLaw.mass s j) / (2 * Real.pi / period d) ∧
    (t - IdleLaw.mass s j) / (2 * Real.pi / period d) < (1 + d.ε) / 2) ↔ _
  have hp : 0 < 2 * Real.pi / period d := width_pos d hs
  have hm : (1 + d.ε) / 2 * (2 * Real.pi / period d) = spacing s / 2 := by
    change (2 * Real.pi / period d) * (1 + d.ε) = spacing s at hc
    linarith only [hc, show (1 + d.ε) / 2 * (2 * Real.pi / period d) =
      ((2 * Real.pi / period d) * (1 + d.ε)) / 2 by ring]
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp, neg_div, neg_mul, hm, Set.mem_Ioo]
  constructor <;> rintro ⟨hlo, hhi⟩ <;> exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

private theorem portBand_apart (hs : 0 < spacing s) {j k : ℕ} (h : j ≠ k) :
    Disjoint (PartnerPorts.portBand d j) (PartnerPorts.portBand d k) := by
  rw [portBand_cell hs, portBand_cell hs, Set.disjoint_left]
  intro t hj hk
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hle : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hm := mul_le_mul_of_nonneg_right hle hs.le
    simp only [IdleLaw.mass] at hj hk
    linarith only [hj.2, hk.1, hm]
  · have hle : (k : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hm := mul_le_mul_of_nonneg_right hle hs.le
    simp only [IdleLaw.mass] at hj hk
    linarith only [hj.1, hk.2, hm]

private def separatedSlotWord {N : ℕ} {u : ℕ → IdleLaw.Word}
    (hu : PartnerHistory.Separated P N u) (k : ℕ) : VisitSlotWord :=
  if hk : k < N then ⟨u k, fun i hi => (hu k hk i hi).1⟩ else ⟨0, by simp⟩

private theorem separatedSlotWord_val {N : ℕ} {u : ℕ → IdleLaw.Word}
    (hu : PartnerHistory.Separated P N u) {k : ℕ} (hk : k < N) :
    (separatedSlotWord P hu k).val = u k := by simp [separatedSlotWord, hk]

/-- The canonical history product law determines its actual energy mean.
The statement applies directly to the `PartnerHistory.Data.actual` field. -/
theorem partnerHistory_actual_of_product {K : Hilbert} (J : Split x.H x.H K)
    (v : ℕ → (ℕ → IdleLaw.Word) → ℕ → D.Index → x.H.E)
    (product : ∀ N u, PartnerHistory.Separated P N u → ∀ a < N, ∀ j f, Amplitude f →
      ⟪x.F.expVec f, v N u a j⟫_ℂ = PartnerHistory.ordinaryOverlap c H d N u f *
        ⟪x.F.expVec f, P.packet (-(a : ℤ)) j⟫_ℂ) :
    ∀ N u, PartnerHistory.Separated P N u → ∀ a < N, ∀ j,
      let ν := x.F.energy.law (v N u a j)
      Integrable (fun t => t / c.mass) ν ∧
        firstMoment ν (fun t => t / c.mass) = PartnerHistory.price d N u := by
  intro N u hu a ha j
  let U := separatedSlotWord P hu
  have hU : ∀ k < N, PartnerWalk.disjointLines P (U k).val := by
    intro k hk
    change PartnerWalk.disjointLines P (separatedSlotWord P hu k).val
    rw [separatedSlotWord_val P hu hk]
    intro i hi l hl
    exact portBand_apart P.spacingPositive (fun he => (hu k hk i hi).2 (he.symm ▸ hl))
  have htotal : Total (fun f : ValidAmp => x.F.expVec f.val) := by
    rw [totalSpan, coherent_range]
    exact x.F.total
  have hv : v N u a j = physicalPartnerHistory P J P.spacingPositive N U a j := by
    apply eqByTotal htotal
    rintro ⟨f,hf⟩
    rw [product N u hu a ha j f hf, physicalPartnerHistory_product P J P.spacingPositive N U hU a j f hf,
      physicalHistory_coherent x H d P.spacingPositive N U f hf]
    congr 1
    unfold PartnerHistory.ordinaryOverlap
    refine Finset.prod_congr rfl fun k hk => ?_
    exact congrArg (fun w => conj (PartnerPorts.wordOverlap c H d (-(k : ℤ)) w f))
      (separatedSlotWord_val P hu (Finset.mem_range.mp hk)).symm
  have hp : PartnerHistory.price d N (fun k => (U k).val) = PartnerHistory.price d N u := by
    unfold PartnerHistory.price
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    exact congrArg (fun w => IdleLaw.mass s (index w))
      (separatedSlotWord_val P hu (Finset.mem_range.mp hk))
  rw [hv, ← hp]
  exact physicalPartnerHistory_mean P J N U hU a j

end ActualPartner

end QG.Scalar.Microscopic.PhysicalPartnerHistoryMean
