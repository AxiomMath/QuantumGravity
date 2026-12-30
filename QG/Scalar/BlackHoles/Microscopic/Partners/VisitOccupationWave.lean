import QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
import QG.Scalar.Fields.Occupation.FockSector
import QG.Scalar.Scattering.Radial.Injections
import Mathlib.Data.Finsupp.Multiset

/-! The normalized symmetric wave of a pure occupation, identified
with the occupation coordinates on the same physical Fock space. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Recognition
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic

variable {K : Hilbert} {ι : Type} (S : Sectors K) (e : ι → Amp)
variable (he : ∀ i, Amplitude (e i))

private abbrev occupationList (a : ι →₀ ℕ) : List ι := a.toMultiset.toList

private theorem occupationList_get_mem (a : ι →₀ ℕ) (j : Fin (occupationList a).length) :
    (occupationList a).get j ∈ a.support :=
  (Finsupp.mem_toMultiset a _).mp (Multiset.mem_toList.mp (List.get_mem _ _))

private theorem occupationList_prod (a : ι →₀ ℕ) (z : ι → ℂ) :
    (∏ j : Fin (occupationList a).length, z ((occupationList a).get j)) =
      a.prod (fun i n => z i ^ n) := by
  rw [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get,
    ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
    Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)]

private def occupationNormalization (a : ι →₀ ℕ) : ℂ :=
  (Real.sqrt (occupationList a).length.factorial : ℂ) /
    a.prod (fun _ n => (Real.sqrt n.factorial : ℂ))

private def occupationWave (a : ι →₀ ℕ) : Sector (occupationList a).length :=
  occupationNormalization a • symmetrize
    (productSector fun j => e ((occupationList a).get j))

include he in
private theorem occupationWave_valid (a : ι →₀ ℕ) :
    SymmetricSector (occupationWave e a) := by
  let f (j : Fin (occupationList a).length) := e ((occupationList a).get j)
  have hv := QG.Scalar.Scattering.ordered_symmetrize
    (u := productSector f) ⟨product_mem (fun _ => he _), product_screen (fun _ => he _)⟩
  let z := occupationNormalization a
  refine ⟨fun σ => (hv.1 σ).const_smul z, fun π => ?_, ?_⟩
  · filter_upwards [hv.2.1 π] with p hp σ
    exact congrArg (z * ·) (hp σ)
  · filter_upwards [hv.2.2] with p hp σ j
    exact screen_smul z (hp σ j)

private theorem symmetricProduct_pair {n : ℕ} {f : Amp} (hf : Amplitude f)
    (g : Fin n → Amp) (hg : ∀ j, Amplitude (g j)) :
    sectorInner (productSector (fun _ : Fin n => f)) (symmetrize (productSector g)) =
      ∏ j, pairAmp f (g j) := by
  let u := productSector (fun _ : Fin n => f)
  let row (π : Equiv.Perm (Fin n)) := productSector (g ∘ π.symm)
  let read (π : Equiv.Perm (Fin n)) (k : Shell n) :=
    ∑ σ : Spins n, conj (u k σ) * row π k σ
  have hRow (π : Equiv.Perm (Fin n)) (k : Shell n) (σ : Spins n) :
      productSector g (k ∘ π) (σ ∘ π) = row π k σ := by
    have h := Equiv.prod_comp π (fun j => g (π.symm j) (k j) (σ j))
    simpa [row, productSector, Function.comp_apply] using h
  have hread (k : Shell n) :
      (∑ σ : Spins n, conj (u k σ) * symmetrize (productSector g) k σ) =
        (∑ π : Equiv.Perm (Fin n), read π k) / (n.factorial : ℂ) := by
    simp only [symmetrize, hRow, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div, read]
    rw [Finset.sum_comm]
  have hi (π : Equiv.Perm (Fin n)) : Integrable (read π) volume :=
    sector_integrable (product_mem (fun _ => hf)) (product_mem (fun j => hg (π.symm j)))
  have hval (π : Equiv.Perm (Fin n)) : (∫ k, read π k) = ∏ j, pairAmp f (g j) := by
    change sectorInner u (row π) = _
    dsimp only [u, row]
    rw [product_inner]
    exact Equiv.prod_comp π.symm fun j => pairAmp f (g j)
  change sectorInner u (symmetrize (productSector g)) = _
  rw [sectorInner, integral_congr_ae (Eventually.of_forall hread), integral_div,
    integral_finsetSum _ (fun π _ => hi π)]
  simp only [hval, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero n)

include he in
private theorem occupationWave_pair (a : ι →₀ ℕ) {f : Amp} (hf : Amplitude f) :
    sectorInner (exponentialSector f (occupationList a).length) (occupationWave e a) =
      conj (visitOccupationCoefficient (fun i => pairAmp (e i) f) a) := by
  let n := (occupationList a).length
  let g (j : Fin n) := e ((occupationList a).get j)
  have hs : (Real.sqrt n.factorial : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  change sectorInner (exponentialSector f n) (occupationNormalization a •
    symmetrize (productSector g)) = _
  rw [sector_smul_right, exponential_factor, sector_smul_left,
    symmetricProduct_pair hf g (fun j => he ((occupationList a).get j)),
    map_inv₀, Complex.conj_ofReal]
  change (↑(Real.sqrt n.factorial) / a.prod (fun _ k => ↑(Real.sqrt k.factorial))) *
    ((↑(Real.sqrt n.factorial) : ℂ)⁻¹ *
      ∏ j : Fin n, pairAmp f (e ((occupationList a).get j))) = _
  rw [occupationList_prod a (fun i => pairAmp f (e i))]
  unfold visitOccupationCoefficient
  change _ = conj (a.prod (fun i k => pairAmp (e i) f ^ k / (Real.sqrt k.factorial : ℂ)))
  simp only [Finsupp.prod, map_prod, map_div₀, map_pow, pair_conj, Complex.conj_ofReal]
  rw [Finset.prod_div_distrib]
  calc
    _ = ((Real.sqrt n.factorial : ℂ) * (Real.sqrt n.factorial : ℂ)⁻¹) *
        ((∏ i ∈ a.support, pairAmp f (e i) ^ a i) /
          (∏ i ∈ a.support, (Real.sqrt (a i).factorial : ℂ))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hs, one_mul]

variable [DecidableEq ι] (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

private theorem occupationWave_representatives (a : ι →₀ ℕ) :
    S.wave (occupationList a).length (visitOccupationVector S e he ho a) =ᵐ[volume]
      occupationWave e a ∧
    ∀ n, n ≠ (occupationList a).length →
      S.wave n (visitOccupationVector S e he ho a) =ᵐ[volume] 0 := by
  obtain ⟨v,hv,hzero⟩ := QG.Scalar.Fields.single_sector S (occupationWave_valid e he a)
  have eq : v = visitOccupationVector S e he ho a := by
    apply eqByTotal S.total
    rintro ⟨f,hf⟩
    change ⟪S.expVec f,v⟫_ℂ = ⟪S.expVec f,visitOccupationVector S e he ho a⟫_ℂ
    rw [visitOccupationVector_coherent S e he ho f hf,
      QG.Scalar.Fields.sector_only_pairing S hzero,
      sectorInner_congr (S.exponential hf _) hv]
    exact occupationWave_pair e he a hf
  exact ⟨eq ▸ hv, fun n hn => eq ▸ hzero n hn⟩

/-- Every nonzero sector coefficient admits an assignment of its
legs to the explicitly occupied list, including multiplicities. -/
theorem visitOccupationVector_support (a : ι →₀ ℕ)
    (P : ∀ n, Shell n → Spins n → Prop)
    (hP : ∀ (k : Shell (occupationList a).length) σ
        (π : Equiv.Perm (Fin (occupationList a).length)),
      (∀ j, e ((occupationList a).get j) (k (π j)) (σ (π j)) ≠ 0) →
      P (occupationList a).length k σ)
    (n : ℕ) : ∀ᵐ k ∂volume, ∀ σ, S.wave n (visitOccupationVector S e he ho a) k σ ≠ 0 →
        P n k σ := by
  have hw := occupationWave_representatives S e he ho a
  by_cases hn : n = (occupationList a).length
  · subst n
    filter_upwards [hw.1] with k hk σ h
    have hsum : (∑ π : Equiv.Perm (Fin (occupationList a).length),
        ∏ j : Fin (occupationList a).length,
          e ((occupationList a).get j) (k (π j)) (σ (π j))) ≠ 0 := by
      intro hz
      apply h
      rw [hk]
      simp only [occupationWave, Pi.smul_apply, smul_eq_mul, symmetrize, productSector,
        Function.comp_apply, hz, zero_div, mul_zero]
    obtain ⟨π,_,hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    apply hP k σ π
    intro j hj
    exact hπ (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  · filter_upwards [hw.2 n hn] with k hk σ h
    exact (h (congrFun hk σ)).elim


private theorem partnerShellNeg (n : ℕ) :
    MeasurePreserving (Neg.neg : Shell n → Shell n) volume volume := by
  let : (volume : Measure (Shell n)).IsNegInvariant :=
    ⟨(volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
      (fun _ => Measure.measurePreserving_neg _)).map_eq⟩
  exact Measure.measurePreserving_neg _

/-- An inversion multiplier of an occupied product is the product of
its one-particle multipliers, including occupation multiplicities. -/
theorem visitOccupationVector_invert (a : ι →₀ ℕ) (z : ι → ℂ)
    (hz : ∀ i ∈ a.support, ∀ k σ, e i (-k) σ = z i * e i k σ) (n : ℕ) :
    ∀ᵐ k ∂volume, ∀ σ, S.wave n (visitOccupationVector S e he ho a) (-k) σ =
      a.prod (fun i m => z i ^ m) * S.wave n (visitOccupationVector S e he ho a) k σ := by
  have hneg := partnerShellNeg n
  have hw := occupationWave_representatives S e he ho a
  by_cases hn : n = (occupationList a).length
  · subst n
    filter_upwards [hw.1, hneg.quasiMeasurePreserving.ae hw.1] with k hk hkneg σ
    rw [hk, hkneg]
    simp only [occupationWave, Pi.smul_apply, smul_eq_mul, symmetrize, productSector, Function.comp_apply, Pi.neg_apply]
    have hterm (π : Equiv.Perm (Fin (occupationList a).length)) :
        (∏ j, e ((occupationList a).get j) (-k (π j)) (σ (π j))) =
          a.prod (fun i m => z i ^ m) * (∏ j, e ((occupationList a).get j) (k (π j)) (σ (π j))) := by
      rw [← occupationList_prod a z, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => hz _ (occupationList_get_mem a j) _ _
    simp only [hterm, ← Finset.mul_sum]
    ring
  · filter_upwards [hw.2 n hn, hneg.quasiMeasurePreserving.ae (hw.2 n hn)] with k hk hkneg σ
    rw [hk, hkneg]
    simp

private theorem wave_sum_support {κ : Type} (I : Finset κ) (v : κ → K.E) (z : κ → ℂ)
    {n : ℕ} (P : Shell n → Spins n → Prop)
    (h : ∀ i ∈ I, ∀ᵐ k ∂volume, ∀ σ, S.wave n (v i) k σ ≠ 0 → P k σ) :
    ∀ᵐ k ∂volume, ∀ σ, S.wave n (∑ i ∈ I, z i • v i) k σ ≠ 0 → P k σ := by
  have hs := (Finset.eventually_all I).mpr fun i _ => S.wave_smul n (z i) (v i)
  filter_upwards [QG.Scalar.Fields.wave_sum S I (fun i => z i • v i) n,
    hs, (Finset.eventually_all I).mpr h] with k hk hz hp σ hn
  have hsum : (∑ i ∈ I, z i * S.wave n (v i) k σ) ≠ 0 := by
    intro hzero
    apply hn
    rw [hk]
    simp only [Finset.sum_apply]
    exact (Finset.sum_congr rfl fun i hi => congrFun (hz i hi) σ).trans hzero
  obtain ⟨i,hi,hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  exact hp i hi σ (right_ne_zero_of_mul hi')

end QG.Scalar.Microscopic
