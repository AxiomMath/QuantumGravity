import QG.Boson.TensorTests
import QG.Boson.Products

/-! Real polarization suffices. Inclusion-exclusion on the selected
labels retains just the permutations, with equal integrals by symmetry. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate
namespace QG.Boson
open ScalarModel

private theorem product_pair_perm {n : ℕ} {v : Sector n} (hv : SymmetricSector v)
    (f : Fin n → Amp) (σ : Equiv.Perm (Fin n)) :
    sectorInner (productSector (f ∘ σ)) v = sectorInner (productSector f) v := by
  classical
  let e : Shell n ≃ᵐ Shell n := MeasurableEquiv.piCongrLeft (fun _ => Space3) σ.symm
  let e' : Spins n ≃ Spins n := Equiv.piCongrLeft (fun _ => Component) σ.symm
  have he (k : Shell n) : e k = k ∘ σ := by
    funext j
    calc
      e k j = e k (σ.symm (σ j)) := by rw [Equiv.symm_apply_apply]
      _ = k (σ j) := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Space3) σ.symm k (σ j)
  have he' (i : Spins n) : e' i = i ∘ σ := by
    funext j
    calc
      e' i j = e' i (σ.symm (σ j)) := by rw [Equiv.symm_apply_apply]
      _ = i (σ j) := Equiv.piCongrLeft_apply_apply (fun _ => Component) σ.symm i (σ j)
  have hpres : MeasurePreserving e volume volume := by
    rw [funext he]
    exact shell_perm_preserving σ
  unfold sectorInner
  rw [← hpres.integral_comp']
  apply integral_congr_ae
  filter_upwards [hv.2.1 σ] with k hk
  rw [← e'.sum_comp]
  change (∑ i, conj (productSector (f ∘ σ) (e k) (e' i)) * v (e k) (e' i)) = _
  simp_rw [he, he', hk, productSector, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Equiv.prod_comp σ (fun j => f j (k j) (i j))]

private def selectorSign {n : ℕ} (b : Fin n → Bool) : ℂ :=
  ∏ j, if b j then 1 else -1

-- A label hit by τ must be selected. At a missing label the two signs cancel.
private theorem selector_coefficient {n : ℕ} (τ : Fin n → Fin n) :
    (∑ b : Fin n → Bool, selectorSign b * (if ∀ j, b (τ j) = true then 1 else 0 : ℂ)) =
      if Function.Surjective τ then 1 else 0 := by
  classical
  let q (i : Fin n) (b : Bool) : ℂ :=
    if b then 1 else if ∃ j, τ j = i then 0 else -1
  have factor (b : Fin n → Bool) :
      selectorSign b * (if ∀ j, b (τ j) = true then 1 else 0 : ℂ) = ∏ i, q i (b i) := by
    by_cases hb : ∀ j, b (τ j) = true
    · rw [ite_eq_left hb, mul_one, selectorSign]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : b i = true
      · simp [q, hi]
      · have hmiss : ¬ ∃ j, τ j = i := fun ⟨j, hj⟩ => hi (hj ▸ hb j)
        simp [q, hi, hmiss]
    · simp only [ite_eq_right hb, mul_zero]
      simp only [not_forall] at hb
      obtain ⟨j, hj⟩ := hb
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ (τ j))
      simp [q, hj, show ∃ i, τ i = τ j from ⟨j, rfl⟩]
  simp_rw [factor]
  rw [← Fintype.prod_sum]
  by_cases hτ : Function.Surjective τ
  · simp [q, hτ, show ∀ i, ∃ j, τ j = i from hτ]
  · obtain ⟨i, hi⟩ := not_forall.mp hτ
    rw [ite_eq_right hτ]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [q, hi]

private def selectedAmplitude {n : ℕ} (f : Fin n → Amp) (b : Fin n → Bool) : Amp :=
  ∑ j, if b j then f j else 0

private def selectedFactors {n : ℕ} (f : Fin n → Amp) (b : Fin n → Bool)
    (τ : Fin n → Fin n) : Fin n → Amp := fun j => if b (τ j) then f (τ j) else 0

private theorem product_selected {n : ℕ} (f : Fin n → Amp) (b : Fin n → Bool)
    (k : Shell n) (a : Spins n) :
    productSector (fun _ : Fin n => selectedAmplitude f b) k a =
      ∑ τ : Fin n → Fin n, productSector (selectedFactors f b τ) k a := by
  classical
  simp_rw [productSector, selectedAmplitude, Finset.sum_apply, Fintype.prod_sum, selectedFactors]

private theorem selected_pair {n : ℕ} {v : Sector n} (hv : SymmetricSector v)
    {f : Fin n → Amp} (hf : ∀ j, Amplitude (f j)) (b : Fin n → Bool) :
    sectorInner (productSector (fun _ : Fin n => selectedAmplitude f b)) v =
      ∑ τ : Fin n → Fin n, (if ∀ j, b (τ j) = true then 1 else 0 : ℂ) *
        sectorInner (productSector (f ∘ τ)) v := by
  classical
  have hfirst :
      sectorInner (productSector (fun _ : Fin n => selectedAmplitude f b)) v =
        ∑ τ : Fin n → Fin n, sectorInner (productSector (selectedFactors f b τ)) v := by
    unfold sectorInner
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro k
      simp_rw [product_selected, map_sum, Finset.sum_mul]
      exact Finset.sum_comm
    · intro τ _
      apply sector_integrable (product_mem ?_) hv.1
      intro j
      unfold selectedFactors
      cases h : b (τ j)
      · simpa [h] using zero_amplitude
      · simpa [h] using hf (τ j)
  rw [hfirst]
  apply Finset.sum_congr rfl
  intro τ _
  by_cases hb : ∀ j, b (τ j) = true
  · rw [ite_eq_left hb, one_mul]
    have heq : selectedFactors f b τ = f ∘ τ := by
      funext j
      exact ite_eq_left (hb j)
    rw [heq]
  · simp only [ite_eq_right hb, zero_mul]
    obtain ⟨j, hj⟩ := not_forall.mp hb
    have hp (k : Shell n) (i : Spins n) : productSector (selectedFactors f b τ) k i = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [selectedFactors, hj]
    simp [sectorInner, hp]

/-- Diagonal tests on the finite subset sums of the factors determine their mixed pairing. -/
theorem sectorInner_products_eq_zero_of_subset_sums {n : ℕ} {v : Sector n}
    (hv : SymmetricSector v) {f : Fin n → Amp} (hf : ∀ j, Amplitude (f j))
    (h : ∀ s : Finset (Fin n),
      sectorInner (productSector (fun _ : Fin n => ∑ j ∈ s, f j)) v = 0) :
    sectorInner (productSector f) v = 0 := by
  classical
  let P (τ : Fin n → Fin n) : ℂ := sectorInner (productSector (f ∘ τ)) v
  have hdiag (b : Fin n → Bool) :
      sectorInner (productSector (fun _ : Fin n => selectedAmplitude f b)) v = 0 := by
    simpa only [selectedAmplitude, ← Finset.sum_filter] using
      h (Finset.univ.filter (fun j => b j = true))
  have heq (b : Fin n → Bool) :
      (∑ τ : Fin n → Fin n, (if ∀ j, b (τ j) = true then 1 else 0 : ℂ) * P τ) = 0 :=
    (selected_pair hv hf b).symm.trans (hdiag b)
  have hall : (∑ τ : Fin n → Fin n, (if Function.Surjective τ then 1 else 0 : ℂ) * P τ) = 0 := by
    calc
      _ = ∑ τ : Fin n → Fin n,
          ∑ b : Fin n → Bool, selectorSign b *
            ((if ∀ j, b (τ j) = true then 1 else 0 : ℂ) * P τ) := by
        simp_rw [← mul_assoc, ← Finset.sum_mul, selector_coefficient]
      _ = ∑ b : Fin n → Bool,
          ∑ τ : Fin n → Fin n, selectorSign b *
            ((if ∀ j, b (τ j) = true then 1 else 0 : ℂ) * P τ) := Finset.sum_comm
      _ = 0 := by simp_rw [← Finset.mul_sum, heq, mul_zero, Finset.sum_const_zero]
  let p : ℂ := sectorInner (productSector f) v
  have hsurj (τ : Fin n → Fin n) :
      (if Function.Surjective τ then 1 else 0 : ℂ) * P τ =
        if Function.Surjective τ then p else 0 := by
    by_cases hτ : Function.Surjective τ
    · let σ : Equiv.Perm (Fin n) := Equiv.ofBijective τ hτ.bijective_of_finite
      rw [ite_eq_left hτ, one_mul, ite_eq_left hτ]
      exact product_pair_perm hv f σ
    · simp [hτ]
  simp_rw [hsurj, ← Finset.sum_filter] at hall
  let s := (Finset.univ : Finset (Fin n → Fin n)).filter Function.Surjective
  have hs : s.Nonempty := ⟨id, by simp [s, Function.surjective_id]⟩
  have hcard : (s.card : ℂ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hs
  apply (mul_eq_zero.mp ?_).resolve_left hcard
  simpa [s, nsmul_eq_mul] using hall

/-- Diagonal powers of screen amplitudes separate every symmetric sector. -/
theorem sector_zero_of_powers {n : ℕ} {v : Sector n} (hv : SymmetricSector v)
    (h : ∀ f : Amp, Amplitude f → sectorInner (productSector (fun _ : Fin n => f)) v = 0) :
    v =ᵐ[volume] 0 := by
  apply sector_zero_of_products hv
  intro f hf
  refine sectorInner_products_eq_zero_of_subset_sums hv hf (fun s => h _ ?_)
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_amplitude
  | insert j s hj hs =>
    rw [Finset.sum_insert hj]
    exact amplitude_add (hf j) hs

end QG.Boson
