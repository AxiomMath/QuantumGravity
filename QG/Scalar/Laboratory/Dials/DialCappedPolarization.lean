import QG.Scalar.Laboratory.Dials.DialCappedSectors

/-! Polarization into the exact truncated-coherent packet span. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Scalar.Microscopic
open private selectorSign selector_coefficient selectedAmplitude selectedFactors product_selected
  from QG.Boson.Polarize
open private annular_zero annular_add from QG.Scalar.Fields.Reconstruction.ReadingBasis

private theorem dialPolarization_sum {n : ℕ} (f : Fin n → Amp) (k : Shell n) (i : Spins n) :
    (∑ b : Fin n → Bool, selectorSign b *
      productSector (fun _ : Fin n => selectedAmplitude f b) k i) =
      ∑ σ : Equiv.Perm (Fin n), productSector f (k ∘ σ) (i ∘ σ) := by
  classical
  let F (τ : Fin n → Fin n) := productSector (f ∘ τ) k i
  let W (b : Fin n → Bool) (τ : Fin n → Fin n) : ℂ :=
    if ∀ j, b (τ j) = true then 1 else 0
  have hTerm (b : Fin n → Bool) (τ : Fin n → Fin n) :
      productSector (selectedFactors f b τ) k i = W b τ * F τ := by
    by_cases hb : ∀ j, b (τ j) = true
    · have he : selectedFactors f b τ = f ∘ τ := by
        funext j
        exact ite_eq_left (hb j)
      simp [he, W, F, hb]
    · obtain ⟨j, hj⟩ := not_forall.mp hb
      rw [show W b τ = 0 by simp [W, hb], zero_mul]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [selectedFactors, hj]
  have hRow (σ : Equiv.Perm (Fin n)) :
      productSector f (k ∘ σ) (i ∘ σ) = F σ.symm := by
    simpa [F, productSector, Function.comp_apply] using
      (Equiv.prod_comp σ (fun j => f (σ.symm j) (k j) (i j)))
  let es : Equiv.Perm (Fin n) ≃ {τ : Fin n → Fin n // Function.Surjective τ} := {
    toFun := fun σ => ⟨σ.symm, σ.symm.surjective⟩
    invFun := fun τ => (Equiv.ofBijective τ.val τ.property.bijective_of_finite).symm
    left_inv := fun σ => by
      have h : Equiv.ofBijective (⇑σ.symm) σ.symm.surjective.bijective_of_finite = σ.symm :=
        Equiv.ext fun _ => rfl
      exact (congrArg Equiv.symm h).trans (Equiv.symm_symm σ)
    right_inv := fun τ => by
      apply Subtype.ext
      change ⇑((Equiv.ofBijective τ.val τ.property.bijective_of_finite).symm.symm) = τ.val
      rw [Equiv.symm_symm]
      rfl }
  calc
    _ = ∑ b : Fin n → Bool, ∑ τ : Fin n → Fin n, selectorSign b * (W b τ * F τ) := by
      simp_rw [product_selected, hTerm, Finset.mul_sum]
    _ = ∑ τ : Fin n → Fin n, ∑ b : Fin n → Bool, selectorSign b * (W b τ * F τ) :=
      Finset.sum_comm
    _ = ∑ τ : Fin n → Fin n, (if Function.Surjective τ then 1 else 0 : ℂ) * F τ := by
      simp_rw [← mul_assoc, ← Finset.sum_mul, W, selector_coefficient]
    _ = ∑ τ : {τ : Fin n → Fin n // Function.Surjective τ}, F τ.val := by
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    _ = _ := by
      rw [← es.sum_comp (fun τ => F τ.val)]
      exact Finset.sum_congr rfl fun σ _ => (hRow σ).symm

variable {c : Constants} (x : Realized c)

/-- A mixed symmetrized product of smooth annular remainder amplitudes
is a finite linear combination of coherent packets on that exact
sector, in the original span used by the dial core. -/
theorem exists_dialMixedSector {ι : Type} (e : ι → Amp) (he : ∀ i, Amplitude (e i))
    (n : ℕ) (f : Fin n → RemainderAmplitude e) (hf : ∀ j, Annular (f j).val.val) :
    ∃ v ∈ dialPhysicalPacketSpace x e,
      x.F.wave n v =ᵐ[volume] symmetrize (productSector (fun j => (f j).val.val)) ∧
      ∀ m, m ≠ n → x.F.wave m v =ᵐ[volume] 0 := by
  classical
  let g (j : Fin n) := (f j).val.val
  let T (b : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun j => b j = true
  have hSel (b : Fin n → Bool) : selectedAmplitude g b = ∑ j ∈ T b, g j := by
    simp [selectedAmplitude, T, Finset.sum_filter]
  have hSum (s : Finset (Fin n)) :
      Annular (∑ j ∈ s, g j) ∧ ∀ i, pairAmp (e i) (∑ j ∈ s, g j) = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa [pairAmp] using (show Annular (0 : Amp) from annular_zero)
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact ⟨annular_add (hf j) ih.1, fun i => by
        rw [pair_add_right (hf j).1 ih.1.1 (he i), (f j).property i, ih.2 i, add_zero]⟩
  have hAnn (b : Fin n → Bool) : Annular (selectedAmplitude g b) := by
    rw [hSel]
    exact (hSum (T b)).1
  let p (b : Fin n → Bool) : RemainderAmplitude e :=
    ⟨⟨selectedAmplitude g b, (hAnn b).1⟩,
      fun i => by
        change pairAmp (e i) (selectedAmplitude g b) = 0
        rw [hSel]
        exact (hSum (T b)).2 i⟩
  have hp (b : Fin n → Bool) : Annular (p b).val.val := hAnn b
  let d : ℂ := (Real.sqrt n.factorial : ℂ) / n.factorial
  let term (b : Fin n → Bool) := (d * selectorSign b) • dialCoherentSector x n (p b).val.val
  let v := ∑ b, term b
  have hv : v ∈ dialPhysicalPacketSpace x e :=
    (dialPhysicalPacketSpace x e).sum_mem fun b _ =>
      (dialPhysicalPacketSpace x e).smul_mem _ (dialCoherentSector_mem x e n (p b) (hp b))
  have hWave (m : ℕ) (b : Fin n → Bool) :
      x.F.wave m (term b) =ᵐ[volume] (d * selectorSign b) •
        if m = n then exponentialSector (selectedAmplitude g b) m else 0 := by
    apply ((visitSectors x).wave_smul m _ _).trans
    exact (dialCoherentSector_wave x n m (hp b).1).const_smul _
  have hsum (m : ℕ) : x.F.wave m v =ᵐ[volume]
      ∑ b : Fin n → Bool, (d * selectorSign b) •
        if m = n then exponentialSector (selectedAmplitude g b) m else 0 := by
    refine (Fields.wave_sum (visitSectors x) Finset.univ term m).trans ?_
    filter_upwards [ae_all_iff.mpr (hWave m)] with k hk
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun b _ => hk b
  refine ⟨v, hv, (hsum n).trans (ae_of_all _ fun k => ?_), fun m hm => ?_⟩
  · funext i
    have hR : (Real.sqrt n.factorial : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    simp only [ite_true, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ = (∑ b : Fin n → Bool, selectorSign b *
           productSector (fun _ : Fin n => selectedAmplitude g b) k i) / (n.factorial : ℂ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => ?_
        change (((Real.sqrt n.factorial : ℂ) / n.factorial) * selectorSign b) *
          (productSector (fun _ : Fin n => selectedAmplitude g b) k i /
            (Real.sqrt n.factorial : ℂ)) =
          selectorSign b * productSector (fun _ : Fin n => selectedAmplitude g b) k i /
            (n.factorial : ℂ)
        field_simp [hR]
      _ = _ := by rw [dialPolarization_sum]; rfl
  · simpa only [hm, ite_false, smul_zero, Finset.sum_const_zero] using hsum m

/-- A mixed packet with a prescribed radius on each factor obeys the
same sharp cap after polarization and symmetrization. -/
theorem exists_dialMixedSector_at_cap {ι : Type} (e : ι → Amp) (he : ∀ i, Amplitude (e i))
    (n : ℕ) (f : Fin n → RemainderAmplitude e) (hf : ∀ j, Annular (f j).val.val)
    (b : Fin n → ℝ) (hb : ∀ j k, b j < ‖k‖ → (f j).val.val k = 0)
    {D : ℝ} (hD : (∑ j, c.hbar * b j) ≤ D) :
    ∃ v ∈ dialPhysicalPacketSpace x e,
      x.F.wave n v =ᵐ[volume] symmetrize (productSector (fun j => (f j).val.val)) ∧
      x.F.energy.P (Iic D) v = v := by
  obtain ⟨v, hv, hw, hz⟩ := exists_dialMixedSector x e he n f hf
  refine ⟨v, hv, hw, (labEnergyCutoff_iff_wave x D v).mpr fun m => ?_⟩
  by_cases hm : m = n
  · subst m
    filter_upwards [hw] with k hk hOutside
    rw [hk]
    funext i
    have hTerm (π : Equiv.Perm (Fin n)) :
        productSector (fun j => (f j).val.val) (k ∘ π) (i ∘ π) = 0 := by
      have hout : ∃ j, b j < ‖k (π j)‖ := by
        by_contra! h
        apply hOutside.not_ge
        rw [freeTotal_time, ← Equiv.sum_comp π (fun j => c.hbar * ‖k j‖)]
        exact (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (h j) c.quantum.le).trans hD
      obtain ⟨j, hj⟩ := hout
      exact Finset.prod_eq_zero (Finset.mem_univ j) (congrFun (hb j _ hj) _)
    simp [symmetrize, hTerm]
  · filter_upwards [hz m hm] with k hk _
    exact hk

end QG.Scalar.Laboratory
