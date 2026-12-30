import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightFreshGuideCoherentPair
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightFreshGuideInputs

/-! Pairings of symmetrized guide products in the native finite sectors. -/

noncomputable section

set_option maxHeartbeats 450000

open Set MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Records

open QG.Canonical.OldExchange

theorem freshGuideProduct_gram {I : Set ℕ} {n : ℕ} (a b : Fin n → Packet)
    (ha : ∀ i, MemLp (a i) 2 (modes I)) (hb : ∀ i, MemLp (b i) 2 (modes I)) :
    sectorPair I (freshGuideProduct a) (freshGuideProduct b) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), ∏ i, pair I (a (σ i)) (b (τ i)) := by
  let : SigmaFinite (modes I) := by unfold modes; infer_instance
  let T := fun (σ τ : Equiv.Perm (Fin n)) (p : Sector n) =>
    ∏ i, conj (a (σ i) (p i)) * b (τ i) (p i)
  have hT (σ τ : Equiv.Perm (Fin n)) : Integrable (T σ τ) (momenta I n) :=
    Integrable.fintype_prod (μ := fun _ : Fin n => modes I) fun i => (ha _).star.integrable_mul (hb _)
  have he : (fun p => conj (freshGuideProduct a p) * freshGuideProduct b p) =
      fun p => ∑ σ, ∑ τ, T σ τ p := by
    funext p
    simp only [freshGuideProduct, T, map_sum, Finset.sum_mul, Finset.mul_sum, map_prod,
      ← Finset.prod_mul_distrib]
    exact Finset.sum_comm
  unfold sectorPair
  rw [he, integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => hT σ τ))]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_finsetSum _ (fun τ _ => hT σ τ)]
  apply Finset.sum_congr rfl
  intro τ _
  exact integral_fintype_prod_eq_prod (μ := fun _ : Fin n => modes I)
    (fun i p => conj (a (σ i) p) * b (τ i) p)

private theorem card_fiber_perm {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] (label : ι → α) :
    Fintype.card {σ : Equiv.Perm ι // ∀ i, label (σ i) = label i} =
      ∏ a, (Fintype.card {i : ι // label i = a}).factorial := by
  let f := fun a : α => {i : ι // label i = a}
  let e : ι ≃ Σ a, f a :=
    ⟨fun i => ⟨label i, ⟨i,rfl⟩⟩, fun z => z.2.val, fun _ => rfl, by
      rintro ⟨a,i,hi⟩
      subst a
      rfl⟩
  let e' : {σ : Equiv.Perm ι // ∀ i, label (σ i) = label i} ≃ (∀ a, Equiv.Perm (f a)) := {
    toFun := fun σ a => {
      toFun := fun i => ⟨σ.val i.val, (σ.property i.val).trans i.property⟩
      invFun := fun i => ⟨σ.val.symm i.val, by
        have h := σ.property (σ.val.symm i.val)
        rw [Equiv.apply_symm_apply] at h
        exact h.symm.trans i.property⟩
      left_inv := fun i => Subtype.ext (σ.val.symm_apply_apply i.val)
      right_inv := fun i => Subtype.ext (σ.val.apply_symm_apply i.val) }
    invFun := fun π => ⟨e.trans ((Equiv.sigmaCongrRight π).trans e.symm), fun i =>
      ((π (label i)) ⟨i,rfl⟩).property⟩
    left_inv := by
      intro σ
      apply Subtype.ext
      ext i
      rfl
    right_inv := by
      intro π
      funext a
      ext i
      rcases i with ⟨i,hi⟩
      subst a
      rfl }
  rw [Fintype.card_congr e', Fintype.card_pi]
  simp only [Fintype.card_perm, f]

private theorem packetLabel_perm_sum {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (label : ι → α) :
    (∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι, ∏ i,
        if label (σ i) = label (τ i) then (1 : ℂ) else 0) =
      ((Fintype.card ι).factorial : ℂ) *
        ∏ j, ((Fintype.card {i : ι // label i = j}).factorial : ℂ) := by
  let C := {σ : Equiv.Perm (ι) // ∀ i, label (σ i) = label i}
  have hi (σ : Equiv.Perm (ι)) :
      (∑ τ : Equiv.Perm (ι), ∏ i, if label (σ i) = label (τ i) then (1 : ℂ) else 0) =
        (Fintype.card C : ℂ) := by
    calc
      _ = ∑ τ : Equiv.Perm (ι), ∏ i,
          if label (σ i) = label ((τ * σ) i) then (1 : ℂ) else 0 :=
        (Equiv.sum_comp (Equiv.mulRight σ) (fun τ : Equiv.Perm (ι) =>
          ∏ i, if label (σ i) = label (τ i) then (1 : ℂ) else 0)).symm
      _ = ∑ τ : Equiv.Perm (ι), ∏ i, if label (τ i) = label i then (1 : ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro τ _
        calc
          _ = ∏ i, if label (τ (σ i)) = label (σ i) then (1 : ℂ) else 0 := by
            apply Finset.prod_congr rfl
            intro i _
            rw [Equiv.Perm.mul_apply]
            simp only [eq_comm]
          _ = _ := Equiv.prod_comp σ (fun i => if label (τ i) = label i then (1 : ℂ) else 0)
      _ = ∑ τ : Equiv.Perm (ι), if ∀ i, label (τ i) = label i then (1 : ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro τ _
        by_cases hτ : ∀ i, label (τ i) = label i
        · rw [ite_eq_left hτ]
          simp only [hτ, ite_true, Finset.prod_const_one]
        · obtain ⟨i,hi⟩ := not_forall.mp hτ
          rw [ite_eq_right hτ]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      _ = _ := by
        let p := fun τ : Equiv.Perm (ι) => ∀ i, label (τ i) = label i
        calc
          _ = ∑ _ ∈ Finset.univ.filter p, (1 : ℂ) :=
            (Finset.sum_filter (s := Finset.univ) p (fun _ => (1 : ℂ))).symm
          _ = _ := by
            simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
              congrArg (fun n : ℕ => (n : ℂ)) (Fintype.card_subtype p).symm
  calc
    _ = ∑ _ : Equiv.Perm (ι), (Fintype.card C : ℂ) :=
      Finset.sum_congr rfl fun σ _ => hi σ
    _ = ((Fintype.card ι).factorial : ℂ) * (Fintype.card C : ℂ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
    _ = _ := by
      have hc : Fintype.card C = ∏ j, (Fintype.card {i : ι // label i = j}).factorial :=
        card_fiber_perm label
      have hc' : (Fintype.card C : ℂ) =
          ∏ j, ((Fintype.card {i : ι // label i = j}).factorial : ℂ) :=
        (congrArg (fun k : ℕ => (k : ℂ)) hc).trans (Nat.cast_prod _ _)
      exact congrArg (fun z : ℂ => ((Fintype.card ι).factorial : ℂ) * z) hc'

/-- A packet list orthonormal by its repeated mode labels has the exact
symmetric tensor normalization, including all slot multiplicities. -/
theorem freshGuideProduct_orthonormal_gram {I : Set ℕ} {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (a : Fin n → Packet) (label : Fin n → α) (ha : ∀ i, MemLp (a i) 2 (modes I))
    (hpair : ∀ i j, pair I (a i) (a j) = if label i = label j then 1 else 0) :
    sectorPair I (freshGuideProduct a) (freshGuideProduct a) =
      (n.factorial : ℂ) * ∏ j, ((Fintype.card {i : Fin n // label i = j}).factorial : ℂ) := by
  rw [freshGuideProduct_gram a a ha ha]
  simp only [hpair]
  simpa only [Fintype.card_fin] using packetLabel_perm_sum label


end QG.Scalar.Records
