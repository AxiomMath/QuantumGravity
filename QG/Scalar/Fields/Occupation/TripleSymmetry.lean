import QG.Scalar.Fields.Occupation.TripleShell
import QG.Boson.Sectors

/-! Permutation equivariance and the transverse screen for the triple selector. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel BH Boson
open QG.Canonical.BH (guardInsertThree_apply guardInsertThree_spectator)

variable {n : ℕ}

private theorem guardInsertThree_perm (σ : Equiv.Perm (Fin n)) (k : Shell n)
    (a : Fin 3 ↪ Fin n) (u : Shell 3) :
    Guard.insertThree (k ∘ σ) a u = Guard.insertThree k (a.trans σ.toEmbedding) u ∘ σ := by
  funext i
  by_cases hi : i ∈ Set.range a
  · obtain ⟨j, rfl⟩ := hi
    rw [guardInsertThree_apply]
    exact (guardInsertThree_apply k (a.trans σ.toEmbedding) u j).symm
  · have hi' : σ i ∉ Set.range (a.trans σ.toEmbedding) := by
      rintro ⟨j, hj⟩
      exact hi ⟨j, σ.injective hj⟩
    rw [guardInsertThree_spectator (k ∘ σ) a u hi]
    exact (guardInsertThree_spectator k (a.trans σ.toEmbedding) u hi').symm

private theorem guardAverage_perm (c : Constants) (j : ℕ) (Q : Mat3) (v : Sector n)
    (σ : Equiv.Perm (Fin n)) (a : Fin 3 ↪ Fin n) (k : Shell n) (l : Spins n) :
    Guard.average c j Q v a (k ∘ σ) (l ∘ σ) =
      Guard.average c j Q (fun t r => v (t ∘ σ) (r ∘ σ)) (a.trans σ.toEmbedding) k l := by
  simp only [Guard.average, guardInsertThree_perm]
  rfl

private def permuteInjections (σ : Equiv.Perm (Fin n)) : (Fin 3 ↪ Fin n) ≃ (Fin 3 ↪ Fin n) where
  toFun a := a.trans σ.toEmbedding
  invFun a := a.trans σ.symm.toEmbedding
  left_inv a := Function.Embedding.ext fun i => σ.symm_apply_apply (a i)
  right_inv a := Function.Embedding.ext fun i => σ.apply_symm_apply (a i)

theorem guardTriples_perm (c : Constants) (μ : Measure Mat3) (j : ℕ) (v : Sector n)
    (σ : Equiv.Perm (Fin n)) (k : Shell n) (l : Spins n) :
    Guard.triples c μ j v (k ∘ σ) (l ∘ σ) =
      Guard.triples c μ j (fun t r => v (t ∘ σ) (r ∘ σ)) k l := by
  simp only [Guard.triples, guardAverage_perm]
  congr 1
  let w : Sector n := fun t r => v (t ∘ σ) (r ∘ σ)
  exact Equiv.sum_comp (permuteInjections σ) fun a =>
    ∫ Q, (Guard.average c j Q w a k l + Guard.average c j (-Q) w a k l) / 2 ∂μ

/-- The triple selector respects simultaneous permutation of momenta and spins. -/
theorem guardTriples_perm_ae (c : Constants) (μ : Measure Mat3) (j : ℕ) {v : Sector n}
    (hv : SymmetricSector v) (σ : Equiv.Perm (Fin n)) :
    ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ l,
      Guard.triples c μ j v (k ∘ σ) (l ∘ σ) = Guard.triples c μ j v k l := by
  let w : Sector n := fun t r => v (t ∘ σ) (r ∘ σ)
  have ha : ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ (a : Fin 3 ↪ Fin n) (l : Spins n) (Q : Mat3),
      Guard.average c j Q w a k l = Guard.average c j Q v a k l :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun l => guardAverage_congr_ae c j a l
      ((hv.2.1 σ).mono fun _ hk => hk l)
  filter_upwards [ha] with k hk l
  rw [guardTriples_perm]
  change Guard.triples c μ j w k l = _
  simp only [Guard.triples, hk]

private theorem ae_guardReplacement {P : Shell n → Prop} (a : Fin 3 ↪ Fin n)
    (hP : ∀ᵐ k ∂(volume : Measure (Shell n)), P k) :
    ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ᵐ p ∂(volume : Measure TripleFree),
      P (Guard.insertThree k a (Guard.third (k ∘ a) p)) := by
  let e := tripleInjectionChart a
  let μ : Measure (TripleSpectators a × Space3) := volume
  let ν : Measure TripleFree := volume
  have he := tripleInjectionChart_preserving a
  have hp : ∀ᵐ z ∂μ.prod ν, P (e.symm z) := (he.symm e).quasiMeasurePreserving.ae hP
  have hb : ∀ᵐ b ∂μ, ∀ᵐ p ∂ν, P (e.symm (b, p)) := Measure.ae_ae_of_ae_prod hp
  have hprod : ∀ᵐ z ∂μ.prod ν, ∀ᵐ p ∂ν, P (e.symm (z.1, p)) :=
    Measure.quasiMeasurePreserving_fst.ae hb
  filter_upwards [he.quasiMeasurePreserving.ae hprod] with k hk
  filter_upwards [hk] with p hp
  rwa [← tripleInjectionChart_replace a k p, MeasurableEquiv.symm_apply_apply] at hp

private theorem screen_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {k : Space3} {f : X → Fibre} (hf : ∀ a, Integrable (fun x => f x a) μ)
    (hs : ∀ᵐ x ∂μ, Screen k (f x)) : Screen k (fun a => ∫ x, f x a ∂μ) := by
  refine ⟨fun i j => ?_, ?_, fun j => ?_⟩
  · exact integral_congr_ae (hs.mono fun _ hx => hx.1 i j)
  · rw [← integral_finsetSum _ (fun i _ => hf (tt i i))]
    exact (integral_congr_ae (hs.mono fun _ hx => hx.2.1)).trans (integral_zero X ℂ)
  · simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun i _ => (hf (tt i j)).const_mul (k i : ℂ))]
    exact (integral_congr_ae (hs.mono fun _ hx => hx.2.2 j)).trans (integral_zero X ℂ)

private theorem screen_finsetSum {ι : Type*} {k : Space3} (s : Finset ι) (f : ι → Fibre)
    (hf : ∀ i ∈ s, Screen k (f i)) : Screen k (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using screen_zero k
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact screen_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Each ordered average preserves the screen, uniformly over all frames. -/
theorem guardAverage_screen_ae (c : Constants) (j : ℕ) (a : Fin 3 ↪ Fin n) {v : Sector n}
    (hv : SymmetricSector v) : ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ Q l b,
      Screen (k b) fun z => Guard.average c j Q v a k (Function.update l b z) := by
  have hi : ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ l Q,
      IntegrableOn (fun p => v (Guard.insertThree k a (Guard.third (k ∘ a) p)) l)
        (Guard.fibre c j Q (k ∘ a)) volume :=
    ae_all_iff.mpr fun l => guardFibre_integrable_ae c j a (hv.1 l)
  filter_upwards [hi, ae_guardReplacement a hv.2.2] with k hki hks Q l b
  by_cases hb : b ∈ Set.range a
  · obtain ⟨i, rfl⟩ := hb
    have hz (t u : Axis) : Guard.average c j Q v a k (Function.update l (a i) (tt t u)) = 0 := by
      have hn : ¬ (∀ e, Function.update l (a i) (tt t u) (a e) = sc) := by
        intro he
        have h := he i
        simp [tt, sc] at h
      simp [Guard.average, hn]
    simp [Screen, hz]
  · have hupdate (z : Component) (i : Fin 3) : Function.update l b z (a i) = l (a i) :=
      Function.update_of_ne (fun h => hb ⟨i, h⟩) z l
    by_cases hactive : (∀ i, l (a i) = sc) ∧ Guard.retained c j (k ∘ a)
    · let D := Guard.fibre c j Q (k ∘ a)
      let f (p : TripleFree) (z : Component) :=
        v (Guard.insertThree k a (Guard.third (k ∘ a) p)) (Function.update l b z)
      have hs : ∀ᵐ p ∂volume.restrict D, Screen (k b) (f p) := by
        filter_upwards [ae_restrict_of_ae hks] with p hp
        simpa only [guardInsertThree_spectator k a _ hb] using hp l b
      have hI := screen_integral (volume.restrict D) (fun z => hki (Function.update l b z) Q) hs
      have hscaled := screen_smul ((volume.real D : ℂ)⁻¹) hI
      change Screen (k b) (fun z => (volume.real D : ℂ)⁻¹ * ∫ p in D, f p z) at hscaled
      simpa only [Guard.average, hupdate, ite_eq_left hactive, D, f, div_eq_inv_mul] using hscaled
    · have hz : (fun z => Guard.average c j Q v a k (Function.update l b z)) = 0 := by
        funext z
        simp only [Guard.average, hupdate, ite_eq_right hactive, Pi.zero_apply]
      rw [hz]
      exact screen_zero (k b)

/-- The triple selector preserves all tensor screens. -/
theorem guardTriples_screen_ae (c : Constants) (μ : Measure Mat3) [IsProbabilityMeasure μ]
    (j : ℕ) {v : Sector n} (hv : SymmetricSector v) :
    ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ l b,
      Screen (k b) fun z => Guard.triples c μ j v k (Function.update l b z) := by
  have hs : ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ (a : Fin 3 ↪ Fin n) Q l b,
      Screen (k b) fun z => Guard.average c j Q v a k (Function.update l b z) :=
    ae_all_iff.mpr fun a => guardAverage_screen_ae c j a hv
  have hi : ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ (a : Fin 3 ↪ Fin n) l,
      Integrable (fun Q => (Guard.average c j Q v a k l + Guard.average c j (-Q) v a k l) / 2) μ :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun l =>
      guardSignedFrame_integrable_ae c μ j a l v (hv.1 l)
  filter_upwards [hs, hi] with k hks hki l b
  let f (a : Fin 3 ↪ Fin n) (Q : Mat3) (z : Component) :=
    (Guard.average c j Q v a k (Function.update l b z) +
      Guard.average c j (-Q) v a k (Function.update l b z)) / 2
  have hfs (a : Fin 3 ↪ Fin n) (Q : Mat3) : Screen (k b) (f a Q) := by
    have h := screen_smul (2 : ℂ)⁻¹ (screen_add (hks a Q l b) (hks a (-Q) l b))
    change Screen (k b) (fun z => (2 : ℂ)⁻¹ * (Guard.average c j Q v a k (Function.update l b z) +
      Guard.average c j (-Q) v a k (Function.update l b z))) at h
    simpa only [f, div_eq_inv_mul] using h
  have hIs (a : Fin 3 ↪ Fin n) : Screen (k b) (fun z => ∫ Q, f a Q z ∂μ) :=
    screen_integral μ (fun z => hki a (Function.update l b z)) (.of_forall (hfs a))
  have hsum := screen_finsetSum Finset.univ (fun a z => ∫ Q, f a Q z ∂μ) (fun a _ => hIs a)
  have hscaled := screen_smul (((r j : ℂ)^6)⁻¹) hsum
  change Screen (k b) (fun z => ((r j : ℂ)^6)⁻¹ * (∑ a, fun z => ∫ Q, f a Q z ∂μ) z) at hscaled
  simpa only [Guard.triples, f, Finset.sum_apply, div_eq_inv_mul] using hscaled

theorem guardTriples_symmetry (c : Constants) (μ : Measure Mat3) (hμ : Guard.frames μ)
    (j : ℕ) {v : Sector n} (hv : SymmetricSector v) :
    (∀ σ : Equiv.Perm (Fin n), ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ l,
      Guard.triples c μ j v (k ∘ σ) (l ∘ σ) = Guard.triples c μ j v k l) ∧
    ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ l b,
      Screen (k b) fun z => Guard.triples c μ j v k (Function.update l b z) := by
  let : IsProbabilityMeasure μ := hμ.1
  exact ⟨guardTriples_perm_ae c μ j hv, guardTriples_screen_ae c μ j hv⟩

end QG.Scalar.Fields
