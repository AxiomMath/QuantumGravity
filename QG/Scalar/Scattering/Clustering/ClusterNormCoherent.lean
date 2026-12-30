import QG.Scalar.Scattering.Clustering.ClusterSpacelike

/-! Norm factorization for finite sums of coherent vectors. -/

noncomputable section

open Filter
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson

private theorem clusterNorm_pure_sum {H : Hilbert} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → H.E) (v : κ → H.E) (a : ι → ℂ) (b : κ → ℂ) :
    orderedPure (∑ i, a i • u i) (∑ j, b j • v j) =
      ∑ i, ∑ j, (a i*b j) • orderedPure (u i) (v j) := by
  apply orderedPure_ext
  intro x y
  simp only [orderedPure_inner, inner_sum, inner_smul_right, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem clusterNorm_multiplies_sum {H : Hilbert} (S : Sectors H) (ħ : ℝ)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u : ι → H.E} {v : κ → H.E} {w : ι → κ → H.E}
    (hw : ∀ i j, Multiplies (S.fock ħ) (u i) (v j) (w i j)) (a : ι → ℂ) (b : κ → ℂ) :
    Multiplies (S.fock ħ) (∑ i, a i • u i) (∑ j, b j • v j) (∑ i, ∑ j, (a i*b j) • w i j) := by
  rw [multiplies_iff_orderedCount]
  intro n
  have hCount (i j) := (multiplies_iff_orderedCount S ħ _ _ _).mp (hw i j) n
  simp only [map_sum, map_smul, hCount, clusterNorm_pure_sum, Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.range (n+1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

variable {c : Constants} {x : Realized c} (S : Sectors x.H)
private theorem clusterNorm_expansion (hF : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    {k : ℕ} {ι : Fin k → Type*} [∀ i, Fintype (ι i)]
    (f : ∀ i, ι i → Amp) (hf : ∀ i j, Amplitude (f i j)) (a : ∀ i, ι i → ℂ)
    (y : Fin k → Four) :
    BosonProduct x (List.ofFn fun i => freeTranslation x (y i) (∑ j, a i j • S.expVec (f i j)))
      (∑ r : ∀ i, ι i, (∏ i, a i (r i)) • S.expVec (∑ i, translateAmp (y i) (f i (r i)))) := by
  simp only [map_sum, map_smul, freeTranslation_expVec S hF, hf]
  induction k with
  | zero =>
    let : Unique ((i : Fin 0) → ι i) := ⟨⟨fun i => Fin.elim0 i⟩, fun r => funext fun i => i.elim0⟩
    simp only [List.ofFn_zero, BosonProduct, Fintype.sum_unique, Fin.sum_univ_zero, Fin.prod_univ_zero,
      one_smul]
    exact ho.symm
  | succ k ih =>
    let g (r : ∀ i : Fin k, ι i.succ) := ∑ i : Fin k, translateAmp (y i.succ) (f i.succ (r i))
    let b (r : ∀ i : Fin k, ι i.succ) := ∏ i : Fin k, a i.succ (r i)
    have hTail := ih (fun i j => f i.succ j) (fun i j => hf i.succ j)
      (fun i j => a i.succ j) (fun i => y i.succ)
    have hAmp (r : ∀ i : Fin k, ι i.succ) : Amplitude (g r) := by
      unfold g
      classical
      have hSum (s : Finset (Fin k)) :
          Amplitude (∑ i ∈ s, translateAmp (y i.succ) (f i.succ (r i))) := by
        induction s using Finset.induction_on with
        | empty => simpa only [Finset.sum_empty] using zero_amplitude
        | insert i s hi hs =>
          rw [Finset.sum_insert hi]
          exact amplitude_add (translate_valid _ (hf i.succ (r i))) hs
      exact hSum Finset.univ
    have hJoin (j : ι 0) (r : ∀ i : Fin k, ι i.succ) :
        Multiplies (S.fock c.hbar) (S.expVec (translateAmp (y 0) (f 0 j))) (S.expVec (g r))
          (S.expVec (translateAmp (y 0) (f 0 j) + g r)) :=
      multiplies_expVec_add S c.hbar (translate_valid _ (hf 0 j)) (hAmp r)
    rw [List.ofFn_succ]
    rw [← Equiv.sum_comp (Fin.consEquiv ι) _, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    refine ⟨∑ r, b r • S.expVec (g r), hTail, ?_⟩
    rw [hF]
    exact clusterNorm_multiplies_sum S c.hbar hJoin (a 0) b

private theorem clusterNorm_span_representation {H : Hilbert} (S : Sectors H) {u : H.E}
    (hu : u ∈ Submodule.span ℂ {v : H.E | ∃ f, Amplitude f ∧ v = S.expVec f}) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Amp) (a : ι → ℂ),
      (∀ i, Amplitude (f i)) ∧ (∑ i, a i • S.expVec (f i)) = u := by
  classical
  let e (f : ValidAmp) := S.expVec f
  have hSet : Set.range e = {v : H.E | ∃ f, Amplitude f ∧ v = S.expVec f} := by
    ext v
    exact ⟨fun ⟨f, he⟩ => ⟨f, f.property, he.symm⟩, fun ⟨f, hf, he⟩ => ⟨⟨f,hf⟩, he.symm⟩⟩
  rw [← hSet] at hu
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
  refine ⟨a.support, inferInstance, fun i => i.val.val, fun i => a i.val, fun i => i.val.property, ?_⟩
  change (∑ i : a.support, a i • e i) = u
  exact (Finset.sum_finset_coe (fun i => a i • e i) a.support).trans ha

/-- The canonical product norm factors in the spacelike limit for finite
linear combinations of coherent vectors. -/
theorem tendsto_bosonProduct_norm_coherentSpan (hF : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    {k : ℕ} (u : Fin k → x.H.E)
    (hu : ∀ i, u i ∈ Submodule.span ℂ {v : x.H.E | ∃ f, Amplitude f ∧ v = S.expVec f})
    (y : ℕ → Fin k → Four)
    (hSep : ∀ i j, i ≠ j → Tendsto (fun m =>
      minkowski (y m i-y m j) (y m i-y m j)) atTop atTop)
    {w : ℕ → x.H.E}
    (hw : ∀ m, BosonProduct x (List.ofFn fun i => freeTranslation x (y m i) (u i)) (w m)) :
    Tendsto (fun m => ‖w m‖) atTop (𝓝 (∏ i, ‖u i‖)) := by
  classical
  choose ι hι f a hf he using fun i => clusterNorm_span_representation S (hu i)
  let (i : Fin k) : Fintype (ι i) := hι i
  let C (r : ∀ i, ι i) := ∏ i, a i (r i)
  let E (m : ℕ) (r : ∀ i, ι i) := S.expVec (∑ i, translateAmp (y m i) (f i (r i)))
  have hExpand (m : ℕ) : w m = ∑ r, C r • E m r := by
    apply bosonProduct_unique S hF (hw m)
    simpa only [he] using clusterNorm_expansion S hF ho f hf a (y m)
  have hTerms (r s : ∀ i, ι i) : Tendsto (fun m => ⟪E m r, E m s⟫_ℂ) atTop
      (𝓝 (∏ i, ⟪S.expVec (f i (r i)), S.expVec (f i (s i))⟫_ℂ)) :=
    tendsto_coherentProduct_inner_spacelike S _ _ (fun i => hf i (r i)) (fun i => hf i (s i)) y hSep
  have hL (r s : ∀ i, ι i) := (hTerms r s).const_mul (conj (C r) * C s)
  have hSum := tendsto_finsetSum Finset.univ fun r _ =>
    tendsto_finsetSum Finset.univ fun s _ => hL r s
  have hInner (m : ℕ) : ⟪w m,w m⟫_ℂ =
      ∑ r, ∑ s, (conj (C r)*C s) * ⟪E m r, E m s⟫_ℂ := by
    rw [hExpand m]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  have hLimit : (∏ i, ⟪u i,u i⟫_ℂ) =
      ∑ r, ∑ s, (conj (C r)*C s) * (∏ i, ⟪S.expVec (f i (r i)), S.expVec (f i (s i))⟫_ℂ) := by
    let P (i : Fin k) (j l : ι i) :=
      (conj (a i j)*a i l) * ⟪S.expVec (f i j), S.expVec (f i l)⟫_ℂ
    have hSite (i : Fin k) : ⟪u i,u i⟫_ℂ = ∑ j, ∑ l, P i j l := by
      rw [← he i]
      simp only [P, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hSite]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [P, C, map_prod, ← Finset.prod_mul_distrib]
  have hConverge : Tendsto (fun m => ⟪w m,w m⟫_ℂ) atTop (𝓝 (∏ i, ⟪u i,u i⟫_ℂ)) := by
    simpa only [hInner, hLimit] using hSum
  have hNorm := hConverge.norm
  simp only [inner_self_eq_norm_sq_to_K, norm_pow, norm_prod, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), Finset.prod_pow] at hNorm
  have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hNorm
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (Finset.prod_nonneg (fun i _ => norm_nonneg (u i)))] using hSqrt

end QG.Scalar.Scattering
