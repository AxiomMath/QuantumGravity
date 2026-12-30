import QG.Scalar.Fields.Newton.Spin.NewtonSpinProduct

/-! Bounded insertion of a fixed coherent amplitude in complementary spin slots. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Finsupp

set_option autoImplicit false

/-- The unsymmetrized momentum and spin sector in occupation `k`. -/
abbrev NewtonSpin (k : ℕ) :=
  Lp (EuclideanSpace ℂ (Spins k)) 2 (volume : Measure (Shell k))

variable {k : ℕ}

private def spinLeg (s : Finset (Fin k)) (f g : Amp) (j : Fin k) : Amp :=
  if j ∈ s then g else f

private theorem spinLeg_valid (s : Finset (Fin k)) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (j : Fin k) : Amplitude (spinLeg s f g j) := by
  unfold spinLeg
  split_ifs <;> assumption

private theorem spinMixed_mem (s : Finset (Fin k)) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    MemLp (fun q : Shell k => (WithLp.toLp 2 (productSector (spinLeg s f g) q) :
      EuclideanSpace ℂ (Spins k))) 2 volume :=
  (EuclideanSpace.equiv (Spins k) ℂ).symm.toContinuousLinearMap.comp_memLp'
    (MemLp.of_eval (product_mem (spinLeg_valid s hf hg)))

/-- The Cartesian product with the variable amplitude in `s` and the
fixed amplitude in the complementary slots. -/
def newtonSpinMixed (s : Finset (Fin k)) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) : NewtonSpin k :=
  (spinMixed_mem s hf hg).toLp _

theorem newtonSpinMixed_ae_eq (s : Finset (Fin k)) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    ∀ᵐ q : Shell k ∂volume, ∀ i : Spins k, newtonSpinMixed s hf hg q i =
      ∏ j, if j ∈ s then g (q j) (i j) else f (q j) (i j) := by
  filter_upwards [(spinMixed_mem s hf hg).coeFn_toLp] with q hq
  intro i
  change newtonSpinMixed s hf hg q i = _
  rw [show newtonSpinMixed s hf hg q i = productSector (spinLeg s f g) q i from
    congrArg (· i) hq]
  simp only [productSector, spinLeg, ite_apply]

private theorem spin_prod_split (s : Finset (Fin k)) (u v : Fin k → ℂ) :
    (∏ j, if j ∈ s then u j else v j) = (∏ j ∈ s, u j) * ∏ j ∈ Finset.univ \ s, v j := by
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_notMem_eq_sdiff]

private theorem spinMixed_inner (s : Finset (Fin k)) {f g g' : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (hg' : Amplitude g') :
    ⟪newtonSpinMixed s hf hg, newtonSpinMixed s hf hg'⟫_ℂ =
      ((normAmp f ^ (k - s.card) : ℝ) : ℂ)^2 *
        ⟪newtonSpinProduct s.card hg, newtonSpinProduct s.card hg'⟫_ℂ := by
  calc
    _ = sectorInner (productSector (spinLeg s f g)) (productSector (spinLeg s f g')) := by
      rw [L2.inner_def, sectorInner]
      apply integral_congr_ae
      filter_upwards [newtonSpinMixed_ae_eq s hf hg, newtonSpinMixed_ae_eq s hf hg'] with q hq hq'
      simp only [PiLp.inner_apply, RCLike.inner_apply', hq, hq', productSector, spinLeg, ite_apply]
    _ = ∏ j, if j ∈ s then pairAmp g g' else pairAmp f f := by
      rw [product_inner]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j ∈ s <;> simp [spinLeg, hj]
    _ = _ := by
      rw [spin_prod_split, Finset.prod_const, Finset.prod_const,
        Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin,
        pair_norm_sq hf, newtonSpinProduct_inner, Complex.ofReal_pow,
        pow_right_comm (normAmp f : ℂ) 2 (k - s.card), mul_comm]

private theorem extend_scaled_gram {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (x : ι → E) (y : ι → F) {K : ℝ} (hK : 0 ≤ K)
    (hGram : ∀ i j, ⟪y i, y j⟫_ℂ = (K : ℂ)^2 * ⟪x i, x j⟫_ℂ) :
    ∃ U : E →L[ℂ] F, ‖U‖ ≤ K ∧ ∀ i, U (x i) = y i := by
  let e₀ := linearCombination ℂ x
  let f₀ := linearCombination ℂ y
  let V := e₀.range.topologicalClosure
  let inclusion := Submodule.inclusion e₀.range.le_topologicalClosure
  let e := inclusion.comp e₀.rangeRestrict
  have hInclusion : DenseRange inclusion := by
    apply (denseRange_inclusion_iff (s := (e₀.range : Set E)) e₀.range.le_topologicalClosure).mpr
    rw [Submodule.topologicalClosure_coe]
  have hRange : Set.range e₀.rangeRestrict = Set.univ := Set.range_eq_univ.mpr fun ⟨_, hv⟩ => by
    obtain ⟨a, ha⟩ := hv
    exact ⟨a, Subtype.ext ha⟩
  have he : DenseRange e := by
    simpa only [e, LinearMap.coe_comp, DenseRange, Set.range_comp, hRange, Set.image_univ]
      using hInclusion
  have hNorm (a : ι →₀ ℂ) : ‖f₀ a‖ ≤ K * ‖e a‖ := by
    change ‖f₀ a‖ ≤ K * ‖e₀ a‖
    have hInner : ⟪f₀ a, f₀ a⟫_ℂ = (K : ℂ)^2 * ⟪e₀ a, e₀ a⟫_ℂ := by
      simp only [f₀, e₀, linearCombination_apply, Finsupp.sum, sum_inner, inner_smul_left,
        inner_sum, inner_smul_right, hGram, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hSq : ‖f₀ a‖ ^ 2 = (K * ‖e₀ a‖) ^ 2 := by
      apply Complex.ofReal_injective
      push_cast
      rw [mul_pow]
      simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] using hInner
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp hSq.le
  let _ : CompleteSpace V := (Submodule.isClosed_topologicalClosure e₀.range).completeSpace_coe
  let U₀ := f₀.extendOfNorm e
  let U := U₀.comp V.orthogonalProjectionOnto
  refine ⟨U, ?_, fun i => ?_⟩
  · apply U.opNorm_le_bound hK
    intro v
    change ‖U₀ (V.orthogonalProjectionOnto v)‖ ≤ K * ‖v‖
    exact (LinearMap.norm_extendOfNorm_apply_le he K hNorm _).trans
      (mul_le_mul_of_nonneg_left (V.norm_orthogonalProjectionOnto_apply_le v) hK)
  · have hApply (a : ι →₀ ℂ) : U (e₀ a) = f₀ a := by
      change U₀ (V.orthogonalProjectionOnto (e₀ a)) = f₀ a
      have hProj : V.orthogonalProjectionOnto (e₀ a) = e a :=
        V.orthogonalProjectionOnto_mem_subspace_eq_self (e a)
      rw [hProj]
      exact LinearMap.extendOfNorm_eq he ⟨K, hNorm⟩ a
    simpa only [e₀, f₀, linearCombination_single, one_smul] using hApply (Finsupp.single i 1)

/-- Inserting a fixed label in the complementary slots costs one factor of
its norm per inserted slot. The map is defined on the entire input sector. -/
theorem newton_spin_insert (s : Finset (Fin k)) {l : ℕ} (hs : s.card = l)
    {f : Amp} (hf : Amplitude f) :
    ∃ U : NewtonSpin l →L[ℂ] NewtonSpin k, ‖U‖ ≤ normAmp f ^ (k - l) ∧
      ∀ {g : Amp} (hg : Amplitude g), U (newtonSpinProduct l hg) = newtonSpinMixed s hf hg := by
  subst l
  obtain ⟨U, hU, hApply⟩ := extend_scaled_gram
    (fun g : ValidAmp => newtonSpinProduct s.card g.property)
    (fun g : ValidAmp => newtonSpinMixed s hf g.property)
    (pow_nonneg (Real.sqrt_nonneg _) _) (fun g g' => spinMixed_inner s hf g.property g'.property)
  exact ⟨U, hU, fun {g} hg => hApply ⟨g, hg⟩⟩

end QG.Scalar.Fields
