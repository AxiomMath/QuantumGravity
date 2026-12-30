import QG.Scalar.Measurements.NullFaces.Operators.FaceTaggedFock
import QG.Boson.Coherent

/-! Totality of coherent waves in the original measured symmetric Fock space. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory.TaggedFock

open QG.ScalarModel QG.Boson QG.Recognition
open private symmetric_mem permPreserving expPart expPart_rep from QG.Scalar.Measurements.NullFaces.Operators.FaceTaggedFock
open private selectorSign selector_coefficient from QG.Boson.Polarize

variable {A : Type} [MeasurableSpace A] (μ : Measure A) [SigmaFinite μ]

private theorem product_memLp {n : ℕ} {f : Fin n → A → ℂ} (hf : ∀ i, MemLp (f i) 2 μ) :
    MemLp (fun x : Shell A n => ∏ i, f i (x i)) 2 (shellMeasure μ n) := by
  have hm : AEStronglyMeasurable (fun x : Shell A n => ∏ i, f i (x i)) (shellMeasure μ n) :=
    Finset.aestronglyMeasurable_fun_prod _ fun i _ =>
      (hf i).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i)
  rw [memLp_two_iff_integrable_sq_norm hm]
  simp only [norm_prod, ← Finset.prod_pow]
  exact Integrable.fintype_prod (μ := fun _ : Fin n => μ)
    (f := fun i x => ‖f i x‖ ^ 2) fun i => (hf i).integrable_norm_pow (by decide)

private def shellPair {n : ℕ} (f : Fin n → A → ℂ) (g : ShellL2 μ n) : ℂ :=
  ∫ x, conj (∏ i, f i (x i)) * g x ∂shellMeasure μ n

private theorem shellPair_perm {n : ℕ} (f : Fin n → A → ℂ) (g : symmetric μ n)
    (σ : Equiv.Perm (Fin n)) : shellPair μ (f ∘ σ) g = shellPair μ f g := by
  let e : Shell A n ≃ᵐ Shell A n := MeasurableEquiv.piCongrLeft (fun _ => A) σ.symm
  have he (x : Shell A n) : e x = x ∘ σ := by
    funext i
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have hp : MeasurePreserving e (shellMeasure μ n) (shellMeasure μ n) := by
    rw [funext he]
    exact permPreserving μ σ
  unfold shellPair
  rw [← hp.integral_comp']
  apply integral_congr_ae
  filter_upwards [(symmetric_mem μ _).mp g.property σ] with x hx
  simp only [Function.comp_apply, he, hx]
  rw [Equiv.prod_comp σ (fun i => f i (x i))]

private theorem shellPair_eq_zero_of_diag {n : ℕ} (g : symmetric μ n)
    (h : ∀ f : A → ℂ, MemLp f 2 μ → shellPair μ (fun _ : Fin n => f) g.val = 0)
    {f : Fin n → A → ℂ} (hf : ∀ i, MemLp (f i) 2 μ) : shellPair μ f g = 0 := by
  let P (τ : Fin n → Fin n) : ℂ := shellPair μ (f ∘ τ) g
  have hdiag (b : Fin n → Bool) :
      (∑ τ : Fin n → Fin n, (if ∀ i, b (τ i) = true then 1 else 0 : ℂ) * P τ) = 0 := by
    let q (i : Fin n) : A → ℂ := if b i then f i else 0
    have hq (i : Fin n) : MemLp (q i) 2 μ := by
      by_cases hi : b i = true
      · simpa [q, hi] using hf i
      · simp [q, hi]
    have hpair (τ : Fin n → Fin n) : shellPair μ (q ∘ τ) g =
        (if ∀ i, b (τ i) = true then 1 else 0 : ℂ) * P τ := by
      by_cases ht : ∀ i, b (τ i) = true
      · have he : q ∘ τ = f ∘ τ := funext fun i => ite_eq_left (ht i)
        rw [he, ite_eq_left ht, one_mul]
      · obtain ⟨i, hi⟩ := not_forall.mp ht
        have hz (x : Shell A n) : (∏ j, q (τ j) (x j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [q, hi])
        simp [shellPair, ht, hz]
    simp_rw [← hpair]
    have hz := h (fun x => ∑ i, q i x) (memLp_finsetSum Finset.univ fun i _ => hq i)
    rw [← hz]
    unfold shellPair
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      simp only [Fintype.prod_sum, map_sum, Finset.sum_mul, Function.comp_apply]
    · intro τ _
      exact (product_memLp μ fun i => hq (τ i)).star.integrable_mul (Lp.memLp g.val)
  have hsum :
      (∑ τ : Fin n → Fin n, (if Function.Surjective τ then 1 else 0 : ℂ) * P τ) = 0 := by
    calc
      _ = ∑ τ : Fin n → Fin n,
          ∑ b : Fin n → Bool, selectorSign b *
            ((if ∀ j, b (τ j) = true then 1 else 0 : ℂ) * P τ) := by
        simp_rw [← mul_assoc, ← Finset.sum_mul, selector_coefficient]
      _ = ∑ b : Fin n → Bool,
          ∑ τ : Fin n → Fin n, selectorSign b *
            ((if ∀ j, b (τ j) = true then 1 else 0 : ℂ) * P τ) := Finset.sum_comm
      _ = 0 := by simp_rw [← Finset.mul_sum, hdiag, mul_zero, Finset.sum_const_zero]
  have hsurj (τ : Fin n → Fin n) :
      (if Function.Surjective τ then 1 else 0 : ℂ) * P τ =
        if Function.Surjective τ then shellPair μ f g else 0 := by
    by_cases ht : Function.Surjective τ
    · rw [ite_eq_left ht, one_mul, ite_eq_left ht]
      exact shellPair_perm μ f g (Equiv.ofBijective τ ht.bijective_of_finite)
    · simp [ht]
  simp_rw [hsurj, ← Finset.sum_filter] at hsum
  let s := (Finset.univ : Finset (Fin n → Fin n)).filter Function.Surjective
  have hs : s.Nonempty := ⟨id, by simp [s, Function.surjective_id]⟩
  have hcard : (s.card : ℂ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hs
  apply (mul_eq_zero.mp ?_).resolve_left hcard
  simpa [s, nsmul_eq_mul] using hsum

private theorem shell_ae_zero_of_products {n : ℕ} (g : ShellL2 μ n)
    (h : ∀ f : Fin n → A → ℂ, (∀ i, MemLp (f i) 2 μ) → shellPair μ f g = 0) :
    g =ᵐ[shellMeasure μ n] 0 := by
  have hrectangle (s : Fin n → Set A) (hs : ∀ i, MeasurableSet (s i))
      (hf : ∀ i, μ (s i) < ∞) : ∫ x in Set.univ.pi s, g x ∂shellMeasure μ n = 0 := by
    let f (i : Fin n) := (s i).indicator (fun _ : A => (1 : ℂ))
    have hz := h f (fun i => memLp_indicator_const 2 (hs i).nullMeasurableSet 1 (Or.inr (hf i).ne))
    rw [← integral_indicator (MeasurableSet.univ_pi hs)]
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans hz
    by_cases hx : x ∈ Set.univ.pi s
    · have hx' := Set.mem_univ_pi.mp hx
      have hp : (∏ i, f i (x i)) = 1 := Finset.prod_eq_one fun i _ =>
        Set.indicator_of_mem (hx' i) _
      rw [Set.indicator_of_mem hx, hp, map_one, one_mul]
    · have ⟨i, hi⟩ := not_forall.mp (mt Set.mem_univ_pi.mpr hx)
      have hz : (∏ j, f j (x j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hi])
      simp [hx, hz]
  have hlocal (m : Fin n → ℕ) :
      ∀ᵐ x ∂shellMeasure μ n, x ∈ Set.univ.pi (fun i => spanningSets μ (m i)) → g x = 0 := by
    let B := Set.univ.pi (fun i => spanningSets μ (m i))
    have hm : ∀ i, MeasurableSet (spanningSets μ (m i)) := fun _ => measurableSet_spanningSets _ _
    have hB : MeasurableSet B := MeasurableSet.univ_pi hm
    have hfin : shellMeasure μ n B < ∞ := by
      change Measure.pi (fun _ : Fin n => μ) B < ∞
      rw [show B = Set.univ.pi (fun i => spanningSets μ (m i)) from rfl, Measure.pi_pi]
      exact ENNReal.prod_lt_top fun i _ => measure_spanningSets_lt_top μ (m i)
    let : IsFiniteMeasure ((shellMeasure μ n).restrict B) := ⟨by simpa using hfin⟩
    have hi : Integrable g ((shellMeasure μ n).restrict B) :=
      ((Lp.memLp g).restrict B).integrable (by norm_num)
    apply (ae_restrict_iff' hB).mp
    have hall : ∀ s : Set (Shell A n), MeasurableSet s →
        ∫ x in s, g x ∂((shellMeasure μ n).restrict B) = 0 := by
      have huniv : (∫ x, g x ∂((shellMeasure μ n).restrict B)) = 0 :=
        hrectangle (fun i => spanningSets μ (m i)) hm
        (fun i => measure_spanningSets_lt_top μ (m i))
      intro s hs
      induction s, hs using MeasurableSpace.induction_on_inter
          (generateFrom_pi (α := fun _ : Fin n => A)).symm
          (isPiSystem_pi (α := fun _ : Fin n => A)) with
      | empty => simp
      | basic s hs =>
        obtain ⟨s, hs, rfl⟩ := hs
        rw [Measure.restrict_restrict (MeasurableSet.univ_pi (Set.mem_univ_pi.mp hs))]
        change ∫ x in Set.univ.pi s ∩ Set.univ.pi _, g x ∂shellMeasure μ n = 0
        rw [← Set.pi_inter_distrib]
        exact hrectangle _ (fun i => (hs i (Set.mem_univ i)).inter (hm i))
          (fun i => (measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top μ (m i)))
      | compl s hs hz =>
        simpa [hz, huniv] using integral_add_compl hs hi
      | iUnion s hdisj hs hz =>
        simp [integral_iUnion hs hdisj hi.integrableOn, hz]
    exact hi.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => hall s hs
  filter_upwards [ae_all_iff.mpr hlocal] with x hx
  have he (i : Fin n) : ∃ k, x i ∈ spanningSets μ k := by
    apply Set.mem_iUnion.mp
    rw [iUnion_spanningSets]
    exact Set.mem_univ _
  choose m hm using he
  exact hx m (Set.mem_univ_pi.mpr hm)

private theorem diagonal_pair_zero {n : ℕ} (g : Space μ) {f : A → ℂ} (hf : MemLp f 2 μ)
    (h : ∀ z : ℂ, ⟪coherent μ (hf.const_mul z), g⟫_ℂ = 0) :
    shellPair μ (fun _ : Fin n => f) (g n) = 0 := by
  let a (m : ℕ) := ⟪expPart μ hf m, g m⟫_ℂ
  have hs (z : ℂ) : HasSum (fun m => a m * z ^ m) 0 := by
    rw [← h (conj z)]
    refine (lp.hasSum_inner (coherent μ (hf.const_mul (conj z))) g).congr_fun ?_
    intro m
    symm
    change ⟪(expPart μ (hf.const_mul (conj z)) m : ShellL2 μ m), (g m).val⟫_ℂ =
      ⟪(expPart μ hf m : ShellL2 μ m), (g m).val⟫_ℂ * z ^ m
    rw [L2.inner_def, L2.inner_def, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [expPart_rep μ (hf.const_mul (conj z)) m, expPart_rep μ hf m] with x hx hy
    rw [hx, hy]
    simp only [RCLike.inner_apply', expShell, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, map_div₀, map_mul, map_pow, Complex.conj_conj]
    ring
  have ha : a n = 0 := power_coeff_zero hs n
  have he : a n = conj ((Real.sqrt n.factorial : ℂ)⁻¹) * shellPair μ (fun _ : Fin n => f) (g n).val := by
    change ⟪(expPart μ hf n : ShellL2 μ n), (g n).val⟫_ℂ = _
    rw [L2.inner_def, shellPair, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [expPart_rep μ hf n] with x hx
    rw [hx, RCLike.inner_apply']
    simp only [expShell, div_eq_mul_inv, map_mul]
    ring
  have hne : conj ((Real.sqrt n.factorial : ℂ)⁻¹) ≠ 0 :=
    (map_ne_zero _).mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
  exact (mul_eq_zero.mp (he.symm.trans ha)).resolve_left hne

/-- Coherent vectors of square-integrable amplitudes span the entire tagged Fock space. -/
theorem coherent_total :
    Total (fun f : {f : A → ℂ // MemLp f 2 μ} => coherent μ f.property) := by
  rw [totalSpan, Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro g hg
  have hz (f : A → ℂ) (hf : MemLp f 2 μ) : ⟪coherent μ hf, g⟫_ℂ = 0 := by
    apply (Submodule.mem_orthogonal _ _).mp hg
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      (Set.mem_range_self (⟨f, hf⟩ : {f : A → ℂ // MemLp f 2 μ})))
  apply lp.ext
  funext n
  apply Subtype.ext
  apply Lp.ext
  change (g n).val =ᵐ[shellMeasure μ n] (0 : ShellL2 μ n)
  refine (shell_ae_zero_of_products μ (g n).val fun f hf => ?_).trans (Lp.coeFn_zero _ _ _).symm
  exact shellPair_eq_zero_of_diag μ (g n) (fun f hf =>
    diagonal_pair_zero μ g hf (fun z => hz _ (hf.const_mul z))) hf

def coherentOfLp (f : Lp ℂ 2 μ) : Space μ := coherent μ (Lp.memLp f)

theorem coherentOfLp_inner (f g : Lp ℂ 2 μ) :
    ⟪coherentOfLp μ f, coherentOfLp μ g⟫_ℂ = Complex.exp ⟪f, g⟫_ℂ := by
  rw [coherentOfLp, coherentOfLp, coherent_inner, L2.inner_def]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change conj (f x) * g x = ⟪f x, g x⟫_ℂ
  rw [RCLike.inner_apply']

theorem coherent_congr {f g : A → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : f =ᵐ[μ] g) : coherent μ hf = coherent μ hg := by
  apply lp.ext
  funext n
  apply Subtype.ext
  apply Lp.ext
  change (expPart μ hf n).val =ᵐ[shellMeasure μ n] (expPart μ hg n).val
  refine (expPart_rep μ hf n).trans (EventuallyEq.trans ?_ (expPart_rep μ hg n).symm)
  filter_upwards [Measure.ae_eq_pi (fun _ : Fin n => h)] with x hx
  exact congrArg (fun y : Fin n → ℂ => (∏ i, y i) / (Real.sqrt n.factorial : ℂ)) hx

theorem continuous_coherentOfLp : Continuous (coherentOfLp μ) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  have he (g : Lp ℂ 2 μ) :
      dist (coherentOfLp μ g) (coherentOfLp μ f)
        = Real.sqrt ((Complex.exp ⟪g, g⟫_ℂ).re + (Complex.exp ⟪f, f⟫_ℂ).re -
          2 * (Complex.exp ⟪g, f⟫_ℂ).re) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (_ - _)), norm_sub_sq (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ) (coherentOfLp μ g),
      norm_sq_eq_re_inner (𝕜 := ℂ) (coherentOfLp μ f), sub_add_eq_add_sub]
    simp only [coherentOfLp_inner, RCLike.re_eq_complex_re]
  change Tendsto (coherentOfLp μ) (𝓝 f) (𝓝 (coherentOfLp μ f))
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [he]
  have ht : Tendsto (fun g : Lp ℂ 2 μ => g) (𝓝 f) (𝓝 f) := tendsto_id
  have hc : Tendsto (fun _ : Lp ℂ 2 μ => f) (𝓝 f) (𝓝 f) := tendsto_const_nhds
  have hg := (Complex.continuous_re.tendsto _).comp (ht.inner (𝕜 := ℂ) ht).cexp
  have hf := (Complex.continuous_re.tendsto _).comp (ht.inner (𝕜 := ℂ) hc).cexp
  have hlim := ((hg.add_const (Complex.exp ⟪f, f⟫_ℂ).re).sub (hf.const_mul 2)).sqrt
  simpa only [Function.comp_apply, two_mul, sub_self, Real.sqrt_zero] using hlim

/-- The coherent vectors of finite linear combinations of a complete one-body basis are total. -/
theorem coherent_finite_total {I : Type} (b : HilbertBasis I ℂ (Lp ℂ 2 μ)) :
    Total (fun z : I →₀ ℂ => coherentOfLp μ (Finsupp.linearCombination ℂ (⇑b) z)) := by
  rw [totalSpan]
  apply Dense.of_closure
  apply ((totalSpan _).mp (coherent_total μ)).mono
  change Submodule.span ℂ _ ≤ (Submodule.span ℂ _).topologicalClosure
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨f, hf⟩, rfl⟩
  have he : coherentOfLp μ (hf.toLp f) = coherent μ hf :=
    coherent_congr μ _ _ hf.coeFn_toLp
  change coherent μ hf ∈ _
  rw [← he]
  let W := Set.range (Finsupp.linearCombination ℂ (⇑b))
  have hd : Dense W := by
    change Dense (Set.range (Finsupp.linearCombination ℂ (⇑b)))
    rw [← LinearMap.coe_range, Finsupp.range_linearCombination,
      Submodule.dense_iff_topologicalClosure_eq_top]
    exact b.dense_span
  have h := image_closure_subset_closure_image (continuous_coherentOfLp μ)
    (s := W) ⟨hf.toLp f, hd _, rfl⟩
  apply closure_mono _ h
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  exact Submodule.subset_span (Set.mem_range_self z)

end QG.Scalar.Laboratory.TaggedFock
