import QG.Boson.Completion
import QG.Boson.Diagonal
import QG.Scalar.Measurements.NullFaces.Operators.FaceStepEnergy

/-! Symmetric Fock coordinates on the measured space of tagged momenta
and polarizations. The component index is part of each particle's coordinate. -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory.TaggedFock

open QG.ScalarModel QG.Boson QG.Recognition

variable {A : Type} [MeasurableSpace A] (μ : Measure A) [SigmaFinite μ]

abbrev Shell (A : Type) (n : ℕ) := Fin n → A

abbrev shellMeasure (n : ℕ) : Measure (Shell A n) := Measure.pi fun _ => μ

abbrev ShellL2 (n : ℕ) := Lp ℂ 2 (shellMeasure μ n)

private theorem permPreserving {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Shell A n => x ∘ σ) (shellMeasure μ n) (shellMeasure μ n) := by
  have h : (fun x : Shell A n => x ∘ σ) =
      MeasurableEquiv.piCongrLeft (fun _ => A) σ.symm := by
    funext x i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rw [h]
  exact measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ.symm

private def permLinear {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ShellL2 μ n →L[ℂ] ShellL2 μ n :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (permPreserving μ σ)).toContinuousLinearMap

/-- The closed subspace of waves symmetric under simultaneous exchange of
all coordinates of two particles, including their tags and polarizations. -/
def symmetric (n : ℕ) : Submodule ℂ (ShellL2 μ n) :=
  ⨅ σ : Equiv.Perm (Fin n), (permLinear μ σ - ContinuousLinearMap.id ℂ _).ker

private theorem symmetric_mem {n : ℕ} (v : ShellL2 μ n) :
    v ∈ symmetric μ n ↔ ∀ σ : Equiv.Perm (Fin n), ∀ᵐ x ∂shellMeasure μ n, v (x ∘ σ) = v x := by
  simp only [symmetric, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
    ContinuousLinearMap.id_apply, sub_eq_zero]
  refine ⟨fun h σ => ?_, fun h σ => ?_⟩
  · have ha := Lp.coeFn_compMeasurePreserving v (permPreserving μ σ)
    change (fun x => permLinear μ σ v x) =ᵐ[shellMeasure μ n] (fun x => v (x ∘ σ)) at ha
    rw [h σ] at ha
    exact ha.symm
  · apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving v (permPreserving μ σ)).trans (h σ)

private theorem symmetric_closed (n : ℕ) : IsClosed (symmetric μ n : Set (ShellL2 μ n)) := by
  rw [symmetric, Submodule.coe_iInf]
  exact isClosed_iInter fun σ => (permLinear μ σ - ContinuousLinearMap.id ℂ _).isClosed_ker

instance (n : ℕ) : CompleteSpace (symmetric μ n) := (symmetric_closed μ n).completeSpace_coe

abbrev Space := lp (fun n => symmetric μ n) 2

section Hilbert

variable [MeasurableSpace.CountablyGenerated A]

private instance (n : ℕ) : MeasurableSpace.CountablyGenerated (Shell A n) := by
  let B := MeasurableSpace.countableGeneratingSet A
  refine ⟨⋃ i : Fin n, (Set.preimage (fun x : Shell A n => x i)) '' B,
    Set.countable_iUnion fun _ => (MeasurableSpace.countable_countableGeneratingSet (α := A)).image _, ?_⟩
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · change (⨆ i : Fin n, MeasurableSpace.comap (fun x : Shell A n => x i) ‹MeasurableSpace A›) ≤ _
    apply iSup_le
    intro i
    have he : MeasurableSpace.comap (fun x : Shell A n => x i) ‹MeasurableSpace A› =
        MeasurableSpace.generateFrom ((Set.preimage (fun x : Shell A n => x i)) '' B) := by
      rw [← MeasurableSpace.comap_generateFrom]
      rw [MeasurableSpace.generateFrom_countableGeneratingSet]
    rw [he]
    exact MeasurableSpace.generateFrom_mono (Set.subset_iUnion (fun j : Fin n => (Set.preimage (fun x : Shell A n => x j)) '' B) i)
  · intro s hs
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs
    obtain ⟨t, ht, rfl⟩ := hi
    exact measurable_pi_apply i (MeasurableSpace.measurableSet_countableGeneratingSet ht)

private instance (n : ℕ) : SeparableSpace (symmetric μ n) := by
  let : IsSeparable (shellMeasure μ n) := isSeparable_of_sigmaFinite _
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology (ShellL2 μ n) := Lp.SecondCountableTopology
  exact Topology.IsEmbedding.subtypeVal.separableSpace

private theorem separable_space : SeparableSpace (Space μ) := by
  let finiteSum (s : Finset ℕ) (f : ∀ i : s, symmetric μ i) : Space μ :=
    ∑ i : s, lp.single 2 i.1 (f i)
  let D := ⋃ s : Finset ℕ, Set.range (finiteSum s)
  have hD : IsSeparable D := by
    refine IsSeparable.iUnion fun s => isSeparable_range ?_
    exact continuous_finsetSum _ fun i _ =>
      (lp.isometry_single (p := 2) (E := fun n => symmetric μ n) i.1).continuous.comp (continuous_apply i)
  have hdense : Dense D := by
    intro v
    refine mem_closure_of_tendsto (lp.hasSum_single (by simp) v) (Eventually.of_forall fun s => ?_)
    refine Set.mem_iUnion.mpr ⟨s, (fun i => v i.1), ?_⟩
    exact Finset.sum_coe_sort s (fun i => lp.single 2 i (v i))
  exact hdense.isSeparable_iff.mp hD

def hilbert : Hilbert where
  E := Space μ
  separable := separable_space μ

def coordinates (n : ℕ) : (hilbert μ).E →ₗ[ℂ] ShellL2 μ n :=
  (symmetric μ n).subtype.comp (lp.evalCLM ℂ (E := fun n => symmetric μ n) (p := 2) n).toLinearMap

theorem coordinates_norm (v : (hilbert μ).E) :
    HasSum (fun n => ‖coordinates μ n v‖ ^ 2) (‖v‖ ^ 2) := by
  change Space μ at v
  convert Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) v v) using 1
  · funext n
    exact norm_sq_eq_re_inner (𝕜 := ℂ) (v n)
  · exact norm_sq_eq_re_inner (𝕜 := ℂ) v

theorem ext {v w : (hilbert μ).E}
    (h : ∀ n, coordinates μ n v =ᵐ[shellMeasure μ n] coordinates μ n w) : v = w :=
  lp.ext (funext fun n => Subtype.ext (Lp.ext (h n)))

private def cutPart {n : ℕ} (u : symmetric μ n) {q : Shell A n → ℝ}
    (hperm : ∀ σ : Equiv.Perm (Fin n), ∀ x, q (x ∘ σ) = q x)
    {s : Set ℝ} (hs : MeasurableSet (q ⁻¹' s)) :
    symmetric μ n := by
  let f := (q ⁻¹' s).indicator (u : ShellL2 μ n)
  have hf := (Lp.memLp (u : ShellL2 μ n)).indicator hs.nullMeasurableSet
  refine ⟨hf.toLp f, (symmetric_mem μ _).mpr fun σ => ?_⟩
  filter_upwards [hf.coeFn_toLp, (permPreserving μ σ).quasiMeasurePreserving.ae hf.coeFn_toLp,
    (symmetric_mem μ _).mp u.property σ] with x hx hxσ hu
  rw [hx, hxσ]
  simp [Set.indicator, hperm σ x, hu]

private theorem spectrum_exists (b : A → ℝ) (hb : Measurable b) :
    ∃ S : Spectrum (hilbert μ), ∀ s, MeasurableSet s →
      ∀ (v : (hilbert μ).E) n, ∀ᵐ x ∂shellMeasure μ n,
        coordinates μ n (S.P s v) x =
          if (∑ i, b (x i)) ∈ s then coordinates μ n v x else 0 := by
  let q (n : ℕ) (x : Shell A n) := ∑ i, b (x i)
  have hq n : Measurable (q n) := Finset.measurable_sum _ fun i _ => hb.comp (measurable_pi_apply i)
  refine QG.Spectral.sectorSpectral (shellMeasure μ) (coordinates μ) (coordinates_norm μ)
    q hq ?_
  intro s hs v
  change Space μ at v
  let mask n (u : symmetric μ n) := cutPart μ u (q := q n)
    (fun σ x => Equiv.sum_comp σ fun i => b (x i)) (hq n hs)
  have hpart (n : ℕ) : ‖mask n (v n)‖ ≤ ‖v n‖ := by
    change ‖(mask n (v n) : ShellL2 μ n)‖ ≤ ‖(v n : ShellL2 μ n)‖
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(MemLp.indicator (hq n hs).nullMeasurableSet
      (Lp.memLp (v n : ShellL2 μ n))).coeFn_toLp] with x hx
    change ‖(mask n (v n) : ShellL2 μ n) x‖ ≤ _
    change (mask n (v n) : ShellL2 μ n) x = _ at hx
    rw [hx]
    by_cases h : q n x ∈ s <;> simp [Set.indicator, h]
  let v' : Space μ := ⟨fun n => mask n (v n), (lp.memℓp v).mono' hpart⟩
  refine ⟨v', fun n => ?_⟩
  filter_upwards [(MemLp.indicator (hq n hs).nullMeasurableSet
    (Lp.memLp (v n : ShellL2 μ n))).coeFn_toLp] with x hx
  change (mask n (v n) : ShellL2 μ n) x = if q n x ∈ s then (v n : ShellL2 μ n) x else 0
  change (mask n (v n) : ShellL2 μ n) x = _ at hx
  simpa [Set.indicator] using hx

/-- The additive one-body spectrum on literal tagged shells. -/
def spectrum {b : A → ℝ} (hb : Measurable b) : Spectrum (hilbert μ) :=
  (spectrum_exists μ b hb).choose

theorem spectrum_event {b : A → ℝ} (hb : Measurable b) {s : Set ℝ} (hs : MeasurableSet s)
    (v : (hilbert μ).E) (n : ℕ) :
    ∀ᵐ x ∂shellMeasure μ n, coordinates μ n ((spectrum μ hb).P s v) x =
      if (∑ i, b (x i)) ∈ s then coordinates μ n v x else 0 :=
  (spectrum_exists μ b hb).choose_spec s hs v n

theorem spectrum_phase {b : A → ℝ} (hb : Measurable b) (t : ℝ)
    (v : (hilbert μ).E) (n : ℕ) :
    ∀ᵐ x ∂shellMeasure μ n, coordinates μ n ((spectrum μ hb).bounded (wave t) v) x =
      wave t (∑ i, b (x i)) * coordinates μ n v x :=
  QG.Spectral.sectorBounded (coordinates_norm μ)
    (fun _ => Finset.measurable_sum _ fun i _ => hb.comp (measurable_pi_apply i))
    (fun _ hs => spectrum_event μ hb hs) (waveBB t) v n

theorem spectrum_cut_mono {a b : A → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hab : ∀ᵐ x ∂μ, a x ≤ b x) (W : ℝ) (v : (hilbert μ).E)
    (hv : (spectrum μ hb).P (Iic W) v = v) : (spectrum μ ha).P (Iic W) v = v := by
  apply ext μ
  intro n
  have hlegs : ∀ᵐ x ∂shellMeasure μ n, ∀ i, a (x i) ≤ b (x i) :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i).ae hab
  filter_upwards [spectrum_event μ ha measurableSet_Iic v n,
    spectrum_event μ hb measurableSet_Iic v n, hlegs] with x hax hbx hx
  rw [hax]
  by_cases h : (∑ i, a (x i)) ≤ W
  · exact ite_eq_left h
  · have h₀ : ¬ (∑ i, b (x i)) ≤ W :=
      fun hbW => h ((Finset.sum_le_sum fun i _ => hx i).trans hbW)
    rw [hv, ite_eq_right (show (∑ i, b (x i)) ∉ Iic W from h₀)] at hbx
    rw [ite_eq_right (show (∑ i, a (x i)) ∉ Iic W from h), hbx]

end Hilbert

def expShell (f : A → ℂ) (n : ℕ) (x : Shell A n) : ℂ :=
  (∏ i, f (x i)) / (Real.sqrt n.factorial : ℂ)

private theorem expShell_memLp {f : A → ℂ} (hf : MemLp f 2 μ) (n : ℕ) :
    MemLp (expShell f n) 2 (shellMeasure μ n) := by
  have hm : AEStronglyMeasurable (fun x : Shell A n => ∏ i, f (x i)) (shellMeasure μ n) :=
    Finset.aestronglyMeasurable_fun_prod _ fun i _ =>
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i)
  have hprod : MemLp (fun x : Shell A n => ∏ i, f (x i)) 2 (shellMeasure μ n) := by
    rw [memLp_two_iff_integrable_sq_norm hm]
    simp only [norm_prod, ← Finset.prod_pow]
    exact Integrable.fintype_prod (μ := fun _ : Fin n => μ)
      (f := fun _ x => ‖f x‖ ^ 2) fun _ => hf.integrable_norm_pow (by decide : 2 ≠ 0)
  exact hprod.mul_const _

omit [MeasurableSpace A] in
theorem expShell_perm (f : A → ℂ) (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : Shell A n) :
    expShell f n (x ∘ σ) = expShell f n x :=
  congrArg (· / (Real.sqrt n.factorial : ℂ)) (Equiv.prod_comp σ fun i => f (x i))

private def expPart {f : A → ℂ} (hf : MemLp f 2 μ) (n : ℕ) : symmetric μ n :=
  ⟨(expShell_memLp μ hf n).toLp _, (symmetric_mem μ _).mpr fun σ => by
    filter_upwards [(expShell_memLp μ hf n).coeFn_toLp,
      (permPreserving μ σ).quasiMeasurePreserving.ae (expShell_memLp μ hf n).coeFn_toLp]
      with x hx hσ
    exact hσ.trans ((expShell_perm f n σ x).trans hx.symm)⟩

private theorem expPart_rep {f : A → ℂ} (hf : MemLp f 2 μ) (n : ℕ) :
    (expPart μ hf n : ShellL2 μ n) =ᵐ[shellMeasure μ n] expShell f n :=
  (expShell_memLp μ hf n).coeFn_toLp

private theorem expPart_inner {f g : A → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (n : ℕ) :
    ⟪expPart μ hf n, expPart μ hg n⟫_ℂ = (∫ a, conj (f a) * g a ∂μ) ^ n / n.factorial := by
  change ⟪(expPart μ hf n : ShellL2 μ n), (expPart μ hg n : ShellL2 μ n)⟫_ℂ = _
  have hprod : (∫ a, conj (f a) * g a ∂μ) ^ n =
      ∫ x : Shell A n, ∏ i, conj (f (x i)) * g (x i) ∂shellMeasure μ n := by
    simpa only [Fintype.card_fin] using
      (integral_fintype_prod_eq_pow (ι := Fin n) (fun a => conj (f a) * g a) (μ := μ)).symm
  rw [L2.inner_def, hprod, div_eq_mul_inv, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [expPart_rep μ hf n, expPart_rep μ hg n] with x hfx hgx
  rw [RCLike.inner_apply', hfx, hgx]
  have hSquare : (Real.sqrt n.factorial : ℂ) * (Real.sqrt n.factorial : ℂ) = n.factorial := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
  simp only [expShell, div_eq_mul_inv, map_mul, map_inv₀, Complex.conj_ofReal, map_prod,
    Finset.prod_mul_distrib, ← hSquare]
  ring

private theorem expPart_hasSum {f g : A → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    HasSum (fun n => ⟪expPart μ hf n, expPart μ hg n⟫_ℂ)
      (Complex.exp (∫ a, conj (f a) * g a ∂μ)) := by
  simp_rw [expPart_inner, Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp _

/-- The usual factorial normalization in every symmetric occupation. -/
def coherent {f : A → ℂ} (hf : MemLp f 2 μ) : Space μ :=
  ⟨expPart μ hf, (memℓp_gen_iff (p := 2) (by simp)).mpr (by
    convert (Complex.hasSum_re (expPart_hasSum μ hf hf)).summable using 1
    funext n
    rw [ENNReal.toReal_ofNat, Real.rpow_two]
    exact norm_sq_eq_re_inner (𝕜 := ℂ) _)⟩

theorem coherent_inner {f g : A → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪coherent μ hf, coherent μ hg⟫_ℂ = Complex.exp (∫ a, conj (f a) * g a ∂μ) :=
  (lp.hasSum_inner (coherent μ hf) (coherent μ hg)).unique (expPart_hasSum μ hf hg)

def phase (b : A → ℝ) (t : ℝ) (f : A → ℂ) (x : A) := wave t (b x) * f x

omit [SigmaFinite μ] in
theorem phase_valid {b : A → ℝ} (hb : Measurable b) (t : ℝ) {f : A → ℂ}
    (hf : MemLp f 2 μ) : MemLp (phase b t f) 2 μ := by
  have hm := (waveBB t).1.comp hb
  exact hf.mono (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => by rw [phase, norm_mul, waveNorm, one_mul])

theorem coherent_rep [MeasurableSpace.CountablyGenerated A] {f : A → ℂ}
    (hf : MemLp f 2 μ) (n : ℕ) :
    coordinates μ n (coherent μ hf) =ᵐ[shellMeasure μ n] expShell f n :=
  expPart_rep μ hf n

theorem coherent_phase [MeasurableSpace.CountablyGenerated A] {b : A → ℝ}
    (hb : Measurable b) (t : ℝ) {f : A → ℂ} (hf : MemLp f 2 μ) :
    (spectrum μ hb).bounded (wave t) (coherent μ hf) = coherent μ (phase_valid μ hb t hf) := by
  apply ext μ
  intro n
  filter_upwards [spectrum_phase μ hb t (coherent μ hf) n, coherent_rep μ hf n,
    coherent_rep μ (phase_valid μ hb t hf) n] with x hphase hf' hphase'
  rw [hphase, hf', hphase']
  have h : wave t (∑ i, b (x i)) = ∏ i, wave t (b (x i)) := by
    simp only [wave, ← Complex.exp_sum, Finset.mul_sum, Complex.ofReal_sum]
  simp only [expShell, phase, h, Finset.prod_mul_distrib, mul_div_assoc]

end QG.Scalar.Laboratory.TaggedFock
