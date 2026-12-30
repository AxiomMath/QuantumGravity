import QG.Scalar.Scattering.Delay.StarStripKernel

/-! Pasting the disjoint output strips and counting the three overlapping input strips. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace Function
namespace QG.Scalar.Scattering

abbrev StarFibre (μ : Measure ℝ) := Lp ℂ 2 μ

abbrev starStripMeasure (k : ℤ) : Measure ℝ := volume.restrict (starStrip k)

abbrev starStripInputMeasure (k : ℤ) : Measure ℝ := volume.restrict (starStripInput k)

private theorem mem_starStrip_floor (x : ℝ) : x ∈ starStrip ⌊x⌋ :=
  ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

private theorem floor_eq_on_starStrip {k : ℤ} {x : ℝ} (hx : x ∈ starStrip k) :
    ⌊x⌋ = k := Int.floor_eq_on_Ico k x hx

private theorem starStrip_disjoint : Pairwise (Disjoint on starStrip) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hxi hxj
  exact hij ((floor_eq_on_starStrip hxi).symm.trans (floor_eq_on_starStrip hxj))

private theorem starStrip_iUnion : (⋃ k, starStrip k) = univ := by
  apply eq_univ_of_forall
  exact fun x => mem_iUnion.mpr ⟨⌊x⌋, mem_starStrip_floor x⟩

theorem starStrip_subset_input (k : ℤ) : starStrip k ⊆ starStripInput k := by
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem starStripInput_split (k : ℤ) :
    starStripInput k = starStrip (k - 1) ∪ (starStrip k ∪ starStrip (k + 1)) := by
  ext x
  simp only [starStripInput, starStrip, Int.cast_sub, Int.cast_add, Int.cast_one, mem_Ico, mem_union]
  constructor
  · rintro ⟨hl, hr⟩
    by_cases h₀ : x < (k : ℝ)
    · exact Or.inl ⟨hl, by linarith⟩
    · by_cases h₁ : x < (k : ℝ) + 1
      · exact Or.inr (Or.inl ⟨le_of_not_gt h₀, h₁⟩)
      · exact Or.inr (Or.inr ⟨le_of_not_gt h₁, by linarith⟩)
  · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩) <;> exact ⟨by linarith, by linarith⟩

theorem starStrip_lintegral_split (f : ℝ → ℝ≥0∞) :
    (∫⁻ x, f x) = ∑' k : ℤ, ∫⁻ x, f x ∂starStripMeasure k := by
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
  nth_rewrite 1 [← starStrip_iUnion]
  exact lintegral_iUnion (fun _ => measurableSet_Ico) starStrip_disjoint f

theorem starStripInput_overlap (f : ℝ → ℝ≥0∞) :
    (∑' k : ℤ, ∫⁻ x, f x ∂starStripInputMeasure k) = 3 * ∫⁻ x, f x := by
  let F (k : ℤ) := ∫⁻ x, f x ∂starStripMeasure k
  have h (k : ℤ) : (∫⁻ x, f x ∂starStripInputMeasure k) =
      F (k - 1) + (F k + F (k + 1)) := by
    unfold starStripInputMeasure
    rw [starStripInput_split]
    have hm (j : ℤ) : MeasurableSet (starStrip j) := measurableSet_Ico
    rw [lintegral_union ((hm k).union (hm (k + 1)))
      (disjoint_union_right.mpr ⟨starStrip_disjoint (i := k - 1) (j := k) (by omega),
        starStrip_disjoint (i := k - 1) (j := k + 1) (by omega)⟩)]
    rw [lintegral_union (hm (k + 1)) (starStrip_disjoint (i := k) (j := k + 1) (by omega))]
  simp_rw [h]
  rw [ENNReal.tsum_add, ENNReal.tsum_add]
  have hleft : (∑' k : ℤ, F (k - 1)) = ∑' k : ℤ, F k := (Equiv.subRight 1).tsum_eq F
  have hright : (∑' k : ℤ, F (k + 1)) = ∑' k : ℤ, F k := (Equiv.addRight 1).tsum_eq F
  rw [hleft, hright, ← starStrip_lintegral_split]
  rw [show (3 : ℝ≥0∞) = 1 + (1 + 1) by norm_num, add_mul, add_mul, one_mul]

/-- The squared scalar log-mass norm, before imposing finiteness. -/
def starMass (μ : Measure ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ

theorem starMass_eq (μ : Measure ℝ) (f : StarFibre μ) :
    starMass μ f = ENNReal.ofReal (‖f‖ ^ 2) := by
  have hm := Lp.aestronglyMeasurable f
  have hsq := (memLp_two_iff_integrable_sq_norm hm).mp (Lp.memLp f)
  unfold starMass
  rw [← ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun x => sq_nonneg _)]
  congr 1
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    norm_sq_eq_re_inner (𝕜 := ℂ) (f x))

private theorem starMass_congr {μ : Measure ℝ} {f g : ℝ → ℂ} (h : f =ᵐ[μ] g) :
    starMass μ f = starMass μ g :=
  lintegral_congr_ae (h.mono fun _ hx => congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2)) hx)

private theorem starMass_memLp {μ : Measure ℝ} {f : ℝ → ℂ} (hf : AEStronglyMeasurable f μ)
    (hm : starMass μ f ≠ ⊤) : MemLp f 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm hf).mpr
  exact (lintegral_ofReal_ne_top_iff_integrable (hf.norm.pow 2)
    (Eventually.of_forall fun _ => sq_nonneg _)).mp hm

private def starGlue (f : ∀ k, StarFibre (starStripMeasure k)) (x : ℝ) : ℂ :=
  f ⌊x⌋ x

private theorem starGlue_restrict (f : ∀ k, StarFibre (starStripMeasure k)) (k : ℤ) :
    starGlue f =ᵐ[starStripMeasure k] f k :=
  (ae_restrict_mem measurableSet_Ico).mono fun x hx => by
    exact congrArg (fun j : ℤ => f j x) (floor_eq_on_starStrip (k := k) hx)

private theorem starGlue_ae (f : ∀ k, StarFibre (starStripMeasure k)) :
    AEStronglyMeasurable (starGlue f) volume := by
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← starStrip_iUnion,
    aestronglyMeasurable_iUnion_iff]
  intro k
  exact (Lp.aestronglyMeasurable (f k)).congr (starGlue_restrict f k).symm

private theorem starGlue_mass (f : ∀ k, StarFibre (starStripMeasure k)) :
    starMass volume (starGlue f) = ∑' k, starMass (starStripMeasure k) (f k) := by
  unfold starMass
  rw [starStrip_lintegral_split]
  exact tsum_congr fun k => starMass_congr (starGlue_restrict f k)

variable (A : ∀ k : ℤ, StarFibre volume →L[ℂ] StarFibre (starStripMeasure k))
  (C : ℝ) (hC₀ : 0 ≤ C)
  (hC : ∀ k u, starMass (starStripMeasure k) (A k u) ≤
    ENNReal.ofReal (C ^ 2) * starMass (starStripInputMeasure k) u)

include hC in
private theorem starAssemble_mass_le (u : StarFibre volume) :
    starMass volume (starGlue (fun k => A k u)) ≤
      ENNReal.ofReal (C ^ 2) * (3 * ENNReal.ofReal (‖u‖ ^ 2)) := by
  rw [starGlue_mass]
  refine (ENNReal.tsum_le_tsum (fun k => hC k u)).trans_eq ?_
  have ho : (∑' k, starMass (starStripInputMeasure k) u) = 3 * starMass volume u :=
    starStripInput_overlap _
  rw [ENNReal.tsum_mul_left, ho, starMass_eq]

include hC in
private theorem starAssemble_memLp (u : StarFibre volume) :
    MemLp (starGlue (fun k => A k u)) 2 volume := by
  refine starMass_memLp (starGlue_ae _) (ne_of_lt ?_)
  exact (starAssemble_mass_le A C hC u).trans_lt (by finiteness)

private def starAssemble_apply (u : StarFibre volume) : StarFibre volume :=
  (starAssemble_memLp A C hC u).toLp _

private theorem starAssemble_apply_ae (u : StarFibre volume) (k : ℤ) :
    starAssemble_apply A C hC u =ᵐ[starStripMeasure k] A k u :=
  (((starAssemble_memLp A C hC u).coeFn_toLp).filter_mono
    (ae_mono (Measure.restrict_le_self))).trans (starGlue_restrict _ k)

theorem starStrip_ae_forall_iff (p : ℝ → Prop) :
    (∀ᵐ x ∂(volume : Measure ℝ), p x) ↔ ∀ k, ∀ᵐ x ∂starStripMeasure k, p x := by
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← starStrip_iUnion]
  exact ae_restrict_iUnion_iff starStrip p

private theorem starStrip_ae_iff {f g : ℝ → ℂ} :
    f =ᵐ[(volume : Measure ℝ)] g ↔ ∀ k, f =ᵐ[starStripMeasure k] g := by
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← starStrip_iUnion]
  exact ae_eq_restrict_iUnion_iff starStrip f g

private def starAssemble_linear : StarFibre volume →ₗ[ℂ] StarFibre volume where
  toFun := starAssemble_apply A C hC
  map_add' u v := by
    apply Lp.ext
    apply starStrip_ae_iff.mpr
    intro k
    filter_upwards [starAssemble_apply_ae A C hC (u + v) k, starAssemble_apply_ae A C hC u k,
      starAssemble_apply_ae A C hC v k,
      (Lp.coeFn_add (starAssemble_apply A C hC u) (starAssemble_apply A C hC v)).filter_mono
        (ae_mono Measure.restrict_le_self),
      Lp.coeFn_add (A k u) (A k v)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, Pi.add_apply, h₂, h₃, map_add, h₅, Pi.add_apply]
  map_smul' c u := by
    apply Lp.ext
    apply starStrip_ae_iff.mpr
    intro k
    filter_upwards [starAssemble_apply_ae A C hC (c • u) k, starAssemble_apply_ae A C hC u k,
      (Lp.coeFn_smul c (starAssemble_apply A C hC u)).filter_mono (ae_mono Measure.restrict_le_self),
      Lp.coeFn_smul c (A k u)] with x h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply]
    rw [h₁, h₃, Pi.smul_apply, h₂, map_smul, h₄, Pi.smul_apply]

include hC₀ hC in
private theorem starAssemble_linear_bound (u : StarFibre volume) :
    ‖starAssemble_linear A C hC u‖ ≤ (Real.sqrt 3 * C) * ‖u‖ := by
  have h := starAssemble_mass_le A C hC u
  rw [← starMass_congr ((starAssemble_memLp A C hC u).coeFn_toLp), starMass_eq] at h
  change ENNReal.ofReal (‖starAssemble_linear A C hC u‖ ^ 2) ≤ _ at h
  have he : ENNReal.ofReal (C ^ 2) * (3 * ENNReal.ofReal (‖u‖ ^ 2)) =
      ENNReal.ofReal (((Real.sqrt 3 * C) * ‖u‖) ^ 2) := by
    rw [← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  rw [he] at h
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp h

/-- Assemble disjoint output fibres. Each enlarged input strip is counted
three times, producing only the factor `sqrt 3` in the global norm. -/
def starStripAssemble : StarFibre volume →L[ℂ] StarFibre volume :=
  (starAssemble_linear A C hC).mkContinuous (Real.sqrt 3 * C)
    (starAssemble_linear_bound A C hC₀ hC)

theorem starStripAssemble_ae (u : StarFibre volume) (k : ℤ) :
    starStripAssemble A C hC₀ hC u =ᵐ[starStripMeasure k] A k u :=
  starAssemble_apply_ae A C hC u k

theorem starStripAssemble_norm_le : ‖starStripAssemble A C hC₀ hC‖ ≤ Real.sqrt 3 * C :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (starAssemble_linear_bound A C hC₀ hC)


end QG.Scalar.Scattering
