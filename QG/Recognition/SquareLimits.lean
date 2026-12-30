import QG.Recognition.Borel

/-! Dominated convergence in the cyclic space and the reverse domain test by Fatou. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {X β : Type} [MeasurableSpace X] {μ : Measure X} {l : Filter β}
    [l.IsCountablyGenerated] {u : β → X → ℂ} {f : X → ℂ}

theorem sqDominated (hu : ∀ i, MemLp (u i) 2 μ) (hf : MemLp f 2 μ)
    {b : X → ℝ} (hb : Integrable b μ)
    (hd : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖u i x - f x‖ ^ 2 ≤ b x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun i => u i x) l (𝓝 (f x))) :
    Tendsto (fun i => sqRep μ (u i)) l (𝓝 (sqRep μ f)) := by
  have he : Tendsto (fun i => ∫ x, ‖u i x - f x‖ ^ 2 ∂μ) l (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence b _ _ hb
    · filter_upwards [hl] with x hx
      simpa using ((hx.sub_const (f x)).norm.pow 2)
    · exact Eventually.of_forall fun i => (sqInt ((hu i).sub hf)).aestronglyMeasurable
    · filter_upwards [hd] with i hi
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))] using hi
  rw [tendsto_iff_dist_tendsto_zero]
  have ee (i : β) : dist (sqRep μ (u i)) (sqRep μ f) =
      Real.sqrt (∫ x, ‖u i x - f x‖ ^ 2 ∂μ) := by
    rw [dist_eq_norm, ← sqSub (hu i) hf, ← Real.sqrt_sq (norm_nonneg _), sqNorm ((hu i).sub hf)]
    rfl
  simpa only [ee, integral_zero, Real.sqrt_zero] using he.sqrt

theorem sqFatou [l.NeBot] (hu : ∀ i, MemLp (u i) 2 μ) (hf : Measurable f)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun i => u i x) l (𝓝 (f x))) {C : ℝ}
    (hb : ∃ᶠ i in l, ‖sqRep μ (u i)‖ ^ 2 ≤ C) : MemLp f 2 μ := by
  let G := fun i x => ENNReal.ofReal (‖u i x‖ ^ 2)
  have hi (i : β) : (∫⁻ x, G i x ∂μ) = ENNReal.ofReal (‖sqRep μ (u i)‖ ^ 2) := by
    rw [sqNorm (hu i), ofReal_integral_eq_lintegral_ofReal (sqInt (hu i))
      (ae_of_all _ fun _ => sq_nonneg _)]
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  refine ⟨(hf.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
  calc
    _ = ∫⁻ x, liminf (fun i => G i x) l ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hl] with x hx
      exact (ENNReal.tendsto_ofReal (hx.norm.pow 2)).liminf_eq.symm
    _ ≤ liminf (fun i => ∫⁻ x, G i x ∂μ) l :=
      lintegral_liminf_le' (fun i => (sqInt (hu i)).aemeasurable.ennreal_ofReal)
    _ ≤ ENNReal.ofReal C := by
      refine liminf_le_of_le (h := ?_)
      intro b h
      obtain ⟨i, h1, h2⟩ := (hb.and_eventually h).exists
      rw [hi] at h2
      exact h2.trans (ENNReal.ofReal_le_ofReal h1)
    _ < ⊤ := ENNReal.ofReal_lt_top

omit [l.IsCountablyGenerated] in
theorem sqTendstoOfEq {u : β → X → ℂ} (hu : ∀ᵐ x ∂μ, ∀ᶠ i in l, f x = u i x) :
    ∀ᵐ x ∂μ, Tendsto (fun i => u i x) l (𝓝 (f x)) := by
  filter_upwards [hu] with x hx using tendsto_const_nhds.congr' hx

def band (f : X → ℂ) (n : ℕ) : Set X := {x | ‖f x‖ ≤ n}

theorem bandMeas (hf : Measurable f) (n : ℕ) : MeasurableSet (band f n) :=
  measurableSet_le hf.norm measurable_const

omit [MeasurableSpace X] in
theorem bandMem (f : X → ℂ) (x : X) : ∀ᶠ n in atTop, x ∈ band f n := by
  obtain ⟨n, hn⟩ := exists_nat_ge ‖f x‖
  exact (eventually_ge_atTop n).mono fun _ h => hn.trans (Nat.cast_le.mpr h)

def cut (f : X → ℂ) (n : ℕ) := (band f n).indicator f

theorem cutBB (hf : Measurable f) (n : ℕ) : IsBoundedBorel (cut f n) := by
  refine ⟨hf.indicator (bandMeas hf n), n, fun x => ?_⟩
  by_cases h : x ∈ band f n
  · rwa [cut, Set.indicator_of_mem h]
  simp [cut, h]

theorem sqCut {g : X → ℂ} (hf : Measurable f) (hg : MemLp g 2 μ) :
    Tendsto (fun n => sqRep μ ((band f n).indicator g)) atTop (𝓝 (sqRep μ g)) := by
  apply sqDominated (fun n => hg.indicator (bandMeas hf n).nullMeasurableSet) hg (sqInt hg)
  · refine Eventually.of_forall fun n => ae_of_all _ fun x => ?_
    by_cases h : x ∈ band f n <;> simp [h]
  · exact sqTendstoOfEq (ae_of_all _ fun x => (bandMem f x).mono fun _ h =>
      (Set.indicator_of_mem h g).symm)

end QG.Recognition
