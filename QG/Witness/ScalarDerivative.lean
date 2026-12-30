import QG.Witness.Sections

/-! Scalar Radon–Nikodym and integration under a uniform bound for the
matrix entries of a normal output record. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexOrder
namespace QG.Witness

variable {X ι : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def SigmaAdditive (L : Set X → ℂ) : Prop :=
  ∀ D : ℕ → Set X, (∀ i, MeasurableSet (D i)) → Pairwise (fun i j => Disjoint (D i) (D j)) →
    HasSum (fun i => L (D i)) (L (⋃ i, D i))

theorem SigmaAdditive.empty {L : Set X → ℂ} (h : SigmaAdditive L) : L ∅ = 0 :=
  (summable_const_iff _).mp
    (h (fun _ => ∅) (fun _ => .empty) (fun _ _ _ => by simp)).summable

theorem SigmaAdditive.measure {L : Set X → ℂ} (h : SigmaAdditive L) :
    ∃ ν : ComplexMeasure X, ∀ D, MeasurableSet D → ν D = L D := by
  classical
  let ν : ComplexMeasure X := {
    measureOf' D := if MeasurableSet D then L D else 0
    empty' := by simp [h.empty]
    not_measurable' _ hd := ite_eq_right hd
    m_iUnion' := by
      intro D hd hp
      simpa only [ite_eq_left (MeasurableSet.iUnion hd), ite_eq_left (hd _)] using h D hd hp }
  exact ⟨ν, fun _ hd => ite_eq_left hd⟩

theorem scalarDerivative {L : Set X → ℂ} (h : SigmaAdditive L)
    (hn : ∀ D, MeasurableSet D → μ D = 0 → L D = 0) :
    ∃ f : X → ℂ, Measurable f ∧ Integrable f μ ∧
      ∀ D, MeasurableSet D → (∫ x in D, f x ∂μ) = L D := by
  obtain ⟨ν,he⟩ := h.measure
  have hac : ν ≪ᵥ μ.toENNRealVectorMeasure := by
    apply VectorMeasure.AbsolutelyContinuous.mk
    intro D hd hz
    rw [he D hd]
    rw [Measure.toENNRealVectorMeasure_apply_measurable hd] at hz
    exact hn D hd hz
  obtain ⟨hr,hi⟩ := (ComplexMeasure.absolutelyContinuous_ennreal_iff _ _).mp hac
  have hm : Measurable (ν.rnDeriv μ) := by
    convert ((ν.re.measurable_rnDeriv μ).complex_ofReal.add
      ((ν.im.measurable_rnDeriv μ).complex_ofReal.mul_const Complex.I)) using 1
    funext x
    exact (Complex.re_add_im (ν.rnDeriv μ x)).symm
  have hint := ν.integrable_rnDeriv μ
  refine ⟨_,hm,hint,fun D hd => ?_⟩
  rw [← he D hd]
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re, ← integral_re hint.integrableOn]
    exact (withDensityᵥ_apply (ν.re.integrable_rnDeriv μ) hd).symm.trans
      (congrArg (fun ν' : SignedMeasure X => ν' D) (ν.re.withDensityᵥ_rnDeriv_eq μ hr))
  · rw [← RCLike.im_eq_complex_im, ← integral_im hint.integrableOn]
    exact (withDensityᵥ_apply (ν.im.integrable_rnDeriv μ) hd).symm.trans
      (congrArg (fun ν' : SignedMeasure X => ν' D) (ν.im.withDensityᵥ_rnDeriv_eq μ hi))

theorem positiveDerivative {f : X → ℂ} (hf : Integrable f μ)
    (hp : ∀ D, MeasurableSet D → 0 ≤ ∫ x in D, f x ∂μ) :
    ∀ᵐ x ∂μ, 0 ≤ f x := by
  have hr : ∀ᵐ x ∂μ, 0 ≤ (f x).re := by
    refine ae_nonneg_of_forall_setIntegral_nonneg hf.re fun D hd _ => ?_
    simp_rw [← RCLike.re_eq_complex_re]
    rw [integral_re hf.integrableOn]
    exact (Complex.le_def.mp (hp D hd)).1
  have hi : (fun x => (f x).im) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hf.im (integrable_const _) fun D hd _ => ?_
    simp_rw [← RCLike.im_eq_complex_im]
    rw [integral_im hf.integrableOn, integral_zero]
    exact (Complex.le_def.mp (hp D hd)).2.symm
  filter_upwards [hr,hi] with x hx hy
  exact Complex.le_def.mpr ⟨hx,hy.symm⟩

theorem boundedIntegralLimit {F : ι → X → ℂ} {f : X → ℂ}
    {l : Filter ι} [l.IsCountablyGenerated] {c : ℝ}
    (hm : ∀ i, Measurable (F i)) (hb : ∀ i x, ‖F i x‖ ≤ c)
    (hl : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Tendsto (fun i => ∫ x, F i x ∂μ) l (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_filter_of_dominated_convergence (fun _ => c)
    (.of_forall fun i => (hm i).aestronglyMeasurable)
    (.of_forall fun i => ae_of_all _ (hb i)) (integrable_const _) (ae_of_all _ hl)

end QG.Witness
