import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralLogitScalar
import QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitIsometry

/-! Completion of the chiral test Gram in the original positive carrier. -/

noncomputable section

open Filter Function MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open scoped ComplexConjugate ContDiff InnerProductSpace

namespace QG.Scalar.Laboratory

open private chiralComplex chiralScalarGram_integrand from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralLogitScalar
open private test_radius frequencyCombination_dense frequency_test_inner
  from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitIsometry
open private areaOrbit_band areaInteriorLogitProfile_domain from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit
open private signedTransform1_product from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopole
open private LineData LineData.mk from QG.Scalar.Measurements.Area.Focusing.FlatConePairing

private theorem logitCompactLine {f : ℝ → ℝ} (hC : HasCompactSupport f) (hS : ContDiff ℝ ∞ f) :
    LineData f := by
  have hd := hS.continuous_deriv (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  refine LineData.mk (hS.of_le (by simp)) (hS.continuous.memLp_of_hasCompactSupport hC)
    (hd.memLp_of_hasCompactSupport hC.deriv) (hd.integrable_of_hasCompactSupport hC.deriv) ?_ ?_
  · obtain ⟨R, hR⟩ := hC.bddAbove
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop R] with p hp
    exact (notMem_support.mp fun hm => hp.not_ge (hR (subset_tsupport f hm))).symm
  · obtain ⟨R, hR⟩ := hC.bddBelow
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot R] with p hp
    exact (notMem_support.mp fun hm => hp.not_ge (hR (subset_tsupport f hm))).symm

private def chiralLogitProfile (I : Band) (f : AreaMonopoleLogitTest) : ℝ → ℝ :=
  areaInteriorLogitProfile I.A I.B f.1

private def chiralLogit (c : Constants) (I : Band) (f : AreaMonopoleLogitTest) : ℝ → ℂ :=
  areaEnclosureChiral (H := chiralComplex) c I.A I.B (fun r => chiralLogitProfile I f r)

private theorem chiralLogit_memLp (c : Constants) (I : Band) (f : AreaMonopoleLogitTest) :
    MemLp (chiralLogit c I f) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  let F := chiralLogitProfile I f
  obtain ⟨_, hR⟩ := test_radius f
  obtain ⟨hK,hI,hS,hF⟩ := areaInteriorLogitProfile_domain (areaOrbit_band I) f.2.2 hR
  have hFc : HasCompactSupport F := hK.of_isClosed_subset isClosed_closure hS
  have hf : support F ⊆ Icc I.A I.B := subset_closure.trans (hS.trans (hI.trans Ioo_subset_Icc_self))
  have hFint : Integrable F := hF.continuous.integrable_of_hasCompactSupport hFc
  have hFcint : Integrable (fun r => (F r : ℂ)) := Complex.ofRealCLM.integrable_comp hFint
  have hFour := (areaEnclosureCompactFourier_differentiable (a := I.A) (b := I.B)
    (q := fun r => (F r : ℂ)) hFcint.integrableOn).continuous.comp Complex.continuous_ofReal
  have hCh : Continuous (chiralLogit c I f) :=
    (show Continuous (fun p : ℝ => Real.sqrt (2*p/c.hbar)) by fun_prop).smul hFour
  apply (memLp_two_iff_integrable_sq_norm hCh.aestronglyMeasurable).mpr
  have hLine : LineData F := logitCompactLine hFc hF
  have hInt := (((signedTransform1_product hLine hLine).integrableOn (s := Ioi (0 : ℝ))).const_mul
    (2 / (c.hbar : ℂ))).re
  refine hInt.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  rw [← chiralScalarGram_integrand c hFint hFint hf hf hp]
  change (conj (chiralLogit c I f p) * chiralLogit c I f p).re = _
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The exact compact chiral logit test as a vector of positive-frequency L². -/
def areaEnclosureChiralLogitTest (c : Constants) (I : Band) (f : AreaMonopoleLogitTest) :
    Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (chiralLogit_memLp c I f).toLp (chiralLogit c I f)

theorem areaEnclosureChiralLogitTest_gram {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    (f g : AreaMonopoleLogitTest) :
    ⟪areaEnclosureChiralLogitTest c I f, areaEnclosureChiralLogitTest c I g⟫_ℂ =
      ⟪areaMonopoleLogitTestFrequency c f, areaMonopoleLogitTestFrequency c g⟫_ℂ := by
  obtain ⟨_, hf⟩ := test_radius f
  obtain ⟨_, hg⟩ := test_radius g
  rw [L2.inner_def, frequency_test_inner]
  have he : (fun p => ⟪areaEnclosureChiralLogitTest c I f p, areaEnclosureChiralLogitTest c I g p⟫_ℂ)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun p => conj (chiralLogit c I f p) * chiralLogit c I g p) := by
    filter_upwards [(chiralLogit_memLp c I f).coeFn_toLp, (chiralLogit_memLp c I g).coeFn_toLp]
      with p hF hG
    change ⟪(chiralLogit_memLp c I f).toLp _ p, (chiralLogit_memLp c I g).toLp _ p⟫_ℂ = _
    rw [hF,hG,RCLike.inner_apply']
  rw [integral_congr_ae he]
  exact areaEnclosureChiralScalar_logitGram B f.2.2 hf g.2.2 hg

private abbrev logitCombination (c : Constants) :=
  Finsupp.linearCombination ℂ (areaMonopoleLogitTestFrequency c)

private abbrev chiralCombination (c : Constants) (I : Band) :=
  Finsupp.linearCombination ℂ (areaEnclosureChiralLogitTest c I)

private theorem chiralCombination_inner {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    (a b : AreaMonopoleLogitTest →₀ ℂ) :
    ⟪chiralCombination c I a, chiralCombination c I b⟫_ℂ =
      ⟪logitCombination c a, logitCombination c b⟫_ℂ := by
  simp_rw [Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
    inner_smul_left, inner_smul_right, areaEnclosureChiralLogitTest_gram B]

/-- Extension of the exact test map out of the completed signed logit space.
Its codomain is the original full positive Lebesgue frequency space. -/
def areaEnclosureChiralLogitIsometry {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I) :
    Lp ℂ 2 (areaMonopoleLogitMeasure c) →ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (chiralCombination c I).extendOfIsometry (frequencyCombination_dense c) (fun a => by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      chiralCombination_inner B a a])

theorem areaEnclosureChiralLogitIsometry_apply_test {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    (f : AreaMonopoleLogitTest) :
    areaEnclosureChiralLogitIsometry B (areaMonopoleLogitTestFrequency c f) =
      areaEnclosureChiralLogitTest c I f := by
  have h := LinearMap.extendOfIsometry_eq (chiralCombination c I)
    (frequencyCombination_dense c) (fun a => by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
        chiralCombination_inner B a a]) (Finsupp.single f 1)
  simpa only [Finsupp.linearCombination_single, one_smul, areaEnclosureChiralLogitIsometry] using h

/-- The range is exactly the closed complex span of the true chiral
tests. This identifies the completed interval test space in its
original positive-frequency ambient space. -/
theorem areaEnclosureChiralLogitIsometry_range {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I) :
    range (areaEnclosureChiralLogitIsometry B) =
      (Submodule.span ℂ (range (areaEnclosureChiralLogitTest c I))).topologicalClosure := by
  let A := areaEnclosureChiralLogitIsometry B
  have hEq : A '' range (logitCombination c) = range (chiralCombination c I) := by
    rw [← range_comp]
    apply congrArg range
    funext z
    exact LinearMap.extendOfIsometry_eq _ _ _ _
  have hComb : range (chiralCombination c I) =
      ↑(Submodule.span ℂ (range (areaEnclosureChiralLogitTest c I))) := by
    ext y
    change y ∈ (chiralCombination c I).range ↔ y ∈ _
    rw [chiralCombination, Finsupp.range_linearCombination]
    rfl
  change range A = closure (↑(Submodule.span ℂ (range (areaEnclosureChiralLogitTest c I))))
  rw [← hComb, ← hEq]
  refine Subset.antisymm ?_ (closure_minimal (image_subset_range _ _) A.isometry.isClosedEmbedding.isClosed_range)
  rw [← image_univ, ← (frequencyCombination_dense c).closure_eq]
  exact image_closure_subset_closure_image A.continuous

end QG.Scalar.Laboratory
