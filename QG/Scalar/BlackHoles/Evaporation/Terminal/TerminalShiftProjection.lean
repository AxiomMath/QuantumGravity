import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRealFrame
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-! Volume V, `sp:V:det`. Shift projections and their finite-rank difference. -/

noncomputable section

open Filter InnerProductSpace
open scoped BigOperators Classical InnerProductSpace
open QG.Boson QG.ScalarModel

namespace QG.Scalar.Evaporation.TerminalShiftProjection

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

abbrev Coefficients (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

private def unit (i : ι) : Coefficients ι := EuclideanSpace.single i 1

private theorem unit_norm (i : ι) : ‖unit i‖ = 1 := by
  simp [unit]

/-- Synthesis from the columns of the finite shift list. -/
def synthesis (f : ι → E) : Coefficients ι →L[ℝ] E :=
  ∑ i, rankOne ℝ (f i) (unit i)

theorem synthesis_apply (f : ι → E) (a : Coefficients ι) :
    synthesis f a = ∑ i, (WithLp.ofLp a i) • f i := by
  simp [synthesis, unit, EuclideanSpace.inner_single_left]

theorem synthesis_unit (f : ι → E) (i : ι) : synthesis f (unit i) = f i := by
  rw [synthesis_apply, Finset.sum_eq_single i]
  · simp [unit]
  · intro j _ h
    simp [unit, h]
  · simp

theorem synthesis_sub (f g : ι → E) :
    synthesis (fun i => f i - g i) = synthesis f - synthesis g := by
  ext a
  simp [synthesis_apply, smul_sub, Finset.sum_sub_distrib]

/-- Euclidean norm of the list of row norms. -/
def rowNorm (f : ι → E) : ℝ := Real.sqrt (∑ i, ‖f i‖ ^ 2)

theorem synthesis_norm_le (f : ι → E) : ‖synthesis f‖ ≤ rowNorm f := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro a
  rw [synthesis_apply]
  calc
    _ ≤ ∑ i, |WithLp.ofLp a i| * ‖f i‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_sum_le Finset.univ
        (fun i => (WithLp.ofLp a i) • f i)
    _ ≤ _ := by
      change _ ≤ Real.sqrt (∑ i, ‖f i‖ ^ 2) * ‖a‖
      rw [mul_comm, ← Real.sqrt_sq (norm_nonneg a), EuclideanSpace.real_norm_sq_eq]
      simpa only [sq_abs] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |WithLp.ofLp a i|) (fun i => ‖f i‖)

theorem synthesis_norm_le_sum (f : ι → E) : ‖synthesis f‖ ≤ ∑ i, ‖f i‖ := by
  unfold synthesis
  simpa only [norm_rankOne, unit_norm, mul_one] using
    norm_sum_le Finset.univ (fun i => rankOne ℝ (f i) (unit i))

/-- The actual one-body span of the shifts. -/
def shiftSpan (f : ι → E) : Submodule ℝ E := (synthesis f).toLinearMap.range

instance shiftSpan_finiteDimensional (f : ι → E) : FiniteDimensional ℝ (shiftSpan f) := by
  unfold shiftSpan
  infer_instance

theorem shiftSpan_eq_span (f : ι → E) : shiftSpan f = Submodule.span ℝ (Set.range f) := by
  apply le_antisymm
  · rintro x ⟨a, rfl⟩
    change synthesis f a ∈ _
    rw [synthesis_apply]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨unit i, synthesis_unit f i⟩

/-- Orthogonal projection onto the span of a finite shift list. -/
def projection (f : ι → E) : E →L[ℝ] E := (shiftSpan f).starProjection

private def complementProjection (f : ι → E) : E →L[ℝ] E :=
  (shiftSpan f)ᗮ.starProjection

theorem projection_norm_le (f : ι → E) : ‖projection f‖ ≤ 1 :=
  Submodule.starProjection_norm_le _

private theorem complement_norm_le (f : ι → E) : ‖complementProjection f‖ ≤ 1 :=
  Submodule.starProjection_norm_le _

private theorem complement_eq (f : ι → E) :
    complementProjection f = ContinuousLinearMap.id ℝ E - projection f :=
  Submodule.starProjection_orthogonal _

private theorem complement_kills_synthesis (f : ι → E) :
    complementProjection f ∘L synthesis f = 0 := by
  ext a
  have hm : synthesis f a ∈ shiftSpan f := ⟨a, rfl⟩
  simp [complement_eq, projection, Submodule.starProjection_eq_self_iff.mpr hm]

variable [CompleteSpace E]

/-- The real Gram is the synthesis map followed by its adjoint. -/
def gramOperator (f : ι → E) : Coefficients ι →L[ℝ] Coefficients ι :=
  (synthesis f).adjoint ∘L synthesis f

theorem gramOperator_white (f : ι → Amp) :
    gramOperator (fun i : ι × Bool => TerminalRealFrame.whiteRow (f i.1) i.2) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (TerminalRealFrame.gram f) := by
  let r (i : ι × Bool) := TerminalRealFrame.whiteRow (f i.1) i.2
  change gramOperator r = _
  apply DFunLike.ext
  intro a
  apply WithLp.ofLp_injective
  funext i
  change (WithLp.ofLp ((synthesis r).adjoint (synthesis r a))) i =
    (WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℝ) (TerminalRealFrame.gram f) a)) i
  have h : ⟪unit i, (synthesis r).adjoint (synthesis r a)⟫_ℝ =
      (WithLp.ofLp ((synthesis r).adjoint (synthesis r a))) i := by
    simp [unit, EuclideanSpace.inner_single_left]
  rw [← h, ContinuousLinearMap.adjoint_inner_right, synthesis_unit, synthesis_apply]
  simp only [inner_sum, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    TerminalRealFrame.gram]
  apply Finset.sum_congr rfl
  intro j _
  exact (real_inner_smul_right _ _ _).trans (mul_comm _ _)

/-- The square of the synthesis lower bound controls the inverse Gram. -/
theorem exists_gram_inverse (f : ι → E) {c : ℝ} (hc : 0 < c)
    (hLower : ∀ a : Coefficients ι, c * ‖a‖ ≤ ‖synthesis f a‖) :
    ∃ B : Coefficients ι →L[ℝ] Coefficients ι, ‖B‖ ≤ (c ^ 2)⁻¹ ∧
      gramOperator f ∘L B = ContinuousLinearMap.id ℝ _ ∧
      B ∘L gramOperator f = ContinuousLinearMap.id ℝ _ := by
  let G := gramOperator f
  have hBound (a : Coefficients ι) : ‖a‖ ≤ (c ^ 2)⁻¹ * ‖G a‖ := by
    by_cases ha : a = 0
    · simp [ha]
    have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hPos : 0 < c ^ 2 := by positivity
    have hsq := pow_le_pow_left₀ (show 0 ≤ c * ‖a‖ by positivity) (hLower a) 2
    have hInner : ‖synthesis f a‖ ^ 2 = ⟪a, G a⟫_ℝ := by
      change ‖synthesis f a‖ ^ 2 = ⟪a, (synthesis f).adjoint (synthesis f a)⟫_ℝ
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    have hEstimate := (hsq.trans_eq hInner).trans (real_inner_le_norm a (G a))
    have hStep : c ^ 2 * ‖a‖ ≤ ‖G a‖ := by
      apply le_of_mul_le_mul_left _ hna
      rw [mul_pow] at hEstimate
      nlinarith only [hEstimate]
    exact (le_inv_mul_iff₀ hPos).mpr hStep
  have hinj : Function.Injective G := by
    apply G.toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro a ha
    change G a = 0 at ha
    have h := hBound a
    rw [ha, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  have hsurj := (LinearMap.injective_iff_surjective (f := G.toLinearMap)).mp hinj
  let e := LinearEquiv.ofBijective G.toLinearMap ⟨hinj, hsurj⟩
  have hInv (a : Coefficients ι) : ‖e.symm a‖ ≤ (c ^ 2)⁻¹ * ‖a‖ := by
    have h : G (e.symm a) = a := e.apply_symm_apply a
    simpa only [h] using hBound (e.symm a)
  let B := e.symm.toLinearMap.mkContinuous (c ^ 2)⁻¹ hInv
  refine ⟨B, LinearMap.mkContinuous_norm_le _ (by positivity) _, ?_, ?_⟩
  · exact DFunLike.ext _ _ e.apply_symm_apply
  · exact DFunLike.ext _ _ e.symm_apply_apply

/-- The inverse Gram formula gives the actual orthogonal projection. -/
theorem projection_from_inverse (f : ι → E) (B : Coefficients ι →L[ℝ] Coefficients ι)
    (hB : gramOperator f ∘L B = ContinuousLinearMap.id ℝ _) :
    projection f = synthesis f ∘L (B ∘L (synthesis f).adjoint) := by
  ext x
  let a := B ((synthesis f).adjoint x)
  change (shiftSpan f).starProjection x = synthesis f a
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := shiftSpan f) (show synthesis f a ∈ shiftSpan f from ⟨a, rfl⟩)
  rintro _ ⟨b, rfl⟩
  change ⟪x - synthesis f a, synthesis f b⟫_ℝ = 0
  rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right,
    (synthesis f).adjoint.map_sub]
  have h : (synthesis f).adjoint (synthesis f a) = (synthesis f).adjoint x :=
    DFunLike.congr_fun hB ((synthesis f).adjoint x)
  rw [h, sub_self, inner_zero_right]

private theorem analysis_norm_le (f : ι → E) {c : ℝ} (hc : 0 < c)
    (hLower : ∀ a : Coefficients ι, c * ‖a‖ ≤ ‖synthesis f a‖)
    (B : Coefficients ι →L[ℝ] Coefficients ι)
    (hB : gramOperator f ∘L B = ContinuousLinearMap.id ℝ _) :
    ‖B ∘L (synthesis f).adjoint‖ ≤ c⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply (le_inv_mul_iff₀ hc).mpr
  calc
    _ ≤ ‖synthesis f ((B ∘L (synthesis f).adjoint) x)‖ := hLower _
    _ = ‖projection f x‖ := by rw [projection_from_inverse f B hB]; rfl
    _ ≤ ‖x‖ := Submodule.norm_starProjection_apply_le _ _

section Comparison

variable (f g : ι → E)
variable (B₀ B₁ : Coefficients ι →L[ℝ] Coefficients ι)
variable (hB₀ : gramOperator f ∘L B₀ = ContinuousLinearMap.id ℝ _)
  (hB₁ : gramOperator g ∘L B₁ = ContinuousLinearMap.id ℝ _)

include hB₀ hB₁ in
private theorem difference_factor :
    let D := synthesis g - synthesis f
    let L₀ := B₀ ∘L (synthesis f).adjoint
    let L₁ := B₁ ∘L (synthesis g).adjoint
    projection g - projection f =
      (complementProjection f ∘L D) ∘L L₁ +
        (((complementProjection g ∘L D) ∘L L₀).adjoint) := by
  let L₀ := B₀ ∘L (synthesis f).adjoint
  let L₁ := B₁ ∘L (synthesis g).adjoint
  have h₁ : (complementProjection f ∘L (synthesis g - synthesis f)) ∘L L₁ =
      complementProjection f ∘L projection g := by
    rw [ContinuousLinearMap.comp_sub, complement_kills_synthesis, sub_zero,
      ContinuousLinearMap.comp_assoc, projection_from_inverse g B₁ hB₁]
  have h₀ : (complementProjection g ∘L (synthesis g - synthesis f)) ∘L L₀ =
      -(complementProjection g ∘L projection f) := by
    rw [ContinuousLinearMap.comp_sub, complement_kills_synthesis, zero_sub,
      ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc,
      projection_from_inverse f B₀ hB₀]
  change projection g - projection f = _ ∘L L₁ + (_ ∘L L₀).adjoint
  rw [h₁, h₀]
  have hf : (projection f).adjoint = projection f :=
    (isSelfAdjoint_starProjection (shiftSpan f)).star_eq
  have hg : (complementProjection g).adjoint = complementProjection g :=
    (isSelfAdjoint_starProjection (shiftSpan g)ᗮ).star_eq
  rw [map_neg, ContinuousLinearMap.adjoint_comp, hf, hg, complement_eq, complement_eq]
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id]
  abel

/-- The difference of shift projections costs at most the synthesis error
times the sum of the two inverse lower frame bounds. -/
theorem projection_sub_norm_le {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (h₀ : ∀ a : Coefficients ι, c₀ * ‖a‖ ≤ ‖synthesis f a‖)
    (h₁ : ∀ a : Coefficients ι, c₁ * ‖a‖ ≤ ‖synthesis g a‖) :
    ‖projection g - projection f‖ ≤ (c₀⁻¹ + c₁⁻¹) * ‖synthesis g - synthesis f‖ := by
  obtain ⟨B₀, _, hB₀, _⟩ := exists_gram_inverse f hc₀ h₀
  obtain ⟨B₁, _, hB₁, _⟩ := exists_gram_inverse g hc₁ h₁
  let D := synthesis g - synthesis f
  let L₀ := B₀ ∘L (synthesis f).adjoint
  let L₁ := B₁ ∘L (synthesis g).adjoint
  have hL₀ : ‖L₀‖ ≤ c₀⁻¹ := analysis_norm_le f hc₀ h₀ B₀ hB₀
  have hL₁ : ‖L₁‖ ≤ c₁⁻¹ := analysis_norm_le g hc₁ h₁ B₁ hB₁
  rw [difference_factor f g B₀ B₁ hB₀ hB₁]
  change ‖(complementProjection f ∘L D) ∘L L₁ +
    (((complementProjection g ∘L D) ∘L L₀).adjoint)‖ ≤ _
  have hComp (u : ι → E) (L : E →L[ℝ] Coefficients ι) :
      ‖(complementProjection u ∘L D) ∘L L‖ ≤ ‖D‖ * ‖L‖ := by
    calc
      _ ≤ ‖complementProjection u ∘L D‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖complementProjection u‖ * ‖D‖) * ‖L‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ _ := by
        rw [← one_mul (‖D‖ * ‖L‖), mul_assoc]
        exact mul_le_mul_of_nonneg_right (complement_norm_le u) (by positivity)
  calc
    _ ≤ ‖(complementProjection f ∘L D) ∘L L₁‖ +
        ‖(complementProjection g ∘L D) ∘L L₀‖ := by
      simpa only [LinearIsometryEquiv.norm_map] using norm_add_le
        ((complementProjection f ∘L D) ∘L L₁) (((complementProjection g ∘L D) ∘L L₀).adjoint)
    _ ≤ ‖D‖ * ‖L₁‖ + ‖D‖ * ‖L₀‖ := add_le_add (hComp f L₁) (hComp g L₀)
    _ ≤ ‖D‖ * c₁⁻¹ + ‖D‖ * c₀⁻¹ :=
      add_le_add (mul_le_mul_of_nonneg_left hL₁ (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hL₀ (norm_nonneg _))
    _ = _ := by change _ = (c₀⁻¹ + c₁⁻¹) * ‖D‖; ring

include hB₀ hB₁ in
private theorem difference_finite_expansion :
    let L₀ := B₀ ∘L (synthesis f).adjoint
    let L₁ := B₁ ∘L (synthesis g).adjoint
    projection g - projection f =
      (∑ i, rankOne ℝ (complementProjection f (g i - f i)) (L₁.adjoint (unit i))) +
        ∑ i, rankOne ℝ (L₀.adjoint (unit i)) (complementProjection g (g i - f i)) := by
  let L₀ := B₀ ∘L (synthesis f).adjoint
  let L₁ := B₁ ∘L (synthesis g).adjoint
  have hTerm (P : E →L[ℝ] E) (L : E →L[ℝ] Coefficients ι) :
      (P ∘L (synthesis g - synthesis f)) ∘L L =
        ∑ i, rankOne ℝ (P (g i - f i)) (L.adjoint (unit i)) := by
    apply DFunLike.ext
    intro x
    rw [← synthesis_sub]
    simp only [ContinuousLinearMap.comp_apply, synthesis_apply, map_sum, map_smul,
      FunLike.coe_sum, Finset.sum_apply, rankOne_apply]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [unit, EuclideanSpace.inner_single_left]
  rw [difference_factor f g B₀ B₁ hB₀ hB₁, hTerm, hTerm, map_sum]
  simp only [adjoint_rankOne]

/-- An explicit rank-one expansion with a bound on the sum of the norm
products. This supplies a finite nuclear cost without using an ambient
trace-class norm. -/
theorem projection_sub_nuclear_cost {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (h₀ : ∀ a : Coefficients ι, c₀ * ‖a‖ ≤ ‖synthesis f a‖)
    (h₁ : ∀ a : Coefficients ι, c₁ * ‖a‖ ≤ ‖synthesis g a‖) :
    ∃ u v s t : ι → E,
      projection g - projection f = (∑ i, rankOne ℝ (u i) (v i)) +
        ∑ i, rankOne ℝ (s i) (t i) ∧
      (∑ i, (‖u i‖ * ‖v i‖ + ‖s i‖ * ‖t i‖)) ≤ (c₀⁻¹ + c₁⁻¹) * ∑ i, ‖g i - f i‖ := by
  obtain ⟨B₀, _, hB₀, _⟩ := exists_gram_inverse f hc₀ h₀
  obtain ⟨B₁, _, hB₁, _⟩ := exists_gram_inverse g hc₁ h₁
  let L₀ := B₀ ∘L (synthesis f).adjoint
  let L₁ := B₁ ∘L (synthesis g).adjoint
  refine ⟨fun i => complementProjection f (g i - f i), fun i => L₁.adjoint (unit i),
    fun i => L₀.adjoint (unit i), fun i => complementProjection g (g i - f i),
    difference_finite_expansion f g B₀ B₁ hB₀ hB₁, ?_⟩
  have hL₀ : ‖L₀‖ ≤ c₀⁻¹ := analysis_norm_le f hc₀ h₀ B₀ hB₀
  have hL₁ : ‖L₁‖ ≤ c₁⁻¹ := analysis_norm_le g hc₁ h₁ B₁ hB₁
  have hAdj (L : E →L[ℝ] Coefficients ι) (i : ι) : ‖L.adjoint (unit i)‖ ≤ ‖L‖ := by
    simpa only [unit_norm, LinearIsometryEquiv.norm_map, mul_one] using L.adjoint.le_opNorm (unit i)
  have hComp (u : ι → E) (x : E) : ‖complementProjection u x‖ ≤ ‖x‖ :=
    Submodule.norm_starProjection_apply_le _ _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ‖g i - f i‖ * c₁⁻¹ + c₀⁻¹ * ‖g i - f i‖ :=
      add_le_add
        (mul_le_mul (hComp f _) ((hAdj L₁ i).trans hL₁) (norm_nonneg _) (by positivity))
        (mul_le_mul ((hAdj L₀ i).trans hL₀) (hComp g _) (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- Coefficients of all four projected legs, for use with localization estimates
on the finite row span. The two complementary legs also contain the original row
difference. -/
theorem projection_sub_local_coefficients {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (h₀ : ∀ a : Coefficients ι, c₀ * ‖a‖ ≤ ‖synthesis f a‖)
    (h₁ : ∀ a : Coefficients ι, c₁ * ‖a‖ ≤ ‖synthesis g a‖) :
    let d := fun i => g i - f i
    ∃ a₀ a₁ b₀ b₁ : ι → Coefficients ι,
      projection g - projection f =
        (∑ i, rankOne ℝ (d i - synthesis f (a₀ i)) (synthesis g (b₁ i))) +
          ∑ i, rankOne ℝ (synthesis f (b₀ i)) (d i - synthesis g (a₁ i)) ∧
      ∀ i, (‖a₀ i‖ ≤ c₀⁻¹ * ‖d i‖) ∧ (‖a₁ i‖ ≤ c₁⁻¹ * ‖d i‖) ∧
        (‖b₀ i‖ ≤ (c₀ ^ 2)⁻¹) ∧ (‖b₁ i‖ ≤ (c₁ ^ 2)⁻¹) := by
  obtain ⟨B₀, hNorm₀, hB₀, _⟩ := exists_gram_inverse f hc₀ h₀
  obtain ⟨B₁, hNorm₁, hB₁, _⟩ := exists_gram_inverse g hc₁ h₁
  let d := fun i => g i - f i
  let L₀ := B₀ ∘L (synthesis f).adjoint
  let L₁ := B₁ ∘L (synthesis g).adjoint
  have hL₀ : ‖L₀‖ ≤ c₀⁻¹ := analysis_norm_le f hc₀ h₀ B₀ hB₀
  have hL₁ : ‖L₁‖ ≤ c₁⁻¹ := analysis_norm_le g hc₁ h₁ B₁ hB₁
  refine ⟨fun i => L₀ (d i), fun i => L₁ (d i), fun i => B₀.adjoint (unit i),
    fun i => B₁.adjoint (unit i), ?_, ?_⟩
  · have hComplement (r : ι → E) (B : Coefficients ι →L[ℝ] Coefficients ι)
        (hB : gramOperator r ∘L B = ContinuousLinearMap.id ℝ _) (i : ι) :
        complementProjection r (d i) = d i - synthesis r ((B ∘L (synthesis r).adjoint) (d i)) := by
      rw [complement_eq, sub_apply, ContinuousLinearMap.id_apply,
        projection_from_inverse r B hB]
      rfl
    have hAdjoint (r : ι → E) (B : Coefficients ι →L[ℝ] Coefficients ι) (i : ι) :
        (B ∘L (synthesis r).adjoint).adjoint (unit i) = synthesis r (B.adjoint (unit i)) := by
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
      rfl
    simpa only [d, hComplement f B₀ hB₀, hComplement g B₁ hB₁,
      hAdjoint f B₀, hAdjoint g B₁] using difference_finite_expansion f g B₀ B₁ hB₀ hB₁
  · have hAdjointBound (B : Coefficients ι →L[ℝ] Coefficients ι) (i : ι) :
        ‖B.adjoint (unit i)‖ ≤ ‖B‖ := by
      simpa only [unit_norm, LinearIsometryEquiv.norm_map, mul_one] using
        B.adjoint.le_opNorm (unit i)
    intro i
    exact ⟨(L₀.le_opNorm (d i)).trans
      (mul_le_mul_of_nonneg_right hL₀ (norm_nonneg _)),
      (L₁.le_opNorm (d i)).trans (mul_le_mul_of_nonneg_right hL₁ (norm_nonneg _)),
      (hAdjointBound B₀ i).trans hNorm₀, (hAdjointBound B₁ i).trans hNorm₁⟩

end Comparison

section Weighted

omit [CompleteSpace E] in
theorem synthesis_seminorm_le {S : Submodule ℝ E} (p : Seminorm ℝ S) (f : ι → S)
    (a : Coefficients ι) :
    p (synthesis f a) ≤ Real.sqrt (∑ i, (p (f i)) ^ 2) * ‖a‖ := by
  rw [synthesis_apply]
  calc
    _ ≤ ∑ i, |WithLp.ofLp a i| * p (f i) := by
      simpa only [map_smul_eq_mul, Real.norm_eq_abs] using
        Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) Finset.univ
          (fun i => (WithLp.ofLp a i) • f i)
    _ ≤ _ := by
      rw [mul_comm, ← Real.sqrt_sq (norm_nonneg a), EuclideanSpace.real_norm_sq_eq]
      simpa only [sq_abs] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun i => |WithLp.ofLp a i|) (fun i => p (f i))

/-- A seminorm supplied on a real subspace containing both lists controls
the four legs of the ambient projection difference using only row values. -/
theorem projection_sub_weighted_legs {S : Submodule ℝ E} (p : Seminorm ℝ S)
    (f g : ι → S) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (h₀ : ∀ a : Coefficients ι, c₀ * ‖a‖ ≤ ‖synthesis f a‖)
    (h₁ : ∀ a : Coefficients ι, c₁ * ‖a‖ ≤ ‖synthesis g a‖) :
    let W₀ := Real.sqrt (∑ i, (p (f i)) ^ 2)
    let W₁ := Real.sqrt (∑ i, (p (g i)) ^ 2)
    ∃ u v s t : ι → S,
      projection (fun i => (g i : E)) - projection (fun i => (f i : E)) =
        (∑ i, rankOne ℝ (u i : E) (v i : E)) + ∑ i, rankOne ℝ (s i : E) (t i : E) ∧
      ∀ i, (p (u i) ≤ p (g i - f i) + W₀ * (c₀⁻¹ * ‖g i - f i‖)) ∧
        (p (v i) ≤ W₁ * (c₁ ^ 2)⁻¹) ∧
        (p (s i) ≤ W₀ * (c₀ ^ 2)⁻¹) ∧
        (p (t i) ≤ p (g i - f i) + W₁ * (c₁⁻¹ * ‖g i - f i‖)) := by
  have hCoe (r : ι → S) (a : Coefficients ι) :
      (synthesis r a : E) = synthesis (fun i => (r i : E)) a := by
    simp only [synthesis_apply, Submodule.coe_sum, Submodule.coe_smul]
  have hLower (r : ι → S) (c : ℝ)
      (hr : ∀ a : Coefficients ι, c * ‖a‖ ≤ ‖synthesis r a‖) (a : Coefficients ι) :
      c * ‖a‖ ≤ ‖synthesis (fun i => (r i : E)) a‖ := by
    rw [← hCoe]
    exact hr a
  obtain ⟨a₀, a₁, b₀, b₁, hExpand, hCoefficients⟩ :=
    projection_sub_local_coefficients (fun i => (f i : E)) (fun i => (g i : E))
      hc₀ hc₁ (hLower f c₀ h₀) (hLower g c₁ h₁)
  refine ⟨fun i => g i - f i - synthesis f (a₀ i), fun i => synthesis g (b₁ i),
    fun i => synthesis f (b₀ i), fun i => g i - f i - synthesis g (a₁ i), ?_, ?_⟩
  · simpa only [Submodule.coe_sub, hCoe] using hExpand
  · intro i
    obtain ⟨ha₀, ha₁, hb₀, hb₁⟩ := hCoefficients i
    have hWeighted (r : ι → S) (a : Coefficients ι) {b : ℝ} (ha : ‖a‖ ≤ b) :
        p (synthesis r a) ≤ Real.sqrt (∑ j, (p (r j)) ^ 2) * b :=
      (synthesis_seminorm_le p r a).trans
        (mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _))
    exact ⟨(map_sub_le_add p _ _).trans
        (add_le_add (le_refl _) (hWeighted f (a₀ i) ha₀)),
      hWeighted g (b₁ i) hb₁, hWeighted f (b₀ i) hb₀,
      (map_sub_le_add p _ _).trans (add_le_add (le_refl _) (hWeighted g (a₁ i) ha₁))⟩

end Weighted

omit [CompleteSpace E] in
private theorem corrected_synthesis_lower (f g : ι → E) {c ε : ℝ}
    (hLower : ∀ a : Coefficients ι, c * ‖a‖ ≤ ‖synthesis f a‖)
    (hClose : ‖synthesis g - synthesis f‖ ≤ ε) (a : Coefficients ι) :
    (c - ε) * ‖a‖ ≤ ‖synthesis g a‖ := by
  have hError : ‖synthesis f a - synthesis g a‖ ≤ ε * ‖a‖ := by
    rw [norm_sub_rev]
    exact ((synthesis g - synthesis f).le_opNorm a).trans
      (mul_le_mul_of_nonneg_right hClose (norm_nonneg _))
  have hTri : ‖synthesis f a‖ ≤ ‖synthesis f a - synthesis g a‖ + ‖synthesis g a‖ := by
    simpa only [sub_add_cancel] using norm_add_le (synthesis f a - synthesis g a) (synthesis g a)
  linarith only [hLower a, hError, hTri, sub_mul c ε ‖a‖]

/-- A bound on the operator norm together with a bound on the sum of the norm
products of an explicit finite rank-one expansion. -/
def ProjectionDifferenceBound (f g : ι → E) (operatorBound nuclearBound : ℝ) : Prop :=
  ‖projection g - projection f‖ ≤ operatorBound ∧
    ∃ u v s t : ι → E,
      projection g - projection f = (∑ i, rankOne ℝ (u i) (v i)) +
        ∑ i, rankOne ℝ (s i) (t i) ∧
      (∑ i, (‖u i‖ * ‖v i‖ + ‖s i‖ * ‖t i‖)) ≤ nuclearBound

private theorem comparison_at_quarter (f g : ι → E)
    (hOriginal : ∀ a : Coefficients ι, (1 / 2 : ℝ) * ‖a‖ ≤ ‖synthesis f a‖)
    (hClose : ‖synthesis g - synthesis f‖ ≤ 1 / 4) :
    ProjectionDifferenceBound f g (6 * ‖synthesis g - synthesis f‖)
      (6 * ∑ i, ‖g i - f i‖) := by
  have hCorrected (a : Coefficients ι) :
      (1 / 4 : ℝ) * ‖a‖ ≤ ‖synthesis g a‖ := by
    convert corrected_synthesis_lower f g hOriginal hClose a using 1
    norm_num
  have hConstant : (1 / 2 : ℝ)⁻¹ + (1 / 4 : ℝ)⁻¹ = 6 := by norm_num
  have hOp := projection_sub_norm_le f g (by norm_num) (by norm_num)
    hOriginal hCorrected
  have hNuclear := projection_sub_nuclear_cost f g (by norm_num) (by norm_num)
    hOriginal hCorrected
  rw [hConstant] at hOp hNuclear
  exact ⟨hOp, hNuclear⟩

open private rapid_of_abs_le rapid_mul_polynomial rapid_eventually_small from
  QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRealFrame

section Scale

variable {n : ℝ → ℕ} (f g : (R : ℝ) → Fin (n R) × Bool → E)

/-- The bound common to the operator difference and its finite rank-one sum. -/
def projectionBudget (R : ℝ) : ℝ := 6 * ∑ i, ‖g R i - f R i‖

/-- A polynomial number of uniformly rapid real-row corrections gives one rapid
bound for the operator norm and the finite nuclear cost at all large scales. -/
theorem projection_rapid_of_row_error {A q : ℝ} (hA : 0 < A) (hq : 0 ≤ q)
    (hCount : ∀ᶠ R : ℝ in atTop, (n R : ℝ) ≤ A * R ^ q)
    (hLower : ∀ᶠ R : ℝ in atTop, ∀ a : Coefficients (Fin (n R) × Bool),
      (1 / 2 : ℝ) * ‖a‖ ≤ ‖synthesis (f R) a‖)
    {ε : ℝ → ℝ} (hε : rapid atTop id ε)
    (hRows : ∀ᶠ R : ℝ in atTop, ∀ i, ‖g R i - f R i‖ ≤ ε R) :
    rapid atTop id (projectionBudget f g) ∧
      ∀ᶠ R : ℝ in atTop,
        ProjectionDifferenceBound (f R) (g R) (projectionBudget f g R)
          (projectionBudget f g R) := by
  let N (R : ℝ) : ℝ := 6 * Fintype.card (Fin (n R) × Bool)
  have hN : ∀ᶠ R : ℝ in atTop, |N R| ≤ (12 * A) * R ^ q := by
    have hSize := TerminalRealFrame.polynomial_list_sizes (n := n) hCount
    filter_upwards [hSize] with R hR
    rw [abs_of_nonneg (show 0 ≤ N R by dsimp [N]; positivity)]
    calc
      N R ≤ 6 * (2 * A * R ^ q) := mul_le_mul_of_nonneg_left hR.1 (by norm_num)
      _ = _ := by ring
  have hNonneg (R : ℝ) : 0 ≤ projectionBudget f g R := by
    unfold projectionBudget
    positivity
  have hRapid : rapid atTop id (projectionBudget f g) := by
    apply rapid_of_abs_le (rapid_mul_polynomial (mul_pos (by norm_num) hA) hq hN hε)
    filter_upwards [hRows] with R hR
    rw [abs_of_nonneg (hNonneg R), abs_mul,
      abs_of_nonneg (show 0 ≤ N R by dsimp [N]; positivity)]
    unfold projectionBudget
    dsimp only [N]
    calc
      _ ≤ 6 * ∑ _i : Fin (n R) × Bool, |ε R| :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => (hR i).trans (le_abs_self _)) (by norm_num)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  refine ⟨hRapid, ?_⟩
  filter_upwards [hLower, rapid_eventually_small hRapid (show (0 : ℝ) < 3 / 2 by norm_num)]
    with R hL hSmall
  have hSynthesis : ‖synthesis (g R) - synthesis (f R)‖ ≤
      ∑ i, ‖g R i - f R i‖ := by
    rw [← synthesis_sub]
    exact synthesis_norm_le_sum _
  rw [abs_of_nonneg (hNonneg R), projectionBudget] at hSmall
  obtain ⟨hOp, hNuclear⟩ := comparison_at_quarter (f R) (g R) hL
    (hSynthesis.trans (by linarith only [hSmall]))
  exact ⟨hOp.trans (mul_le_mul_of_nonneg_left hSynthesis (by norm_num)), hNuclear⟩

end Scale

section WhiteFrame

/-- The uncut white list, indexed independently in its real and imaginary rows. -/
abbrev whiteRows (f : ι → Amp) (i : ι × Bool) : realFrameSpace :=
  TerminalRealFrame.whiteRow (f i.1) i.2

theorem white_synthesis_lower (f : ι → Amp)
    (hGram : ∀ a : ι × Bool → ℝ,
      (1 / 4) * ∑ i, a i ^ 2 ≤
        ∑ i, ∑ j, a i * (TerminalRealFrame.gram f i j * a j))
    (a : Coefficients (ι × Bool)) :
    (1 / 2 : ℝ) * ‖a‖ ≤ ‖synthesis (whiteRows f) a‖ := by
  have h := hGram (WithLp.ofLp a)
  rw [← TerminalRealFrame.white_synthesis_norm_sq f, ← EuclideanSpace.real_norm_sq_eq] at h
  have hSquared : (1 / 4 : ℝ) * ‖a‖ ^ 2 ≤ ‖synthesis (whiteRows f) a‖ ^ 2 := by
    rw [synthesis_apply (whiteRows f) a]
    exact h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith only [hSquared]

/-- The white Gram lower bound controls the operator and finite nuclear costs
of replacing the uncut projection by the corrected projection. -/
theorem white_projection_comparison (f : ι → Amp) (g : ι × Bool → realFrameSpace)
    (hGram : ∀ a : ι × Bool → ℝ,
      (1 / 4) * ∑ i, a i ^ 2 ≤
        ∑ i, ∑ j, a i * (TerminalRealFrame.gram f i j * a j))
    (hClose : (synthesis g - synthesis (whiteRows f)).opNorm ≤ 1 / 4) :
    ProjectionDifferenceBound (whiteRows f) g
      (6 * (synthesis g - synthesis (whiteRows f)).opNorm)
      (6 * ∑ i, ‖g i - whiteRows f i‖) :=
  comparison_at_quarter (whiteRows f) g (white_synthesis_lower f hGram) hClose

/-- Polynomially many white rows with a uniform rapid correction admit the
same rapid budget for the operator difference and the finite nuclear cost. -/
theorem white_projection_rapid {n : ℝ → ℕ}
    (f : (R : ℝ) → Fin (n R) → Amp) (g : (R : ℝ) → Fin (n R) × Bool → realFrameSpace)
    {A q : ℝ} (hA : 0 < A) (hq : 0 ≤ q)
    (hCount : ∀ᶠ R : ℝ in atTop, (n R : ℝ) ≤ A * R ^ q)
    (hGram : ∀ᶠ R : ℝ in atTop, ∀ a : Fin (n R) × Bool → ℝ,
      (1 / 4) * ∑ i, a i ^ 2 ≤
        ∑ i, ∑ j, a i * (TerminalRealFrame.gram (f R) i j * a j))
    {ε : ℝ → ℝ} (hε : rapid atTop id ε)
    (hRows : ∀ᶠ R : ℝ in atTop, ∀ i, ‖g R i - whiteRows (f R) i‖ ≤ ε R) :
    rapid atTop id (projectionBudget (fun R => whiteRows (f R)) g) ∧
      ∀ᶠ R : ℝ in atTop,
        ProjectionDifferenceBound (whiteRows (f R)) (g R)
          (projectionBudget (fun R => whiteRows (f R)) g R)
          (projectionBudget (fun R => whiteRows (f R)) g R) :=
  projection_rapid_of_row_error (fun R => whiteRows (f R)) g hA hq hCount
    (hGram.mono fun R hG => white_synthesis_lower (f R) hG) hε hRows

end WhiteFrame

end QG.Scalar.Evaporation.TerminalShiftProjection
