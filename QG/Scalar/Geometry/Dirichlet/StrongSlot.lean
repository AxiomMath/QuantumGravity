import QG.Scalar.Geometry.Dirichlet.DirichletSpace
import QG.Scalar.Geometry.Dirichlet.AuxSobolev
import QG.Geometry.Constraints.Variations
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Derivative representatives of the strong Dirichlet completion. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ENNReal BoundedContinuousFunction Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.Geometry QG.ScalarModel QG.Approximation

set_option synthInstance.maxSize 2048

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

private def jetOrder (a : List Axis) (ha : a.length ≤ 2) : Orders 2 :=
  ⟨⟨a.length, by omega⟩, a.get⟩

private theorem jetOrder_list (a : List Axis) (ha : a.length ≤ 2) :
    List.ofFn (jetOrder a ha).2 = a := List.ofFn_get a

private theorem scalarGradient_apply_slot (f : Test) (i j : Axis) :
    scalarGradient f (i,j) = if j = 0 then scalarL2 (testD i f) else 0 := by
  change scalarL2 ((if j = 0 then testD i else 0) f) = _
  split <;> simp_all

/-- Ordered derivatives of positive order through three are individual entries of the scalar jets. -/
def scalarDerivativeL2 (a : List Axis) (h₀ : 0 < a.length) (h₃ : a.length ≤ 3) :
    ScalarCompletion 2 →L[ℝ] RealL2 :=
  let t := jetOrder a.tail (by simp only [List.length_tail]; omega)
  let i := a.head (List.ne_nil_of_length_pos h₀)
  (PiLp.proj 2 (fun _ : Axis × Axis => RealL2) (𝕜 := ℝ) (i,0)) ∘L
    (PiLp.proj 2 (fun _ : Orders 2 => TensorL2) (𝕜 := ℝ) t) ∘L (scalarSpace 2).subtypeL

theorem scalarDerivativeL2_test (a : List Axis) (h₀ : 0 < a.length) (h₃ : a.length ≤ 3) (f : Test) :
    scalarDerivativeL2 a h₀ h₃ (includeScalar 2 f) = (testDerivatives a f).toLp 2 volume := by
  cases a with
  | nil => simp at h₀
  | cons i a =>
    change scalarJets 2 f (jetOrder (i :: a).tail _) (i,0) = _
    rw [scalarJets_apply, jetOrder_list, scalarGradient_apply_slot, ite_eq_left rfl]
    rfl

theorem scalarDerivativeL2_test_ae (a : List Axis) (h₀ : 0 < a.length) (h₃ : a.length ≤ 3) (f : Test) :
    ⇑(scalarDerivativeL2 a h₀ h₃ (includeScalar 2 f)) =ᵐ[volume] spatialDerivative f a := by
  rw [scalarDerivativeL2_test, ← testDerivatives_apply]
  exact (testDerivatives a f).coeFn_toLp 2 volume

theorem scalarDerivativeL2_bound (a : List Axis) (h₀ : 0 < a.length) (h₃ : a.length ≤ 3)
    (u : ScalarCompletion 2) : ‖scalarDerivativeL2 a h₀ h₃ u‖ ≤ ‖u‖ := by
  exact (PiLp.norm_apply_le (u.val (jetOrder a.tail _)) _).trans
    (PiLp.norm_apply_le u.val (jetOrder a.tail _))

private def testDerivativeLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : List Axis) :
    Test →L[ℝ] Lp ℝ p (volume : Measure Space3) :=
  SchwartzMap.toLpCLM ℝ ℝ p volume ∘L testDerivatives a

private theorem testDerivativeLp_norm (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : List Axis) (f : Test) :
    ‖testDerivativeLp p a f‖ = lpNorm (testDerivatives a f) p volume :=
  SchwartzMap.norm_toLp

private theorem testDerivative_l2_bound (a : List Axis) (h₀ : 0 < a.length) (h₃ : a.length ≤ 3) (f : Test) :
    lpNorm (testDerivatives a f) 2 volume ≤ ‖includeScalar 2 f‖ := by
  rw [← testDerivativeLp_norm]
  change ‖(testDerivatives a f).toLp 2 volume‖ ≤ _
  rw [← scalarDerivativeL2_test a h₀ h₃ f]
  exact scalarDerivativeL2_bound a h₀ h₃ _

def sobolevFactor : ℝ := 3 * compactSobolevConstant

theorem testDerivative_l6_bound (a : List Axis) (h₂ : a.length ≤ 2) (f : Test) :
    lpNorm (testDerivatives a f) 6 volume ≤ sobolevFactor * ‖includeScalar 2 f‖ := by
  let g := testDerivatives a f
  have hmem (i : Axis) : MemLp (partialD g i) 2 volume := by
    rw [← testD_apply]
    exact (testD i g).memLp 2 volume
  have hsob := (sobolev_l6_of_memLp (g.smooth 1) hmem (Or.inl (g.memLp 2 volume))).2
  have hder (i : Axis) : lpNorm (partialD g i) 2 volume ≤ ‖includeScalar 2 f‖ := by
    change lpNorm (testD i g) 2 volume ≤ _
    exact testDerivative_l2_bound (i :: a) (by simp) (by simp; omega) f
  have hs : ∑ i : Axis, lpNorm (partialD g i) 2 volume ≤ 3 * ‖includeScalar 2 f‖ := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hder i)
  calc
    _ ≤ compactSobolevConstant * (3 * ‖includeScalar 2 f‖) :=
      hsob.trans (mul_le_mul_of_nonneg_left hs compactSobolevConstant_nonneg)
    _ = _ := by rw [sobolevFactor]; ring

/-- Sobolev representatives of ordered derivatives of order zero through two. -/
def scalarDerivativeL6 (a : List Axis) (_ : a.length ≤ 2) :
    ScalarCompletion 2 →L[ℝ] Lp ℝ 6 (volume : Measure Space3) :=
  (testDerivativeLp 6 a).toLinearMap.extendOfNorm (includeScalar 2).toLinearMap

theorem scalarDerivativeL6_test (a : List Axis) (h₂ : a.length ≤ 2) (f : Test) :
    scalarDerivativeL6 a h₂ (includeScalar 2 f) = (testDerivatives a f).toLp 6 volume :=
  LinearMap.extendOfNorm_eq (dense_scalar 2) ⟨sobolevFactor, fun g =>
    (testDerivativeLp_norm 6 a g).trans_le (testDerivative_l6_bound a h₂ g)⟩ f

theorem scalarDerivativeL6_test_ae (a : List Axis) (h₂ : a.length ≤ 2) (f : Test) :
    ⇑(scalarDerivativeL6 a h₂ (includeScalar 2 f)) =ᵐ[volume] spatialDerivative f a := by
  rw [scalarDerivativeL6_test, ← testDerivatives_apply]
  exact (testDerivatives a f).coeFn_toLp 6 volume

theorem test_l3_interpolation (g : Test) :
    lpNorm g 3 volume ≤ max (lpNorm g 2 volume) (lpNorm g 6 volume) := by
  let : ENNReal.HolderTriple 2 6 (3 / 2) := by
    have h : Real.HolderTriple 2 6 (3 / 2) := by rw [Real.holderTriple_iff]; norm_num
    simpa [ENNReal.ofReal_div_of_pos] using h.ennrealOfReal
  have hr : ((3 / 2 : ℝ≥0∞) * ENNReal.ofReal (↑(2 : ℕ) : ℝ)) = 3 := by
    rw [ENNReal.ofReal_natCast, Nat.cast_ofNat, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
  have hs := eLpNorm_norm_rpow (μ := volume) (p := (3/2)) (q := (↑(2 : ℕ) : ℝ))
    (⇑g) g.continuous.aestronglyMeasurable (by norm_num)
  rw [hr, ENNReal.rpow_natCast] at hs
  have he : eLpNorm (⇑g * ⇑g) (3/2) volume = eLpNorm g 3 volume ^ (2 : ℕ) := by
    have heq : (fun x => ‖g x‖ ^ (↑(2 : ℕ) : ℝ)) = (⇑g * ⇑g : Function3) := by
      funext x
      rw [Real.rpow_natCast, Real.norm_eq_abs, sq_abs, Pi.mul_apply, _root_.sq]
    rwa [heq] at hs
  have hprod := spatial_lpNorm_mul (r := 3/2) (g.memLp 2 volume) (g.memLp 6 volume)
  rw [← toReal_eLpNorm, he, ENNReal.toReal_pow] at hprod
  apply le_of_sq_le_sq _ (lpNorm_nonneg.trans (le_max_left _ _))
  refine hprod.trans ?_
  rw [_root_.sq]
  exact mul_le_mul (le_max_left _ _) (le_max_right _ _) lpNorm_nonneg
    (lpNorm_nonneg.trans (le_max_left _ _))

theorem testDerivative_l3_bound (a : List Axis) (h₀ : 0 < a.length) (h₂ : a.length ≤ 2) (f : Test) :
    lpNorm (testDerivatives a f) 3 volume ≤ max 1 sobolevFactor * ‖includeScalar 2 f‖ := by
  apply (test_l3_interpolation _).trans
  apply max_le
  · have h := mul_le_mul_of_nonneg_right (le_max_left 1 sobolevFactor) (norm_nonneg (includeScalar 2 f))
    rw [one_mul] at h
    exact (testDerivative_l2_bound a h₀ (by omega) f).trans h
  · exact (testDerivative_l6_bound a h₂ f).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Interpolated representatives of the first and second ordered derivatives. -/
def scalarDerivativeL3 (a : List Axis) (_ : 0 < a.length) (_ : a.length ≤ 2) :
    ScalarCompletion 2 →L[ℝ] Lp ℝ 3 (volume : Measure Space3) :=
  (testDerivativeLp 3 a).toLinearMap.extendOfNorm (includeScalar 2).toLinearMap

theorem scalarDerivativeL3_test (a : List Axis) (h₀ : 0 < a.length) (h₂ : a.length ≤ 2) (f : Test) :
    scalarDerivativeL3 a h₀ h₂ (includeScalar 2 f) = (testDerivatives a f).toLp 3 volume :=
  LinearMap.extendOfNorm_eq (dense_scalar 2) ⟨max 1 sobolevFactor, fun g =>
    (testDerivativeLp_norm 3 a g).trans_le (testDerivative_l3_bound a h₀ h₂ g)⟩ f

theorem scalarDerivativeL3_test_ae (a : List Axis) (h₀ : 0 < a.length) (h₂ : a.length ≤ 2) (f : Test) :
    ⇑(scalarDerivativeL3 a h₀ h₂ (includeScalar 2 f)) =ᵐ[volume] spatialDerivative f a := by
  rw [scalarDerivativeL3_test, ← testDerivatives_apply]
  exact (testDerivatives a f).coeFn_toLp 3 volume

private theorem lpNorm_ball_four_le {f : Function3} (hf : MemLp f 6 volume) (x : Space3) :
    lpNorm f 4 (volume.restrict (ball x 1)) ≤
      (volume (ball (0 : Space3) 1) ^ (1 / 12 : ℝ)).toReal * lpNorm f 6 volume := by
  let μ := volume.restrict (ball x 1)
  have hμ : μ univ = volume (ball (0 : Space3) 1) := by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ, Measure.addHaar_ball_center]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 4) (q := 6) (μ := μ)
    (by norm_num) hf.aestronglyMeasurable.restrict
  have he : eLpNorm f 4 μ ≤ eLpNorm f 6 volume * volume (ball (0 : Space3) 1) ^ (1 / 12 : ℝ) := by
    simp only [hμ, ENNReal.toReal_ofNat, show 1 / (4 : ℝ) - 1 / 6 = 1 / 12 by norm_num] at h
    refine h.trans ?_
    gcongr
    exact Measure.restrict_le_self
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, mul_comm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_ball_lt_top.ne).ne) he

private def testDerivativeBCF (a : List Axis) : Test →L[ℝ] BoundedField :=
  SchwartzMap.toBoundedContinuousFunctionCLM ℝ Space3 ℝ ∘L testDerivatives a

private theorem testDerivativeBCF_bound (a : List Axis) (h₁ : a.length ≤ 1) :
    ∃ C : ℝ, ∀ f : Test, ‖testDerivativeBCF a f‖ ≤ C * ‖includeScalar 2 f‖ := by
  obtain ⟨M, hM, hMorrey⟩ := exists_morrey_ball_constant
  let V := (volume (ball (0 : Space3) 1) ^ (1 / 12 : ℝ)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨M * (4 * V * sobolevFactor), fun f => BoundedContinuousFunction.norm_le_of_nonempty.mpr ?_⟩
  intro x
  let g := testDerivatives a f
  let D := V * (sobolevFactor * ‖includeScalar 2 f‖)
  change ‖g x‖ ≤ _
  have hm := hMorrey g (g.smooth 1) x 1 zero_lt_one
  simp only [Real.one_rpow, one_mul, toReal_eLpNorm] at hm
  have hF : lpNorm g 4 (volume.restrict (ball x 1)) ≤ D :=
    (lpNorm_ball_four_le (g.memLp 6 volume) x).trans
      (mul_le_mul_of_nonneg_left (testDerivative_l6_bound a (by omega) f) hV)
  have hD (i : Axis) : lpNorm (partialD g i) 4 (volume.restrict (ball x 1)) ≤ D := by
    rw [← testD_apply]
    exact (lpNorm_ball_four_le ((testD i g).memLp 6 volume) x).trans
      (mul_le_mul_of_nonneg_left (testDerivative_l6_bound (i :: a) (by simp; omega) f) hV)
  have hs : (∑ i : Axis, lpNorm (partialD g i) 4 (volume.restrict (ball x 1))) ≤ 3 * D := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hD i)
  calc
    _ ≤ M * (D + 3 * D) := hm.trans (mul_le_mul_of_nonneg_left (add_le_add hF hs) hM.le)
    _ = _ := by dsimp only [D]; ring

/-- Bounded continuous representatives of order-zero and first-order scalar slots. -/
def scalarDerivativeBCF (a : List Axis) (_ : a.length ≤ 1) :
    ScalarCompletion 2 →L[ℝ] BoundedField :=
  (testDerivativeBCF a).toLinearMap.extendOfNorm (includeScalar 2).toLinearMap

theorem scalarDerivativeBCF_test (a : List Axis) (h₁ : a.length ≤ 1) (f : Test) :
    ⇑(scalarDerivativeBCF a h₁ (includeScalar 2 f)) = spatialDerivative f a := by
  have he : scalarDerivativeBCF a h₁ (includeScalar 2 f) = testDerivativeBCF a f :=
    LinearMap.extendOfNorm_eq (dense_scalar 2) (testDerivativeBCF_bound a h₁) f
  rw [he, ← testDerivatives_apply]
  rfl

private theorem scalarGradient_component_bound (i : Axis) (Y : Axis → Test) :
    ‖scalarGradient (Y i)‖ ≤ ‖vectorGradient Y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro j _
  simp only [scalarGradient_apply_slot, vectorGradient_apply, apply_ite norm, norm_zero,
    apply_ite (fun x : ℝ => x ^ (2 : ℕ)), ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.single_le_sum (fun k _ => sq_nonneg ‖scalarL2 (testD j (Y k))‖) (Finset.mem_univ i)

private def testVectorComponent (i : Axis) : (Axis → Test) →L[ℝ] ScalarCompletion 2 :=
  includeScalar 2 ∘L ContinuousLinearMap.proj i

private theorem testVectorComponent_bound (i : Axis) (Y : Axis → Test) :
    ‖testVectorComponent i Y‖ ≤ ‖includeVector 2 Y‖ := by
  change ‖scalarJets 2 (Y i)‖ ≤ ‖vectorJets 2 Y‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro a _
  rw [scalarJets_apply, vectorJets_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) ((scalarGradient_component_bound i
    (vectorTestD (List.ofFn a.2) Y)).trans (long_bound _)) 2

/-- A coordinate projection from the strong vector space to the strong scalar space. -/
def vectorComponent (i : Axis) : VectorField 2 →L[ℝ] ScalarCompletion 2 :=
  (testVectorComponent i).toLinearMap.extendOfNorm (includeVector 2).toLinearMap

theorem vectorComponent_test (i : Axis) (Y : Axis → Test) :
    vectorComponent i (includeVector 2 Y) = includeScalar 2 (Y i) :=
  LinearMap.extendOfNorm_eq (dense_vector 2) ⟨1, fun Z => by
    change ‖testVectorComponent i Z‖ ≤ 1 * ‖includeVector 2 Z‖
    rw [one_mul]
    exact testVectorComponent_bound i Z⟩ Y


theorem vectorComponent_opNorm_le (i : Axis) : ‖vectorComponent i‖ ≤ 1 := by
  apply LinearMap.opNorm_extendOfNorm_le (dense_vector 2) zero_le_one
  intro Y
  change ‖testVectorComponent i Y‖ ≤ 1 * ‖includeVector 2 Y‖
  rw [one_mul]
  exact testVectorComponent_bound i Y

private theorem exists_scalarApproximation (u : ScalarCompletion 2) :
    ∃ f : ℕ → Test, Tendsto (fun n => includeScalar 2 (f n)) atTop (𝓝 u) := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (dense_scalar 2 u)
  choose f hf using hv
  exact ⟨f, by simpa only [hf] using hlim⟩

private theorem lpSlots_agree {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (P : ScalarCompletion 2 →L[ℝ] Lp ℝ p (volume : Measure Space3))
    (Q : ScalarCompletion 2 →L[ℝ] Lp ℝ q (volume : Measure Space3))
    (h : ∀ f : Test, ⇑(P (includeScalar 2 f)) =ᵐ[volume] ⇑(Q (includeScalar 2 f)))
    (u : ScalarCompletion 2) : ⇑(P u) =ᵐ[volume] ⇑(Q u) := by
  obtain ⟨f, hf⟩ := exists_scalarApproximation u
  have hP := tendstoInMeasure_of_tendsto_Lp (P.continuous.continuousAt.tendsto.comp hf)
  have hQ := tendstoInMeasure_of_tendsto_Lp (Q.continuous.continuousAt.tendsto.comp hf)
  exact tendstoInMeasure_ae_unique hP (hQ.congr_left fun n => (h (f n)).symm)

set_option maxHeartbeats 600000 in
theorem scalarDerivativeL2_ae_L6 (a : List Axis) (h₀ : 0 < a.length) (h₂ : a.length ≤ 2)
    (u : ScalarCompletion 2) :
    ⇑(scalarDerivativeL2 a h₀ (by omega) u) =ᵐ[volume] ⇑(scalarDerivativeL6 a h₂ u) :=
  lpSlots_agree (p := 2) (q := 6) (scalarDerivativeL2 a h₀ (by omega))
    (scalarDerivativeL6 a h₂) (fun f =>
      (scalarDerivativeL2_test_ae a h₀ (by omega) f).trans (scalarDerivativeL6_test_ae a h₂ f).symm) u

theorem scalarDerivativeL3_ae_L6 (a : List Axis) (h₀ : 0 < a.length) (h₂ : a.length ≤ 2)
    (u : ScalarCompletion 2) :
    ⇑(scalarDerivativeL3 a h₀ h₂ u) =ᵐ[volume] ⇑(scalarDerivativeL6 a h₂ u) :=
  lpSlots_agree _ _ (fun f => (scalarDerivativeL3_test_ae a h₀ h₂ f).trans
    (scalarDerivativeL6_test_ae a h₂ f).symm) u

theorem scalarDerivativeL2_ae_L3 (a : List Axis) (h₀ : 0 < a.length) (h₂ : a.length ≤ 2)
    (u : ScalarCompletion 2) :
    ⇑(scalarDerivativeL2 a h₀ (by omega) u) =ᵐ[volume] ⇑(scalarDerivativeL3 a h₀ h₂ u) :=
  (scalarDerivativeL2_ae_L6 a h₀ h₂ u).trans (scalarDerivativeL3_ae_L6 a h₀ h₂ u).symm

private theorem bcf_tendstoInMeasure {v : ℕ → BoundedField} {u : BoundedField}
    (h : Tendsto v atTop (𝓝 u)) :
    TendstoInMeasure (volume : Measure Space3) (fun n => ⇑(v n)) atTop ⇑u := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_iff_dist_tendsto_zero.mp h).eventually_lt_const hε] with n hn
  have hempty : {x | ε ≤ dist (v n x) (u x)} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx =>
      (not_lt_of_ge hx) ((BoundedContinuousFunction.dist_coe_le_dist x).trans_lt hn)
  rw [hempty, measure_empty]

theorem scalarDerivativeBCF_ae_L6 (a : List Axis) (h₁ : a.length ≤ 1) (u : ScalarCompletion 2) :
    ⇑(scalarDerivativeBCF a h₁ u) =ᵐ[volume] ⇑(scalarDerivativeL6 a (by omega) u) := by
  obtain ⟨f, hf⟩ := exists_scalarApproximation u
  have hB := bcf_tendstoInMeasure
    ((scalarDerivativeBCF a h₁).continuous.continuousAt.tendsto.comp hf)
  have hL := tendstoInMeasure_of_tendsto_Lp
    ((scalarDerivativeL6 a (by omega)).continuous.continuousAt.tendsto.comp hf)
  refine tendstoInMeasure_ae_unique hB (hL.congr_left fun n => ?_)
  change ⇑(scalarDerivativeL6 a (by omega) (includeScalar 2 (f n))) =ᵐ[volume]
    ⇑(scalarDerivativeBCF a h₁ (includeScalar 2 (f n)))
  rw [scalarDerivativeBCF_test]
  exact scalarDerivativeL6_test_ae a (by omega) (f n)

theorem scalarDerivativeBCF_ae_L3 (a : List Axis) (h₀ : 0 < a.length) (h₁ : a.length ≤ 1)
    (u : ScalarCompletion 2) :
    ⇑(scalarDerivativeBCF a h₁ u) =ᵐ[volume] ⇑(scalarDerivativeL3 a h₀ (by omega) u) :=
  (scalarDerivativeBCF_ae_L6 a h₁ u).trans (scalarDerivativeL3_ae_L6 a h₀ (by omega) u).symm

theorem scalarDerivativeBCF_ae_L2 (a : List Axis) (h₀ : 0 < a.length) (h₁ : a.length ≤ 1)
    (u : ScalarCompletion 2) :
    ⇑(scalarDerivativeBCF a h₁ u) =ᵐ[volume] ⇑(scalarDerivativeL2 a h₀ (by omega) u) :=
  (scalarDerivativeBCF_ae_L6 a h₁ u).trans (scalarDerivativeL2_ae_L6 a h₀ (by omega) u).symm

private def gradientComponent (i : Axis) : BoundedField →L[ℝ] BoundedGradient :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)
    ).compLeftContinuousBounded Space3

private def scalarGradientBCF : ScalarCompletion 2 →L[ℝ] BoundedGradient :=
  ∑ i, gradientComponent i ∘L scalarDerivativeBCF [i] (by simp)

private theorem scalarGradientBCF_apply (u : ScalarCompletion 2) (x : Space3) :
    scalarGradientBCF u x =
      ∑ i, scalarDerivativeBCF [i] (by simp) u x • (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ) := by
  rw [scalarGradientBCF, sum_apply, BoundedContinuousFunction.sum_apply]
  rfl

private theorem scalarGradientBCF_hasFDerivAt (u : ScalarCompletion 2) (x : Space3) :
    HasFDerivAt (⇑(scalarDerivativeBCF [] (by simp) u)) (scalarGradientBCF u x) x := by
  suffices (scalarDerivativeBCF [] (by simp) u, scalarGradientBCF u) ∈ gradientGraph from this x
  refine (dense_scalar 2).induction_on u
    (gradientGraph_closed.preimage ((scalarDerivativeBCF [] (by simp)).prod scalarGradientBCF).continuous) ?_
  intro f y
  change HasFDerivAt (⇑(scalarDerivativeBCF [] (by simp) (includeScalar 2 f)))
    (scalarGradientBCF (includeScalar 2 f) y) y
  simp only [scalarGradientBCF_apply, scalarDerivativeBCF_test, spatialDerivative,
    List.foldr_nil, List.foldr_cons, ← fderiv_partialD]
  exact f.hasFDerivAt y

/-- The order-one bounded representatives are the derivatives of the order-zero representative. -/
theorem scalarDerivativeBCF_hasFDerivAt (u : ScalarCompletion 2) (x : Space3) :
    HasFDerivAt (⇑(scalarDerivativeBCF [] (by simp) u))
      (∑ i, scalarDerivativeBCF [i] (by simp) u x • (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)) x := by
  rw [← scalarGradientBCF_apply]
  exact scalarGradientBCF_hasFDerivAt u x

theorem scalarDerivativeBCF_partialD (i : Axis) (u : ScalarCompletion 2) :
    partialD (scalarDerivativeBCF [] (by simp) u) i = ⇑(scalarDerivativeBCF [i] (by simp) u) := by
  funext x
  rw [partialD, (scalarGradientBCF_hasFDerivAt u x).fderiv, scalarGradientBCF_apply]
  simp [axis, EuclideanSpace.proj, PiLp.single_apply]

theorem scalarDerivativeBCF_contDiff (u : ScalarCompletion 2) :
    ContDiff ℝ 1 (⇑(scalarDerivativeBCF [] (by simp) u)) := by
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨fun x => (scalarGradientBCF_hasFDerivAt u x).differentiableAt, ?_⟩
  have he : fderiv ℝ (⇑(scalarDerivativeBCF [] (by simp) u)) = ⇑(scalarGradientBCF u) :=
    funext fun x => (scalarGradientBCF_hasFDerivAt u x).fderiv
  rw [he]
  exact (scalarGradientBCF u).continuous

end QG.Scalar.Geometry.Dirichlet
