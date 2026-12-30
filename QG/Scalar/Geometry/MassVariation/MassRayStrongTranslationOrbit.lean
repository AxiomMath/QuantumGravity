import QG.Scalar.Geometry.MassVariation.MassRayStrongInverseRecovery
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! The converse to finite strong Dirichlet recovery. -/

noncomputable section
open Filter Set ContinuousLinearMap
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048

open private jetsShift scalarJets_shift from QG.Scalar.Geometry.Dirichlet.AuxOrbit
open private fromAxis fromAxis_apply from QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit
open private scalarOrderZeroShift from QG.Scalar.Geometry.MassVariation.MassRayHessianTranslation
open private firstOrderIndex from QG.Scalar.Geometry.MassVariation.MassRayWeakTranslationJets

private def wordIndex {s : ℕ} (l : List Axis) (h : l.length ≤ s) : Orders s :=
  ⟨⟨l.length, Nat.lt_succ_of_le h⟩, l.get⟩

private theorem wordIndex_list {s : ℕ} {l : List Axis} (h : l.length ≤ s) :
    List.ofFn (wordIndex l h).2 = l := List.ofFn_get l

private def wordOrbit {s : ℕ} (l : List Axis) (h : l.length ≤ s) (x : Space3) :
    ScalarCompletion s →L[ℝ] TensorL2 :=
  PiLp.proj 2 (fun _ : Orders s => TensorL2) (𝕜 := ℝ) (wordIndex l h) ∘L
    (jetsShift s x).toContinuousLinearEquiv.toContinuousLinearMap ∘L (scalarSpace s).subtypeL

private theorem wordOrbit_bound {s : ℕ} {l : List Axis} (h : l.length ≤ s) (x : Space3)
    (u : ScalarCompletion s) : ‖wordOrbit l h x u‖ ≤ ‖u‖ :=
  (PiLp.norm_apply_le (jetsShift s x u.val) (wordIndex l h)).trans_eq ((jetsShift s x).norm_map _)

private theorem wordOrbit_test {s : ℕ} {l : List Axis} (h : l.length ≤ s) (f : Test) :
    (fun x => wordOrbit l h x (includeScalar s f)) =
      spatialDifferentialWord (scalarGradientOrbit (includeScalar 0 f)) l := by
  unfold scalarGradientOrbit
  rw [scalarZeroGradient_test_shift_word]
  funext x
  change jetsShift s x (scalarJets s f) (wordIndex l h) = _
  rw [← scalarJets_shift, scalarJets_apply, wordIndex_list]

private theorem wordOrbit_continuous {s : ℕ} {l : List Axis} (h : l.length ≤ s) (u : ScalarCompletion s) :
    Continuous (fun x => wordOrbit l h x u) := by
  apply continuous_of_uniform_approx_of_continuous
  intro S hS
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hS
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp (dense_scalar s) u ε hε
  refine ⟨fun x => wordOrbit l h x (includeScalar s f), ?_, fun x => hsub ?_⟩
  · rw [wordOrbit_test]
    exact (spatialDifferentialWord_smooth (scalarZeroGradient_test_shift_contDiff f) l 0).continuous
  · change dist (wordOrbit l h x u) (wordOrbit l h x (includeScalar s f)) < ε
    rw [dist_eq_norm, ← map_sub]
    exact (wordOrbit_bound h x _).trans_lt (by rwa [← dist_eq_norm])

private def wordDerivative {s : ℕ} (l : List Axis) (h : l.length + 1 ≤ s) (x : Space3) :
    ScalarCompletion s →L[ℝ] Space3 →L[ℝ] TensorL2 :=
  fromAxis ∘L ContinuousLinearMap.pi fun i : Axis =>
    wordOrbit (i :: l) (by simpa only [List.length_cons] using h) x

private theorem wordDerivative_bound {s : ℕ} {l : List Axis} (h : l.length + 1 ≤ s) (x : Space3)
    (u : ScalarCompletion s) : ‖wordDerivative l h x u‖ ≤ ‖fromAxis (E := TensorL2)‖ * ‖u‖ := by
  change ‖fromAxis (fun i : Axis => wordOrbit (i :: l) _ x u)‖ ≤ _
  exact ((fromAxis (E := TensorL2)).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i => wordOrbit_bound _ x u)
    (norm_nonneg (fromAxis (E := TensorL2))))

private theorem wordOrbit_hasFDerivAt_test {s : ℕ} {l : List Axis} (hl : l.length + 1 ≤ s)
    (f : Test) (x : Space3) :
    HasFDerivAt (fun x => wordOrbit l (by omega) x (includeScalar s f))
      (wordDerivative l hl x (includeScalar s f)) x := by
  rw [wordOrbit_test]
  let G := spatialDifferentialWord (scalarGradientOrbit (includeScalar 0 f)) l
  have hG : DifferentiableAt ℝ G x :=
    ((spatialDifferentialWord_smooth (scalarZeroGradient_test_shift_contDiff f) l 1).differentiable
      one_ne_zero) x
  have he (i : Axis) : wordOrbit (i :: l) (by simpa only [List.length_cons] using hl)
      x (includeScalar s f) = fderiv ℝ G x (axis i) := by
    exact congrFun (wordOrbit_test (by simpa only [List.length_cons] using hl) f) x
  have h' : wordDerivative l hl x (includeScalar s f) = fderiv ℝ G x := by
    change fromAxis (fun i : Axis => wordOrbit (i :: l) _ x (includeScalar s f)) = _
    simp only [he, fromAxis_apply]
  rw [h']
  exact hG.hasFDerivAt

private theorem wordOrbit_hasFDerivAt {s : ℕ} {l : List Axis} (hl : l.length + 1 ≤ s)
    (u : ScalarCompletion s) (x : Space3) :
    HasFDerivAt (fun x => wordOrbit l (by omega) x u) (wordDerivative l hl x u) x := by
  obtain ⟨a, ha, hau⟩ := mem_closure_iff_seq_limit.mp (dense_scalar s u)
  choose f hf using ha
  have ht : Tendsto (fun n => includeScalar s (f n)) atTop (𝓝 u) := hau.congr (fun n => (hf n).symm)
  refine hasFDerivAt_of_tendstoUniformly
    (f := fun n x => wordOrbit l (by omega) x (includeScalar s (f n)))
    (f' := fun n x => wordDerivative l hl x (includeScalar s (f n)))
    (g' := fun x => wordDerivative l hl x u) ?_
    (fun n x => wordOrbit_hasFDerivAt_test hl (f n) x)
    (fun x => ((wordOrbit l (by omega) x).continuous.tendsto u).comp ht) x
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let C := ‖fromAxis (E := TensorL2)‖ + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  filter_upwards [Metric.tendsto_nhds.mp ht (ε / C) (div_pos hε hC)] with n hn x
  rw [dist_eq_norm, ← map_sub]
  have hnorm : ‖u - includeScalar s (f n)‖ < ε / C := by
    rw [← dist_eq_norm, dist_comm]
    exact hn
  have hsmall : C * ‖u - includeScalar s (f n)‖ < ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hnorm
  exact ((wordDerivative_bound hl x _).trans (mul_le_mul_of_nonneg_right
    (show ‖fromAxis (E := TensorL2)‖ ≤ C by dsimp only [C]; linarith) (norm_nonneg _))).trans_lt hsmall

private theorem wordOrbit_contDiff {s : ℕ} (u : ScalarCompletion s) (n : ℕ) (l : List Axis)
    (h : n + l.length ≤ s) :
    ContDiff ℝ n (fun x => wordOrbit l (by omega) x u) := by
  induction n generalizing l with
  | zero => exact contDiff_zero.mpr (wordOrbit_continuous _ u)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have hd (x : Space3) := wordOrbit_hasFDerivAt (l := l) (by omega) u x
    have he : fderiv ℝ (fun x => wordOrbit l (by omega) x u) =
        fun x => wordDerivative l (by omega) x u := funext fun x => (hd x).fderiv
    refine ⟨fun x => (hd x).differentiableAt, fun h => (WithTop.coe_ne_top h).elim, ?_⟩
    rw [he]
    exact fromAxis.contDiff.comp (contDiff_pi.mpr fun i => ih (i :: l) (by
      simp only [List.length_cons]; omega))

private theorem empty_wordOrbit_eq {s : ℕ} (u : ScalarCompletion s) (x : Space3) :
    wordOrbit [] (Nat.zero_le s) x u = scalarGradientOrbit (dirichletForget (Nat.zero_le s) u) x := by
  refine (dense_scalar s).induction_on u
    (isClosed_eq (wordOrbit [] (Nat.zero_le s) x).continuous
      (((scalarZeroGradient.continuous.comp (scalarOrderZeroShift x).continuous).comp
        (dirichletForget (Nat.zero_le s)).continuous))) ?_
  intro f
  rw [dirichletForget_test]
  exact congrFun (wordOrbit_test (l := []) (Nat.zero_le s) f) x

/-- The gradient translation orbit of a strong order-s scalar is Cˢ.
Its directional derivatives use the original ordered jet slots. -/
theorem scalarGradientOrbit_contDiff_of_scalar {s : ℕ} (u : ScalarCompletion s) :
    ContDiff ℝ s (scalarGradientOrbit (dirichletForget (Nat.zero_le s) u)) := by
  simpa only [empty_wordOrbit_eq] using wordOrbit_contDiff u s [] (by simp)

private theorem wordOrbit_derivative {s : ℕ} (u : ScalarCompletion s) (l : List Axis)
    (hl : l.length + 1 ≤ s) (i : Axis) :
    spatialDirection i (fun x => wordOrbit l (by omega) x u) =
      fun x => wordOrbit (i :: l) (by simpa only [List.length_cons] using hl) x u := by
  funext x
  rw [spatialDirection, (wordOrbit_hasFDerivAt hl u x).fderiv]
  let F : Axis → TensorL2 := fun i => wordOrbit (i :: l) (by simpa only [List.length_cons] using hl) x u
  change fromAxis F (axis i) = F i
  simp [fromAxis, axis, PiLp.single_apply]

private theorem wordOrbit_zero {s : ℕ} {l : List Axis} (h : l.length ≤ s) (u : ScalarCompletion s) :
    wordOrbit l h 0 u = u.val (wordIndex l h) := by
  refine (dense_scalar s).induction_on u (isClosed_eq (wordOrbit l h 0).continuous
    ((PiLp.proj 2 (fun _ : Orders s => TensorL2) (𝕜 := ℝ) (wordIndex l h)).continuous.comp
      continuous_subtype_val)) ?_
  intro f
  change jetsShift s 0 (scalarJets s f) (wordIndex l h) = scalarJets s f (wordIndex l h)
  rw [← scalarJets_shift, show shiftTest 0 f = f by
    ext x
    exact (shiftTest_apply 0 f x).trans (by rw [add_zero])]

private theorem scalarGradientOrbit_word_of_scalar {s : ℕ} (u : ScalarCompletion s) (l : List Axis)
    (h : l.length ≤ s) :
    spatialDifferentialWord (scalarGradientOrbit (dirichletForget (Nat.zero_le s) u)) l =
      fun x => wordOrbit l h x u := by
  induction l with
  | nil => exact funext fun x => (empty_wordOrbit_eq u x).symm
  | cons i l ih =>
    rw [spatialDifferentialWord_cons, ih (by simp only [List.length_cons] at h; omega)]
    exact wordOrbit_derivative u l (by simpa only [List.length_cons] using h) i

private theorem wordIndex_ofFn {s : ℕ} (a : Orders s) :
    wordIndex (List.ofFn a.2) (by simpa using a.1.isLt) = a := by
  rcases a with ⟨⟨n, hn⟩, d⟩
  have he : (⟨(List.ofFn d).length, (List.ofFn d).get⟩ : Σ n, Fin n → Axis) = ⟨n,d⟩ :=
    List.equivSigmaTuple.apply_symm_apply ⟨n,d⟩
  exact Sigma.ext (Fin.ext (congrArg Sigma.fst he)) (Sigma.mk.inj_iff.mp he).2

/-- Forgetting higher ordered gradients retains an injective embedding
into the actual weak Dirichlet space. -/
theorem dirichletForget_zero_injective (s : ℕ) :
    Function.Injective (dirichletForget (Nat.zero_le s)) := by
  intro u v huv
  apply Subtype.ext
  apply PiLp.ext
  intro a
  let l := List.ofFn a.2
  have hl : l.length ≤ s := by simpa only [l, List.length_ofFn, Nat.lt_succ_iff] using a.1.isLt
  have he (v : ScalarCompletion s) : v.val a =
      spatialDifferentialWord (scalarGradientOrbit (dirichletForget (Nat.zero_le s) v)) l 0 := by
    rw [scalarGradientOrbit_word_of_scalar v l hl]
    change v.val a = wordOrbit l hl 0 v
    rw [wordOrbit_zero hl v, wordIndex_ofFn]
  rw [he u, he v, huv]

private def fromZeroGradient : TensorL2 →L[ℝ] ScalarCompletion 0 :=
  (scalarSpace 0).orthogonalProjectionOnto ∘L (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun _ : Orders 0 => ContinuousLinearMap.id ℝ TensorL2)

private theorem fromZeroGradient_apply (u : ScalarCompletion 0) : fromZeroGradient (scalarZeroGradient u) = u := by
  let J : Jets 0 := WithLp.toLp 2 fun _ => scalarZeroGradient u
  have hJ : J = u.val := by
    apply PiLp.ext
    intro a
    have he : a = firstOrderIndex 0 := by
      rcases a with ⟨⟨n, hn⟩, d⟩
      have hz : n = 0 := by omega
      subst n
      have hd : d = Fin.elim0 := funext fun i => i.elim0
      subst d
      rfl
    rw [he]
    rfl
  change (scalarSpace 0).orthogonalProjectionOnto J = u
  rw [hJ, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- The original weak scalar translation of any strong order-s scalar
is Cˢ as a weak scalar map. -/
theorem scalarOrderZeroShift_contDiff_of_scalar {s : ℕ} (u : ScalarCompletion s) :
    ContDiff ℝ s (fun x => scalarOrderZeroShift x (dirichletForget (Nat.zero_le s) u)) := by
  have h := fromZeroGradient.contDiff.comp (scalarGradientOrbit_contDiff_of_scalar u)
  simpa only [Function.comp_def, scalarGradientOrbit, fromZeroGradient_apply] using h

end QG.Scalar.Geometry.Dirichlet
