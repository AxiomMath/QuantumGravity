import QG.Scalar.Measurements.NullFaces.Operators.FaceRelativeFiniteRank

/-! Lower limits of canonical relative entropy along finite-dimensional approximations. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory.RelativeVariational

open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records

private theorem continuousOn_operatorTest {H : Hilbert} (ρ σ : State H) {Z : ℝ → Op H}
    (hZ : ContinuousOn Z (Ioo (0 : ℝ) 1)) :
    ContinuousOn (fun x => operatorTest ρ σ (Z x) x) (Ioo (0 : ℝ) 1) := by
  have hr : Continuous (fun B : Op H => ρ.read B) := (readFunctional ρ).continuous
  have hs : Continuous (fun B : Op H => σ.read B) := (readFunctional σ).continuous
  have hAdj : ContinuousOn (fun x => (Z x).adjoint) (Ioo (0 : ℝ) 1) :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hZ
  have hre := Complex.continuous_re
  unfold operatorTest
  exact (continuousOn_const.sub continuousOn_id).mul
    ((continuousOn_const.mul (hre.comp_continuousOn
        ((hr.comp_continuousOn hZ).sub (hs.comp_continuousOn hZ)))).sub
      (continuousOn_id.mul (hre.comp_continuousOn (hr.comp_continuousOn (hZ.mul hAdj)))) |>.sub
      ((continuousOn_const.sub continuousOn_id).mul
        (hre.comp_continuousOn (hs.comp_continuousOn (hAdj.mul hZ)))))

/-- Finite-dimensional tests and Fatou's lemma transfer a lower limit of
operator evaluations to the canonical entropy on the original carrier. -/
theorem relative_le_liminf_of_test_approximation {H : Hilbert} {ι : Type*}
    (l : Filter ι) [l.IsCountablyGenerated] [l.NeBot]
    (K : ι → Hilbert) [∀ i, FiniteDimensional ℂ (K i).E]
    (ρ σ : State H) (r s : ∀ i, State (K i))
    (pull : ∀ i, Op H →L[ℂ] Op (K i))
    (happrox : ∀ Z : Op H, ∀ x ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (operatorTest ρ σ Z x) ≤
        l.liminf (fun i => ENNReal.ofReal (operatorTest (r i) (s i) (pull i Z) x))) :
    relative ρ σ ≤ l.liminf (fun i => relative (r i) (s i)) := by
  refine relative_le_of_optimal_tests ρ σ _ ?_
  intro a b F G I J n
  let Z := optimalTest F G I J n
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let f (i : ι) (x : ℝ) := ENNReal.ofReal (operatorTest (r i) (s i) (pull i (Z x)) x)
  have hm (i : ι) : AEMeasurable (f i) μ := by
    have hZ := (optimalTest_continuousOn F G I J n).mono Ioo_subset_Icc_self
    have ht := continuousOn_operatorTest (r i) (s i) ((pull i).continuous.comp_continuousOn hZ)
    exact (ENNReal.continuous_ofReal.comp_continuousOn ht).aemeasurable measurableSet_Ioo
  change (∫⁻ x, ENNReal.ofReal (operatorTest ρ σ (Z x) x) ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ x, l.liminf (fun i => f i x) ∂μ :=
      lintegral_mono_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono
        fun x hx => happrox (Z x) x hx)
    _ ≤ l.liminf (fun i => ∫⁻ x, f i x ∂μ) := lintegral_liminf_le' hm
    _ ≤ _ := Filter.liminf_le_liminf (Eventually.of_forall fun i =>
      finite_operator_integral_le_relative (r i) (s i) (fun x => pull i (Z x)))

private theorem read_pull_square {K H : Hilbert} (P : Operation K H) (τ : State K) (Z : Op H) :
    (τ.read ((P.pull Z).adjoint * P.pull Z)).re ≤ (τ.read (P.pull (Z.adjoint * Z))).re := by
  obtain ⟨k⟩ := hasKraus P
  let V := stack k.V k.sum k.bound
  have hV (B : Op H) : P.pull B = dilatedPull V B :=
    operatorDiag fun u => (k.reading B u).unique (dilatedPair V B u u)
  refine hasSum_le (fun j => ?_) (Complex.hasSum_re (readSum τ _)) (Complex.hasSum_re (readSum τ _))
  let u := τ.vec j
  let w := amplify k.index Z (V u)
  have hsq : ⟪u, P.pull (Z.adjoint * Z) u⟫_ℂ = ⟪w, w⟫_ℂ := by
    rw [hV]
    apply (dilatedPair V (Z.adjoint * Z) u u).unique
    apply (lp.hasSum_inner w w).congr_fun
    intro i
    change ⟪V u i, (Z.adjoint * Z) (V u i)⟫_ℂ = ⟪Z (V u i), Z (V u i)⟫_ℂ
    rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
  change (⟪u, ((P.pull Z).adjoint * P.pull Z) u⟫_ℂ).re ≤ _
  rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right, hsq]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [hV]
  change ‖V.adjoint w‖ ≤ ‖w‖
  have hv : ‖V.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact stackBound _ _ _
  simpa only [one_mul] using V.adjoint.le_of_opNorm_le hv w

/-- If bounded readings of both returned states converge to the original
readings, the finite output entropies control the original relative entropy.
The same normal operation returns both states at each index. -/
theorem relative_le_liminf_of_returned_reads {H : Hilbert} {ι : Type*}
    (l : Filter ι) [l.IsCountablyGenerated] [l.NeBot]
    (K : ι → Hilbert) [∀ i, FiniteDimensional ℂ (K i).E]
    (ρ σ : State H) (r s : ∀ i, State (K i)) (P : ∀ i, Operation (K i) H)
    (hr : ∀ B : Op H, Tendsto (fun i => (r i).read ((P i).pull B)) l (𝓝 (ρ.read B)))
    (hs : ∀ B : Op H, Tendsto (fun i => (s i).read ((P i).pull B)) l (𝓝 (σ.read B))) :
    relative ρ σ ≤ l.liminf (fun i => relative (r i) (s i)) := by
  refine relative_le_liminf_of_test_approximation l K ρ σ r s (fun i => (P i).pull) ?_
  intro Z x hx
  let f (i : ι) := (1 - x) * (2 * ((r i).read ((P i).pull Z) - (s i).read ((P i).pull Z)).re -
    x * ((r i).read ((P i).pull (Z * Z.adjoint))).re -
    (1 - x) * ((s i).read ((P i).pull (Z.adjoint * Z))).re)
  have hRe := Complex.continuous_re
  have hlin := (hRe.tendsto _).comp ((hr Z).sub (hs Z))
  have hleft := (hRe.tendsto _).comp (hr (Z * Z.adjoint))
  have hright := (hRe.tendsto _).comp (hs (Z.adjoint * Z))
  have hf : Tendsto f l (𝓝 (operatorTest ρ σ Z x)) :=
    (((hlin.const_mul 2).sub (hleft.const_mul x)).sub (hright.const_mul (1-x))).const_mul (1-x)
  have htop := (ENNReal.continuous_ofReal.tendsto _).comp hf
  rw [← htop.liminf_eq]
  refine Filter.liminf_le_liminf (Eventually.of_forall fun i => ENNReal.ofReal_le_ofReal ?_)
  have hL := read_pull_square (P i) (r i) Z.adjoint
  rw [pullAdjoint, ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint] at hL
  have hR := read_pull_square (P i) (s i) Z
  unfold f operatorTest
  have h₀ : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hL hx.1.le) _)
    (mul_le_mul_of_nonneg_left hR h₀)) h₀

end QG.Scalar.Laboratory.RelativeVariational
