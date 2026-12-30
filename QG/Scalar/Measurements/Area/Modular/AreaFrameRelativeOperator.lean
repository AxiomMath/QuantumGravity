import QG.Scalar.Measurements.NullFaces.Operators.FaceRelativeFiniteRank
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedDiagonalization

/-! Bounded variational tests on arbitrary canonical state carriers. -/

set_option maxHeartbeats 1800000

noncomputable section

open Filter InnerProductSpace MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory.RelativeVariational

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records
open private coefficient_bound from QG.Scalar.Measurements.NullFaces.Operators.FaceRelativeOperator

variable {H : Hilbert} {r s : State H}

private theorem strong_comp_apply {ι : Type*} {l : Filter ι}
    {A B : ι → Op H} {T V : Op H} {C : ℝ}
    (hA : ∀ u, Tendsto (fun i => A i u) l (𝓝 (T u)))
    (hB : ∀ u, Tendsto (fun i => B i u) l (𝓝 (V u)))
    (hBound : ∀ i, ‖A i‖ ≤ C) (u : H.E) :
    Tendsto (fun i => A i (B i u)) l (𝓝 (T (V u))) := by
  have herror : Tendsto (fun i => A i (B i u - V u)) l (𝓝 0) := by
    have hle (i : ι) : ‖A i (B i u - V u)‖ ≤ C * ‖B i u - V u‖ :=
      (A i).le_of_opNorm_le (hBound i) _
    refine squeeze_zero_norm hle ?_
    simpa only [sub_self, norm_zero, mul_zero] using
      ((hB u).sub (tendsto_const_nhds (x := V u))).norm.const_mul C
  simpa only [map_sub, sub_add_cancel, zero_add] using herror.add (hA (V u))

private theorem strong_read {ι : Type*} {l : Filter ι}
    {A : ι → Op H} {T : Op H} {C : ℝ} (ρ : State H)
    (hA : ∀ u, Tendsto (fun i => A i u) l (𝓝 (T u)))
    (hBound : ∀ i, ‖A i‖ ≤ C) :
    Tendsto (fun i => ρ.read (A i)) l (𝓝 (ρ.read T)) := by
  simp only [← (readSum ρ _).tsum_eq]
  exact tendsto_tsum_of_dominated_convergence (ρ.trace_one.summable.mul_left C)
    (fun j => tendsto_const_nhds.inner (𝕜 := ℂ) (hA (ρ.vec j)))
    (.of_forall fun i j => diagonalBound (hBound i) (ρ.vec j))

private theorem truncate_adjoint {ι : Type} (b : HilbertBasis ι ℂ H.E) (I : Finset ι) :
    (truncate b I).adjoint = truncate b I := by
  simp only [truncate, map_sum, adjoint_rankOne]

private theorem finiteRank_matrix_compression (F : FullFrame r) (G : FullFrame s)
    (I : Finset F.index) (J : Finset G.index) (Z : Op H) :
    finiteRankTest F G I J (fun i j => ⟪F.basis i,Z (G.basis j)⟫_ℂ) =
      truncate F.basis I * Z * truncate G.basis J := by
  ext u
  simp only [finiteRankTest, sum_apply, smul_apply, outer, rankOne_apply,
    mul_apply_eq_comp, truncateApply, map_sum, map_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]

private theorem operatorTest_compression_limit (F : FullFrame r) (G : FullFrame s)
    (Z : Op H) (x : ℝ) :
    Tendsto (fun p : Finset F.index × Finset G.index => operatorTest r s
      (finiteRankTest F G p.1 p.2 (fun i j => ⟪F.basis i,Z (G.basis j)⟫_ℂ)) x)
      atTop (𝓝 (operatorTest r s Z x)) := by
  have hf {a b : Type} :
      Tendsto (Prod.fst : Finset a × Finset b → Finset a) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hg {a b : Type} :
      Tendsto (Prod.snd : Finset a × Finset b → Finset b) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hcompress {a b : Type} (U : Op H)
      (e : HilbertBasis a ℂ H.E) (f : HilbertBasis b ℂ H.E) :
      (∀ p : Finset a × Finset b, ‖truncate e p.1 * U * truncate f p.2‖ ≤ ‖U‖) ∧
      ∀ u, Tendsto (fun p : Finset a × Finset b => (truncate e p.1 * U * truncate f p.2) u)
        atTop (𝓝 (U u)) := by
    refine ⟨fun p => ?_, fun u => ?_⟩
    · exact (norm_mul_le _ _).trans <| mul_le_of_le_one_right (norm_nonneg _)
        (truncateBound f p.2) |>.trans <|
        (norm_mul_le _ _).trans <| mul_le_of_le_one_left (norm_nonneg _) (truncateBound e p.1)
    · have h := strong_comp_apply
        (A := fun p : Finset a × Finset b => truncate e p.1)
        (B := fun p : Finset a × Finset b => U * truncate f p.2)
        (T := (1 : Op H)) (V := U) (C := 1)
        (fun v => (truncateStrong e v).comp hf)
        (fun v => (U.continuous.tendsto _).comp ((truncateStrong f v).comp hg))
        (fun p => truncateBound e p.1) u
      simpa only [mul_assoc, mul_apply_eq_comp, one_apply_eq_self] using h
  let W (p : Finset F.index × Finset G.index) := truncate F.basis p.1 * Z * truncate G.basis p.2
  have hW : ∀ u, Tendsto (fun p => W p u) atTop (𝓝 (Z u)) := (hcompress Z F.basis G.basis).2
  have hb : ∀ p, ‖W p‖ ≤ ‖Z‖ := (hcompress Z F.basis G.basis).1
  have hadj (p : Finset F.index × Finset G.index) :
      (W p).adjoint = truncate G.basis p.2 * Z.adjoint * truncate F.basis p.1 := by
    change star (truncate F.basis p.1 * Z * truncate G.basis p.2) = _
    simp only [star_mul, ContinuousLinearMap.star_eq_adjoint, truncate_adjoint, mul_assoc]
  have hWadj (u : H.E) :
      Tendsto (fun p => (W p).adjoint u) atTop (𝓝 (Z.adjoint u)) := by
    simp only [hadj]
    have hswap : Tendsto (fun p : Finset F.index × Finset G.index => (p.2, p.1))
        atTop atTop := by
      simpa only [prod_atTop_atTop_eq] using
        (hg (a := F.index) (b := G.index)).prodMk (hf (a := F.index) (b := G.index))
    have ht := ((hcompress Z.adjoint G.basis F.basis).2 u).comp hswap
    exact ht
  have hba (p) : ‖(W p).adjoint‖ ≤ ‖Z‖ := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hb p
  have hright := strong_read
    (A := fun p => (W p).adjoint * W p) (T := Z.adjoint * Z) (C := ‖Z‖ * ‖Z‖) s
    (fun u => strong_comp_apply (A := fun p => (W p).adjoint) (B := W)
      (T := Z.adjoint) (V := Z) hWadj hW hba u)
    (fun p => (norm_mul_le (W p).adjoint (W p)).trans
      (mul_le_mul (hba p) (hb p) (norm_nonneg _) (norm_nonneg _)))
  have hleft := strong_read
    (A := fun p => W p * (W p).adjoint) (T := Z * Z.adjoint) (C := ‖Z‖ * ‖Z‖) r
    (fun u => strong_comp_apply (A := W) (B := fun p => (W p).adjoint)
      (T := Z) (V := Z.adjoint) hW hWadj hb u)
    (fun p => (norm_mul_le (W p) (W p).adjoint).trans
      (mul_le_mul (hb p) (hba p) (norm_nonneg _) (norm_nonneg _)))
  have hlin := (Complex.continuous_re.tendsto _).comp ((strong_read r hW hb).sub (strong_read s hW hb))
  have hL := (Complex.continuous_re.tendsto _).comp hleft
  have hR := (Complex.continuous_re.tendsto _).comp hright
  simp only [finiteRank_matrix_compression, operatorTest]
  exact (((hlin.const_mul 2).sub (hL.const_mul x)).sub (hR.const_mul (1 - x))).const_mul (1 - x)

private def spectralIntegrand (F : FullFrame r) (G : FullFrame s)
    (k : F.index × G.index) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (overlap F G k.1 k.2) *
    ENNReal.ofReal (scalarKernel (F.weight k.1) (G.weight k.2) x)

private theorem operatorTest_le_spectralIntegrand (F : FullFrame r) (G : FullFrame s)
    (Z : Op H) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (operatorTest r s Z x) ≤ ∑' k, spectralIntegrand F G k x := by
  apply le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp
    (operatorTest_compression_limit F G Z x))
  intro p
  let z (i : F.index) (j : G.index) := ⟪F.basis i,Z (G.basis j)⟫_ℂ
  have hNon (i : F.index) (j : G.index) :
      0 ≤ overlap F G i j * scalarKernel (F.weight i) (G.weight j) x :=
    mul_nonneg (overlap_nonneg F G i j)
      (scalarKernel_nonneg (F.weight_nonneg i) (G.weight_nonneg j) ⟨hx.1.le,hx.2.le⟩)
  change ENNReal.ofReal (operatorTest r s (finiteRankTest F G p.1 p.2 z) x) ≤ _
  simp only [finiteRank_eq_quadratic F G, testValue, add_zero]
  calc
    _ ≤ ENNReal.ofReal (∑ i ∈ p.1, ∑ j ∈ p.2,
          overlap F G i j * scalarKernel (F.weight i) (G.weight j) x) :=
      ENNReal.ofReal_le_ofReal
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => coefficient_bound F G i j _ hx)
    _ = ∑ k ∈ p.1.product p.2, spectralIntegrand F G k x := by
      refine Eq.trans ?_ (Finset.sum_product (s := p.1) (t := p.2)
        (f := fun k => spectralIntegrand F G k x)).symm
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hNon i j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hNon i j)]
      exact Finset.sum_congr rfl fun j _ => ENNReal.ofReal_mul (overlap_nonneg F G i j)
    _ ≤ _ := ENNReal.sum_le_tsum _

private theorem integral_spectralIntegrand (F : FullFrame r) (G : FullFrame s) :
    (∫⁻ x in Ioo (0 : ℝ) 1, ∑' k, spectralIntegrand F G k x) = diagonalRelative r s := by
  let a (k : F.index × G.index) := ENNReal.ofReal (overlap F G k.1 k.2 * F.weight k.1)
  let b (k : F.index × G.index) := ENNReal.ofReal (overlap F G k.1 k.2 * G.weight k.2)
  let S := a.support ∪ b.support
  have hS : S.Countable :=
    (Summable.countable_support_ennreal ((overlap_weight_sum_left F G).trans_ne ENNReal.one_ne_top)).union
    (Summable.countable_support_ennreal ((overlap_weight_sum_right F G).trans_ne ENNReal.one_ne_top))
  let := hS.to_subtype
  let e : S ↪ F.index × G.index := ⟨Subtype.val, Subtype.val_injective⟩
  have hz (k : F.index × G.index) (hk : k ∉ range e) (x : ℝ) :
      spectralIntegrand F G k x = 0 := by
    have hkS : k ∉ S := fun h => hk ⟨⟨k,h⟩,rfl⟩
    have ha : a k = 0 := by
      by_contra hh
      exact hkS (Or.inl hh)
    have hb : b k = 0 := by
      by_contra hh
      exact hkS (Or.inr hh)
    by_cases hc : overlap F G k.1 k.2 = 0
    · simp [spectralIntegrand, hc]
    · have hp : F.weight k.1 = 0 := by
        have hnon := mul_nonneg (overlap_nonneg F G k.1 k.2) (F.weight_nonneg k.1)
        have h := le_antisymm (ENNReal.ofReal_eq_zero.mp ha) hnon
        exact (mul_eq_zero.mp h).resolve_left hc
      have hq : G.weight k.2 = 0 := by
        have hnon := mul_nonneg (overlap_nonneg F G k.1 k.2) (G.weight_nonneg k.2)
        have h := le_antisymm (ENNReal.ofReal_eq_zero.mp hb) hnon
        exact (mul_eq_zero.mp h).resolve_left hc
      simp [spectralIntegrand, scalarKernel, hp, hq]
  have hm (k : F.index × G.index) : Measurable (spectralIntegrand F G k) := by
    unfold spectralIntegrand scalarKernel denominator
    fun_prop
  simp_rw [tsum_ennreal_embedding e _ (fun k hk => hz k hk _)]
  rw [lintegral_tsum fun k : S => (hm (e k)).aemeasurable]
  rw [← tsum_ennreal_embedding e
    (fun k => ∫⁻ x in Ioo (0 : ℝ) 1, spectralIntegrand F G k x)
    (fun k hk => by simp only [hz k hk, lintegral_zero])]
  rw [diagonalRelative_complete F G]
  apply tsum_congr
  intro k
  unfold spectralIntegrand spectralTerm
  rw [lintegral_const_mul _ (by unfold scalarKernel denominator; fun_prop)]
  exact congrArg (ENNReal.ofReal (overlap F G k.1 k.2) * ·)
    (scalar_integral (F.weight_nonneg k.1) (G.weight_nonneg k.2))

/-- The integrated bounded test is bounded by canonical relative entropy
also on infinite-dimensional type-I frame factors. -/
theorem operator_integral_le_relative (ρ σ : State H) (Z : ℝ → Op H) :
    (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (operatorTest ρ σ (Z x) x)) ≤ relative ρ σ := by
  obtain ⟨a,ha⟩ := oneDateState_diagonalizes ρ
  obtain ⟨b,hb⟩ := oneDateState_diagonalizes σ
  let F := canonicalFrame (⟨a,ha⟩ : {a // Diagonalizes ρ a})
  let G := canonicalFrame (⟨b,hb⟩ : {b // Diagonalizes σ b})
  have hread (B : Op H) (x : ℝ) : operatorTest ρ σ B x = operatorTest a b B x := by
    unfold operatorTest
    rw [ha.1 B, hb.1 B, ha.1 (B * B.adjoint), hb.1 (B.adjoint * B)]
  simp only [hread]
  calc
    _ ≤ ∫⁻ x in Ioo (0 : ℝ) 1, ∑' k, spectralIntegrand F G k x :=
      lintegral_mono_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun x hx =>
        operatorTest_le_spectralIntegrand F G (Z x) hx)
    _ = diagonalRelative a b := integral_spectralIntegrand F G
    _ ≤ _ := le_iSup_of_le (⟨a,ha⟩ : {a // Diagonalizes ρ a})
      (le_iSup (fun y : {b // Diagonalizes σ b} => diagonalRelative a y.val) ⟨b,hb⟩)

end QG.Scalar.Laboratory.RelativeVariational
