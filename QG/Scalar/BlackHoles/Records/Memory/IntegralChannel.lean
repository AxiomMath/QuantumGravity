import QG.Scalar.BlackHoles.Records.Memory.Tensor
import QG.Witness.Processing
import Mathlib.MeasureTheory.Function.L2Space

/-! A probability average of finite-register isometries has a finite dilation. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel Recognition Witness

variable {X α β : Type} [MeasurableSpace X] [Fintype α] [Fintype β]

private def amplitude (J : X → Iso (Register α) (Register β)) (i : β)
    (v : (Register α).E) (x : X) : ℂ := ⟪ket i, J x v⟫_ℂ

private theorem amplitude_memLp (μ : Measure X) [IsFiniteMeasure μ]
    (J : X → Iso (Register α) (Register β))
    (hJ : ∀ v, Measurable (fun x => J x v)) (i : β) (v : (Register α).E) :
    MemLp (amplitude J i v) 2 μ := by
  refine MemLp.of_bound ?_ ‖v‖ (Filter.Eventually.of_forall fun x => ?_)
  · exact ((measurable_const : Measurable fun _ : X => ket i).inner (hJ v)).aestronglyMeasurable
  · exact (norm_inner_le_norm (ket i) (J x v)).trans_eq (by
      rw [(J x).norm_map, show ‖ket i‖ = 1 from (EuclideanSpace.basisFun β ℂ).norm_eq_one i,
        one_mul])

private def amplitudeLp (μ : Measure X) [IsFiniteMeasure μ]
    (J : X → Iso (Register α) (Register β))
    (hJ : ∀ v, Measurable (fun x => J x v)) (i : β) :
    (Register α).E →ₗ[ℂ] Lp ℂ 2 μ where
  toFun v := (amplitude_memLp μ J hJ i v).toLp _
  map_add' v w := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun x => by
      simp [amplitude]
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [(amplitude_memLp μ J hJ i (c • v)).coeFn_toLp,
      (amplitude_memLp μ J hJ i v).coeFn_toLp,
      Lp.coeFn_smul c ((amplitude_memLp μ J hJ i v).toLp _)] with x h₁ h₂ h₃
    simp [h₁, h₂, h₃, amplitude, smul_eq_mul]

private theorem amplitudeLp_ae (μ : Measure X) [IsFiniteMeasure μ]
    (J : X → Iso (Register α) (Register β))
    (hJ : ∀ v, Measurable (fun x => J x v)) (i : β) (v : (Register α).E) :
    (amplitudeLp μ J hJ i v : X → ℂ) =ᵐ[μ] amplitude J i v :=
  (amplitude_memLp μ J hJ i v).coeFn_toLp

private theorem register_expansion (v : (Register β).E) :
    ∑ i : β, ⟪ket i, v⟫_ℂ • ket i = v := by
  simpa only [ket, OrthonormalBasis.repr_apply_apply] using
    (EuclideanSpace.basisFun β ℂ).sum_repr v

private theorem register_entry_expansion (T : Op (Register β)) (v w : (Register β).E) :
    ⟪v, T w⟫_ℂ = ∑ i : β, ∑ j : β,
      ⟪ket i, T (ket j)⟫_ℂ * ⟪⟪ket i, v⟫_ℂ, ⟪ket j, w⟫_ℂ⟫_ℂ := by
  calc
    _ = ⟪∑ i : β, ⟪ket i, v⟫_ℂ • ket i, T (∑ j : β, ⟪ket j, w⟫_ℂ • ket j)⟫_ℂ := by
      rw [register_expansion, register_expansion]
    _ = _ := by
      simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        RCLike.inner_apply', Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The average of a measurable family of isometries is a channel, with the exact
Bochner integral law for every input matrix element and output observable. The
finite environment is the span of the scalar isometry coefficients in `L²(μ)`. -/
theorem integral_isometry_channel (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X → Iso (Register α) (Register β)) (hJ : ∀ v, Measurable (fun x => J x v)) :
    ∃ C : Channel (Register α) (Register β), ∀ (T : Op (Register β)) (v w : (Register α).E),
      ⟪v, C.pull T w⟫_ℂ = ∫ x, ⟪J x v, T (J x w)⟫_ℂ ∂μ := by
  let f := amplitudeLp μ J hJ
  let S : Submodule ℂ (Lp ℂ 2 μ) :=
    Submodule.span ℂ (Set.range fun p : β × α => f p.1 (ket p.2))
  let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hS (i : β) (v : (Register α).E) : f i v ∈ S := by
    have hsum : f i v = ∑ j : α, ⟪ket j, v⟫_ℂ • f i (ket j) := by
      simpa only [map_sum, map_smul] using congrArg (f i) (register_expansion v).symm
    rw [hsum]
    exact S.sum_mem fun j _ => S.smul_mem _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  let E : Hilbert := .mk S
  obtain ⟨Y, ⟨D⟩⟩ := hasSplit (Register β) E
  let g (i : β) : (Register α).E →ₗ[ℂ] E.E := (f i).codRestrict S (hS i)
  let V : (Register α).E →ₗ[ℂ] Y.E :=
    ∑ i : β, (pairWith (swapLegs D) (ket i)).toLinearMap.comp (g i)
  have hV (v : (Register α).E) : V v = ∑ i : β, D.pair (ket i) (g i v) := by
    simp only [V, LinearMap.sum_apply, LinearMap.comp_apply]
    rfl
  have hentry (T : Op (Register β)) (v w : (Register α).E) :
      ⟪V v, D.left.pull T (V w)⟫_ℂ = ∫ x, ⟪J x v, T (J x w)⟫_ℂ ∂μ := by
    have hae (i j : β) :
        (fun x => ⟪f i v x, f j w x⟫_ℂ) =ᵐ[μ]
          (fun x => ⟪amplitude J i v x, amplitude J j w x⟫_ℂ) := by
      filter_upwards [amplitudeLp_ae μ J hJ i v, amplitudeLp_ae μ J hJ j w] with x h₁ h₂
      simp only [f, h₁, h₂]
    have hint (i j : β) : Integrable (fun x => ⟪ket i, T (ket j)⟫_ℂ *
        ⟪amplitude J i v x, amplitude J j w x⟫_ℂ) μ :=
      ((L2.integrable_inner (𝕜 := ℂ) (f i v) (f j w)).congr (hae i j)).const_mul _
    calc
      _ = ∑ i : β, ∑ j : β, ⟪ket i, T (ket j)⟫_ℂ * ⟪g i v, g j w⟫_ℂ := by
        simp only [hV, map_sum, D.first, sum_inner, inner_sum, D.inner]
        exact Finset.sum_comm
      _ = ∑ i : β, ∑ j : β, ∫ x, ⟪ket i, T (ket j)⟫_ℂ *
          ⟪amplitude J i v x, amplitude J j w x⟫_ℂ ∂μ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        change _ * ⟪f i v, f j w⟫_ℂ = _
        rw [L2.inner_def, integral_congr_ae (hae i j), integral_const_mul]
      _ = _ := by
        have hexpand (x : X) : ⟪J x v, T (J x w)⟫_ℂ = ∑ i : β, ∑ j : β,
            ⟪ket i, T (ket j)⟫_ℂ * ⟪amplitude J i v x, amplitude J j w x⟫_ℂ :=
          register_entry_expansion T _ _
        simp_rw [hexpand]
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j)]
        exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hint i j).symm
  let W : Iso (Register α) Y := V.isometryOfInner fun v w => by
    have hvw := hentry (1 : Op (Register β)) v w
    simpa only [D.left.total, one_apply_eq_self, LinearIsometry.inner_map_map, integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using hvw
  exact ⟨process D.left W, fun T v w => by
    change ⟪v, sandwich W.toContinuousLinearMap (D.left.pull T) w⟫_ℂ = _
    rw [sandwichEntry]
    exact hentry T v w⟩

end QG.Scalar.Records
