import QG.Approximation.Symbols.Changes
import QG.Canonical.PartialSection
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! Directional limits for scalar-smooth sections in the full Schwartz topology. -/

noncomputable section

open Filter NormedSpace Set Topology
open scoped ContDiff

namespace QG.Scalar.Integration
open ScalarModel Canonical.Section

private theorem test_complete : CompleteSpace Test := by
  have : ∀ i : ℕ × ℕ, IsUniformAddGroup C(OnePoint Space3, Space3 [×i.2]→L[ℝ] ℝ) := by
    intro i
    have : IsUniformAddGroup (BoundedContinuousFunction (OnePoint Space3)
        (Space3 [×i.2]→L[ℝ] ℝ)) :=
      BoundedContinuousFunction.instSeminormedAddCommGroup.to_isUniformAddGroup
    exact IsUniformInducing.isUniformAddGroup (ContinuousMap.addEquivBoundedOfCompact _ _)
      (ContinuousMap.isUniformInducing_equivBoundedOfCompact _ _)
  have : IsUniformAddGroup (Approximation.JetSpace Space3 ℝ) := Pi.instIsUniformAddGroup
  have : ∀ i : ℕ × ℕ, CompleteSpace C(OnePoint Space3, Space3 [×i.2]→L[ℝ] ℝ) := by
    intro i
    exact ((ContinuousMap.isUniformInducing_equivBoundedOfCompact (OnePoint Space3)
      (Space3 [×i.2]→L[ℝ] ℝ)).completeSpace_congr
      (ContinuousMap.equivBoundedOfCompact _ _).surjective).mpr inferInstance
  have : CompleteSpace (Approximation.JetSpace Space3 ℝ) := Pi.complete _
  let jets : Test →+ Approximation.JetSpace Space3 ℝ :=
    { toFun := Approximation.weightedDerivative
      map_zero' := by
        funext i
        apply ContinuousMap.ext
        intro x
        cases x using OnePoint.rec
        · rfl
        · simp [Approximation.weightedDerivative]
      map_add' := by
        intro f g
        funext i
        apply ContinuousMap.ext
        intro x
        cases x using OnePoint.rec with
        | infty =>
          change (0 : Space3 [×i.2]→L[ℝ] ℝ) = 0 + 0
          rw [add_zero]
        | coe x =>
          change ‖x‖ ^ i.1 • iteratedFDeriv ℝ i.2 (⇑f + ⇑g) x =
              ‖x‖ ^ i.1 • iteratedFDeriv ℝ i.2 f x +
                ‖x‖ ^ i.1 • iteratedFDeriv ℝ i.2 g x
          rw [iteratedFDeriv_add (f.smooth i.2) (g.smooth i.2), Pi.add_apply, smul_add] }
  exact (AddMonoidHom.isUniformInducing_of_isInducing (f := jets)
    Approximation.weightedDerivative_inducing).completeSpace
      Approximation.weightedDerivative_closed.isClosed_range.isComplete

private theorem label_complete : CompleteSpace Label := by
  let : CompleteSpace Test := test_complete
  let : CompleteSpace TT := Approximation.transverse_closed.isComplete.completeSpace_coe
  infer_instance

private theorem scalar_secants {O : Set ℝ} {g : ℝ → ℝ} (hO : IsOpen O)
    (hg : ContDiffOn ℝ 2 g O) {r : ℝ} (hr : 0 < r) (hI : Icc (-r) r ⊆ O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (-r) r, ∀ t ∈ Icc (-r) r, s ≠ 0 → t ≠ 0 →
      ‖s⁻¹ * (g s - g 0) - t⁻¹ * (g t - g 0)‖ ≤ C * (‖s‖ + ‖t‖) := by
  have hg' : ContDiffOn ℝ 1 (deriv g) O := hg.deriv_of_isOpen hO (by norm_num)
  let C := sSup ((fun x => ‖deriv (deriv g) x‖) '' Icc (-r) r)
  have hC (u : ℝ) (hu : u ∈ Icc (-r) r) : ‖deriv (deriv g) u‖ ≤ C :=
    ((hg'.continuousOn_deriv_of_isOpen hO le_rfl).norm.mono hI).le_sSup_image_Icc hu
  have hzero : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 hzero)
  have hderiv (u : ℝ) (hu : u ∈ Icc (-r) r) :
      ‖deriv g u - deriv g 0‖ ≤ C * ‖u‖ := by
    simpa only [sub_zero] using
      (convex_Icc (-r) r).norm_image_sub_le_of_norm_deriv_le
        (fun x hx => (hg'.differentiableOn one_ne_zero x (hI hx)).differentiableAt
          (hO.mem_nhds (hI hx))) hC hzero hu
  have hsec (t : ℝ) (ht : t ∈ Icc (-r) r) (ht0 : t ≠ 0) :
      ‖t⁻¹ * (g t - g 0) - deriv g 0‖ ≤ C * ‖t‖ := by
    let k := fun u : ℝ => g u - u * deriv g 0
    have hsub : uIcc 0 t ⊆ Icc (-r) r := uIcc_subset_Icc hzero ht
    have hk (u : ℝ) (hu : u ∈ uIcc 0 t) :
        HasDerivWithinAt k (deriv g u - deriv g 0) (uIcc 0 t) u := by
      have hd : DifferentiableAt ℝ g u :=
        (hg.differentiableOn (by norm_num) u (hI (hsub hu))).differentiableAt
          (hO.mem_nhds (hI (hsub hu)))
      simpa only [k, Pi.sub_def, id_eq, mul_one, one_mul] using
        (hd.hasDerivAt.sub ((hasDerivAt_id u).mul_const (deriv g 0))).hasDerivWithinAt
    have hrem : ‖k t - k 0‖ ≤ C * ‖t‖ * ‖t‖ := by
      simpa only [sub_zero] using
        (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hk
          (fun u hu => (hderiv u (hsub hu)).trans (mul_le_mul_of_nonneg_left
            (by simpa only [Real.norm_eq_abs, sub_zero] using abs_sub_left_of_mem_uIcc hu)
            hC0)) left_mem_uIcc right_mem_uIcc
    have he : t⁻¹ * (g t - g 0) - deriv g 0 = t⁻¹ * (k t - k 0) := by
      dsimp [k]
      field_simp
      ring
    rw [he, norm_mul, norm_inv]
    calc
      ‖t‖⁻¹ * ‖k t - k 0‖ ≤ ‖t‖⁻¹ * (C * ‖t‖ * ‖t‖) :=
        mul_le_mul_of_nonneg_left hrem (by positivity)
      _ = C * ‖t‖ := by field_simp
  refine ⟨C, hC0, fun s hs t ht hs0 ht0 => ?_⟩
  calc
    ‖s⁻¹ * (g s - g 0) - t⁻¹ * (g t - g 0)‖ ≤
        ‖s⁻¹ * (g s - g 0) - deriv g 0‖ + ‖t⁻¹ * (g t - g 0) - deriv g 0‖ :=
      by simpa only [norm_sub_rev (deriv g 0)] using
        norm_sub_le_norm_sub_add_norm_sub (s⁻¹ * (g s - g 0)) (deriv g 0) (t⁻¹ * (g t - g 0))
    _ ≤ C * ‖s‖ + C * ‖t‖ := add_le_add (hsec s hs hs0) (hsec t ht ht0)
    _ = C * (‖s‖ + ‖t‖) := by ring

/-- A seminorm is uniformly bounded on any family that is
pointwise bounded on the linear functionals dominated by that seminorm. -/
private theorem seminorm_bounded {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (v : ι → E)
    (h : ∀ l : E →ₗ[ℝ] ℝ, (∃ M : ℝ, ∀ x, ‖l x‖ ≤ M * p x) →
      ∃ C : ℝ, ∀ i, ‖l (v i)‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, p (v i) ≤ C := by
  let : SeminormedAddCommGroup E := p.toSeminormedAddCommGroup
  let : NormedSpace ℝ E := ⟨fun a b => (map_smul_eq_mul p a b).le⟩
  let g := fun i => inclusionInDoubleDual ℝ E (v i)
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) fun l =>
    h l.toLinearMap ⟨‖l‖, fun x => l.le_opNorm x⟩
  refine ⟨max C 0, le_max_right _ _, fun i => ?_⟩
  change ‖v i‖ ≤ max C 0
  rw [← (inclusionInDoubleDualLi (E := E) ℝ).norm_map]
  exact (hC i).trans (le_max_left _ _)

private theorem continuous_of_seminorm_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {p : Seminorm ℝ E} (hp : Continuous p)
    (l : E →ₗ[ℝ] ℝ) {M : ℝ} (h : ∀ x, ‖l x‖ ≤ M * p x) : Continuous l := by
  apply continuous_of_continuousAt_zero l
  rw [ContinuousAt, map_zero]
  apply squeeze_zero_norm' (Eventually.of_forall h)
  simpa only [map_zero, mul_zero] using (hp.tendsto 0).const_mul M

private theorem scalar_line_smooth {U : Set Label} {f : Label → Label}
    (h : Transport.smoothSection U f) (z w : Label) (l : Label →L[ℝ] ℝ) :
    ContDiffOn ℝ 2 (fun t : ℝ => l (f (z + t • w))) ((fun t : ℝ => z + t • w) ⁻¹' U) := by
  have hd := h.2 l 1 z (fun _ => w) 2
  let line := fun t : ℝ => fun _ : Fin 1 => t
  have hc : ContDiff ℝ 2 line := contDiff_pi.mpr fun _ => contDiff_id
  simpa only [Function.comp_def, line, Fin.sum_univ_one, Nat.cast_ofNat] using
    hd.comp hc.contDiffOn (fun _ ht => by simpa only [mem_preimage, Fin.sum_univ_one, line] using ht)

/-- Scalar smoothness on finite affine planes gives an actual directional limit
in the product Schwartz topology of the label space. -/
theorem directional_of_smoothSection {U : Set Label} {f : Label → Label}
    (h : Transport.smoothSection U f) {z : Label} (hz : z ∈ U) (w : Label) :
    ∃ v : Label, Directional f z w v := by
  let : CompleteSpace Label := label_complete
  let : IsUniformAddGroup TT := IsUniformInducing.isUniformAddGroup
    transverseTraceless.subtype isUniformEmbedding_subtype_val.isUniformInducing
  let O := (fun t : ℝ => z + t • w) ⁻¹' U
  have hO : IsOpen O := h.1.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : 0 ∈ O := by simpa [O] using hz
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds h0)
  let r := a / 2
  have hr : 0 < r := half_pos ha
  have hI : Icc (-r) r ⊆ O := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr ht).trans_lt (half_lt_self ha)
  let d := fun t : ℝ => t⁻¹ • (f (z + t • w) - f z)
  let I := {t : ℝ // t ∈ Icc (-r) r ∧ t ≠ 0}
  let aDiff := fun i : I × I => ‖(i.1 : ℝ)‖ + ‖(i.2 : ℝ)‖
  let v := fun i : I × I => (aDiff i)⁻¹ • (d i.1 - d i.2)
  have hpos (i : I × I) : 0 < aDiff i :=
    add_pos_of_pos_of_nonneg (norm_pos_iff.mpr i.1.property.2) (norm_nonneg _)
  have hbound (p : Seminorm ℝ Label) (hp : Continuous p) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i : I × I, p (d i.1 - d i.2) ≤ C * aDiff i := by
    obtain ⟨C, hC0, hC⟩ := seminorm_bounded p v (by
      intro l hl
      obtain ⟨M, hM⟩ := hl
      let L : Label →L[ℝ] ℝ := ⟨l, continuous_of_seminorm_bound hp l hM⟩
      obtain ⟨B, _, hB⟩ := scalar_secants hO (scalar_line_smooth h z w L) hr hI
      refine ⟨B, fun i => ?_⟩
      have he := hB i.1 i.1.property.1 i.2 i.2.property.1 i.1.property.2 i.2.property.2
      simp only [zero_smul, add_zero] at he
      change ‖l (v i)‖ ≤ B
      simp only [v, d, map_smul, map_sub, smul_eq_mul, norm_mul, norm_inv]
      rw [Real.norm_of_nonneg (hpos i).le, ← div_eq_inv_mul, div_le_iff₀ (hpos i)]
      exact he)
    refine ⟨C, hC0, fun i => ?_⟩
    have he : aDiff i • v i = d i.1 - d i.2 := by
      rw [show v i = (aDiff i)⁻¹ • (d i.1 - d i.2) from rfl,
        smul_smul, mul_inv_cancel₀ (hpos i).ne', one_smul]
    rw [← he, map_smul_eq_mul, Real.norm_of_nonneg (hpos i).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC i) (hpos i).le
  apply cauchy_map_iff_exists_tendsto.mp
  apply cauchy_map_iff'.mpr
  rw [uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
  change Tendsto (fun i : ℝ × ℝ => d i.2 - d i.1) ((𝓝[≠] 0) ×ˢ (𝓝[≠] 0)) (𝓝 0)
  apply ((PolynormableSpace.withSeminorms ℝ Label).tendsto_nhds _ _).mpr
  intro ⟨p, hp⟩ ε hε
  obtain ⟨C, hC, hCp⟩ := hbound p hp
  let δ := min r (ε / (2 * (C + 1)))
  have hδ : 0 < δ := lt_min hr (div_pos hε (by positivity))
  have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t‖ < δ ∧ t ≠ 0 := by
    have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t‖ < δ := by
      apply mem_nhdsWithin_of_mem_nhds
      simpa [Metric.ball, Real.dist_eq, Real.norm_eq_abs] using Metric.ball_mem_nhds (0 : ℝ) hδ
    exact hsmall.and self_mem_nhdsWithin
  filter_upwards [Filter.prod_mem_prod hnear hnear] with i hi
  obtain ⟨⟨ha, ha0⟩, hb, hb0⟩ := hi
  have intoI (t : ℝ) (ht : ‖t‖ < δ) : t ∈ Icc (-r) r :=
    abs_le.mp ((Real.norm_eq_abs t ▸ ht.le).trans (min_le_left _ _))
  let j : I × I := (⟨i.2, intoI _ hb, hb0⟩, ⟨i.1, intoI _ ha, ha0⟩)
  change p (d i.2 - d i.1 - 0) < ε
  rw [sub_zero]
  apply (hCp j).trans_lt
  change C * (‖i.2‖ + ‖i.1‖) < ε
  calc
    C * (‖i.2‖ + ‖i.1‖) ≤ (C + 1) * (‖i.2‖ + ‖i.1‖) := by gcongr; linarith
    _ < (C + 1) * (2 * (ε / (2 * (C + 1)))) := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      have hδ' : δ ≤ ε / (2 * (C + 1)) := min_le_right _ _
      linarith
    _ = ε := by field_simp

/-- The inverse of every overlap has a directional limit at every target point. -/
theorem inverseDirectional_of_overlap {A : SectionChange} (h : Transport.overlap A)
    {y : Label} (hy : y ∈ A.target) (w : Label) :
    ∃ v : Label, Directional A.chart.symm y w v :=
  directional_of_smoothSection h.2.1 hy w

end QG.Scalar.Integration
