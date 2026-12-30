import QG.Geometry.Hamiltonian.GradientL2

/-! The orthogonal L² splitting of a symmetric trace-free tensor. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Geometry
open ScalarModel

variable {u v : TensorL2}

theorem vectorGradient_mem (Y : Axis → Test) : vectorGradient Y ∈ gradientSpace :=
  subset_closure ⟨Y, rfl⟩

theorem longitudinalL2_pair (hs : ∀ i j, u (i,j) = u (j,i)) (ht : ∑ i, u (i,i) = 0)
    (G : TensorL2) : ⟪u, longitudinalL2 G⟫_ℝ = 2 * ⟪u, G⟫_ℝ := by
  have hswap : (∑ i, ∑ j, ⟪u (i,j), G (j,i)⟫_ℝ) = ∑ i, ∑ j, ⟪u (i,j), G (i,j)⟫_ℝ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs j i]
  have htrace : (∑ i, ∑ j, 2/3 * kr i j * ⟪u (i,j), ∑ k, G (k,k)⟫_ℝ) = 0 := by
    have he (i j : Axis) : 2/3 * kr i j * ⟪u (i,j), ∑ k, G (k,k)⟫_ℝ =
        if i = j then 2/3 * ⟪u (i,j), ∑ k, G (k,k)⟫_ℝ else 0 := by
      by_cases h : i = j <;> simp [kr, h]
    simp only [he, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, ← sum_inner,
      ht, inner_zero_left, mul_zero]
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, longitudinalL2_apply, inner_sub_right,
    inner_add_right, real_inner_smul_right, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hswap, htrace, sub_zero, two_mul]

theorem WeakTT.orthogonal (hu : WeakTT u) {G : TensorL2} (hG : G ∈ gradientSpace) :
    ⟪u, longitudinalL2 G⟫_ℝ = 0 := by
  rw [longitudinalL2_pair hu.symm hu.trace]
  suffices ⟪u, G⟫_ℝ = 0 by rw [this, mul_zero]
  have hc : IsClosed {g : TensorL2 | ⟪u, g⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  refine closure_minimal (s := Set.range vectorGradient) ?_ hc hG
  rintro _ ⟨Y, rfl⟩
  rw [Set.mem_ofPred_eq, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [vectorGradient_apply, hu.div, Finset.sum_const_zero]

theorem weakTT_of_orthogonal (hs : ∀ i j, u (i,j) = u (j,i)) (ht : ∑ i, u (i,i) = 0)
    (h : ∀ v ∈ longitudinalSpace, ⟪u, v⟫_ℝ = 0) : WeakTT u := by
  refine ⟨hs, ht, fun j f => ?_⟩
  let Y : Axis → Test := fun k => if j = k then f else 0
  have hm : longitudinalL2 (vectorGradient Y) ∈ longitudinalSpace :=
    ⟨⟨vectorGradient Y, vectorGradient_mem Y⟩, rfl⟩
  have hz := h _ hm
  rw [longitudinalL2_pair hs ht, mul_eq_zero, or_iff_right (by norm_num : (2:ℝ) ≠ 0),
    PiLp.inner_apply, Fintype.sum_prod_type] at hz
  simpa [vectorGradient_apply, Y, apply_ite] using hz

theorem projectTT_split (hv : WeakTT v) {G : TensorL2} (hG : G ∈ gradientSpace)
    (h : u = v + longitudinalL2 G) : spatialTT.starProjection u = v := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv (fun w hw => ?_)
  rw [h, add_sub_cancel_left, real_inner_comm]
  exact WeakTT.orthogonal hw hG

/-- Exactly one homogeneous H¹ gradient supplies the longitudinal summand. -/
theorem spatial_split (hs : ∀ i j, u (i,j) = u (j,i)) (ht : ∑ i, u (i,i) = 0) :
    ∃! G : gradientSpace,
      u = spatialTT.starProjection u + longitudinalL2 G.val := by
  let v := u - longitudinalSpace.starProjection u
  obtain ⟨G, hG⟩ := longitudinalSpace.starProjection_apply_mem u
  change longitudinalL2 G.val = longitudinalSpace.starProjection u at hG
  have hv : WeakTT v := by
    apply weakTT_of_orthogonal
    · intro i j
      simp only [v, ← hG, PiLp.sub_apply, hs i j, longitudinalL2_symm _ i j]
    · simp only [v, ← hG, PiLp.sub_apply, Finset.sum_sub_distrib, ht,
        longitudinalL2_trace, sub_zero]
    · exact longitudinalSpace.starProjection_inner_eq_zero u
  have he : u = v + longitudinalL2 G.val := by rw [hG]; exact (sub_add_cancel _ _).symm
  have hu : u = spatialTT.starProjection u + longitudinalL2 G.val := by
    rw [projectTT_split hv G.property he]
    exact he
  refine ⟨G, hu, fun H hH => ?_⟩
  have heq : longitudinalL2 H.val = longitudinalL2 G.val := add_left_cancel (hH.symm.trans hu)
  have hn := gradient_bound (gradientSpace.sub_mem H.property G.property)
  rw [map_sub, heq, sub_self, norm_zero] at hn
  exact Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp hn))

end QG.Geometry
