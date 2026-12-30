import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularCubic

/-! Axial cancellation of the scalar-scalar-transverse-traceless row. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson

set_option maxHeartbeats 800000

private def screenPair (T : Fibre) (u v : Space3) : ℂ :=
  ∑ i : Axis, ∑ j : Axis, T (tt i j) * ((u i * v j : ℝ) : ℂ)

private theorem screenPair_symmetric {p : Space3} {T : Fibre} (hT : Screen p T)
    (u v : Space3) : screenPair T u v = screenPair T v u := by
  unfold screenPair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hT.1 j i, mul_comm (u j) (v i)]

private theorem screenPair_transverse {p : Space3} {T : Fibre} (hT : Screen p T)
    (u : Space3) : screenPair T p u = 0 := by
  unfold screenPair
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  calc
    _ = ∑ i, ((p i : ℂ) * T (tt i j)) * (u j : ℂ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Complex.ofReal_mul]
      ring
    _ = 0 := by rw [← Finset.sum_mul, hT.2.2, zero_mul]

private theorem orthonormalBasis_product_sum (b : OrthonormalBasis Axis ℝ Space3) (i j : Axis) :
    ∑ l : Axis, b l i * b l j = if i = j then 1 else 0 := by
  let e := EuclideanSpace.basisFun Axis ℝ
  have h (i : Axis) (x : Space3) : ⟪e i, x⟫_ℝ = x i := by
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    simp
  calc
    _ = ∑ l, ⟪e i, b l⟫_ℝ * ⟪b l, e j⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro l _
      rw [h, (real_inner_comm (e j) (b l)).trans (h j (b l))]
    _ = ⟪e i, e j⟫_ℝ := b.sum_inner_mul_inner _ _
    _ = _ := (orthonormal_iff_ite.mp e.orthonormal) i j

private theorem screenPair_trace {p : Space3} {T : Fibre} (hT : Screen p T)
    (b : OrthonormalBasis Axis ℝ Space3) : ∑ l, screenPair T (b l) (b l) = 0 := by
  unfold screenPair
  calc
    _ = ∑ i, ∑ j, T (tt i j) * ((∑ l, b l i * b l j : ℝ) : ℂ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp_rw [Complex.ofReal_sum, Finset.mul_sum]
    _ = ∑ i, T (tt i i) := by
      simp_rw [orthonormalBasis_product_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [apply_ite Complex.ofReal, mul_ite, eq_comm (a := i)]
    _ = _ := hT.2.1

private theorem screenPair_repr (b : OrthonormalBasis Axis ℝ Space3) (T : Fibre)
    (u v : Space3) :
    screenPair T u v = ∑ i, ∑ j, screenPair T (b i) (b j) *
      (((b.repr u).ofLp i * (b.repr v).ofLp j : ℝ) : ℂ) := by
  let a := (b.repr u).ofLp
  let d := (b.repr v).ofLp
  have hu (l : Axis) : u l = ∑ i, a i * b i l := by
    simpa [a, sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrArg (fun v : Space3 => v l) (b.sum_repr u).symm
  have hv (l : Axis) : v l = ∑ j, d j * b j l := by
    simpa [d, sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrArg (fun v : Space3 => v l) (b.sum_repr v).symm
  let F (l k i j : Axis) : ℂ := T (tt l k) * ((a i * b i l : ℝ) : ℂ) *
    ((d j * b j k : ℝ) : ℂ)
  calc
    screenPair T u v = ∑ l, ∑ k, ∑ i, ∑ j, F l k i j := by
      unfold screenPair
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      rw [hu, hv, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact (mul_assoc _ _ _).symm
    _ = ∑ l, ∑ i, ∑ k, ∑ j, F l k i j := by
      exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ i, ∑ l, ∑ k, ∑ j, F l k i j := Finset.sum_comm
    _ = ∑ i, ∑ l, ∑ j, ∑ k, F l k i j := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ l, ∑ k, F l k i j := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      unfold screenPair
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      simp only [F, a, d, Complex.ofReal_mul]
      ring

private theorem exists_orthonormalBasis_axis {p : Space3} (hp : p ≠ 0) :
    ∃ b : OrthonormalBasis Axis ℝ Space3, b 0 = ‖p‖⁻¹ • p := by
  let n := ‖p‖⁻¹ • p
  have hn : ‖n‖ = 1 := by
    simp [n, norm_smul, inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hp)]
  have h : Orthonormal ℝ (({0} : Set Axis).domRestrict (fun _ => n)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (i.2.trans j.2.symm)
    subst j
    simp [Set.domRestrict, hn]
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Axis))
  exact ⟨b, hb 0 rfl⟩

private def axialQuarter : Space3 ≃ₗᵢ[ℝ] Space3 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Axis) 2)).trans
    (LinearIsometryEquiv.piLpCongrRight 2 fun i : Axis =>
      if i = 1 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

private theorem axialQuarter_apply (x : Space3) :
    (axialQuarter x).ofLp = ![x 0, -x 2, x 1] := by
  funext i
  simp only [axialQuarter, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.piLpCongrRight_apply, LinearIsometryEquiv.piLpCongrLeft_apply,
    WithLp.ofLp_toLp, Equiv.piCongrLeft',
    Equiv.symm_swap]
  fin_cases i
  · change (if (0 : Axis) = 1 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) _ = x 0
    simp [Equiv.swap_apply_of_ne_of_ne (show (0 : Axis) ≠ 1 by decide)
      (show (0 : Axis) ≠ 2 by decide)]
  · change (if (1 : Axis) = 1 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) _ = -x 2
    simp
  · change (if (2 : Axis) = 1 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) _ = x 1
    simp

private theorem screenPair_axialQuarter {p : Space3} (hp : p ≠ 0) {T : Fibre}
    (hT : Screen p T) :
    ∃ U : Space3 ≃ₗᵢ[ℝ] Space3, U p = p ∧
      ∀ q : Space3, screenPair T (U q) (-p - U q) = -screenPair T q (-p - q) := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_axis hp
  let U := (b.repr.trans axialQuarter).trans b.repr.symm
  have hU (q : Space3) : (b.repr (U q)).ofLp =
      ![(b.repr q).ofLp 0, -(b.repr q).ofLp 2, (b.repr q).ofLp 1] := by
    simpa only [U, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
      using axialQuarter_apply (b.repr q)
  have hp' : p = ‖p‖ • b 0 := by
    rw [hb, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp), one_smul]
  have hP : U p = p := by
    apply b.repr.injective
    apply WithLp.ofLp_injective
    rw [hU]
    have hLabels : (b.repr p).ofLp = ![‖p‖, 0, 0] := by
      have he : b.repr p = ‖p‖ • EuclideanSpace.single (0 : Axis) (1 : ℝ) :=
        calc b.repr p = ‖p‖ • b.repr (b 0) := by conv_lhs => rw [hp', map_smul]
             _ = _ := by rw [b.repr_self]
      rw [he]
      funext i
      fin_cases i <;> simp [EuclideanSpace.single]
    rw [hLabels]
    funext i
    fin_cases i <;> simp
  have h0 (v : Space3) : screenPair T (b 0) v = 0 := by
    rw [hb]
    unfold screenPair
    simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, Complex.ofReal_mul]
    have H := screenPair_transverse hT v
    unfold screenPair at H
    simp only [Complex.ofReal_mul] at H
    calc
      _ = ((‖p‖⁻¹ : ℝ) : ℂ) * ∑ i, ∑ j, T (tt i j) * ((p i : ℂ) * (v j : ℂ)) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [H, mul_zero]
  have h0' (v : Space3) : screenPair T v (b 0) = 0 := by
    rw [screenPair_symmetric hT v, h0]
  have h22 : screenPair T (b 2) (b 2) = -screenPair T (b 1) (b 1) := by
    have H := screenPair_trace hT b
    rw [Fin.sum_univ_three, h0, zero_add] at H
    exact eq_neg_of_add_eq_zero_right H
  refine ⟨U, hP, fun q => ?_⟩
  have hq : U (-p-q) = -p - U q := by simp only [map_sub, map_neg, hP]
  rw [screenPair_repr b T (U q), screenPair_repr b T q, ← hq, hU q, hU (-p-q)]
  simp only [Fin.sum_univ_three, h0, h0', zero_mul, zero_add, h22, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [screenPair_symmetric hT (b 2) (b 1)]
  push_cast
  ring

/-- For a fixed nonzero tensor momentum, the annular scalar pair cancels
on each Cartesian Lebesgue fibre by a quarter turn about that momentum. -/
theorem regularEnergy_integral_axial_screenPair_eq_zero {p : Space3} (hp : p ≠ 0)
    {T : Fibre} (hT : Screen p T) (weight : ℝ → ℝ → ℂ)
     :
    (∫ q, weight ‖q‖ ‖-p - q‖ * screenPair T q (-p - q)) = 0 := by
  obtain ⟨U, hP, hU⟩ := screenPair_axialQuarter hp hT
  let f := fun q => weight ‖q‖ ‖-p - q‖ * screenPair T q (-p - q)
  have hCompose : ∀ q, f (U q) = -f q := by
    intro q
    dsimp only [f]
    have hq : U (-p-q) = -p - U q := by simp only [map_sub, map_neg, hP]
    rw [hU, ← hq, U.norm_map, U.norm_map, mul_neg]
  have h := U.measurePreserving.integral_comp' (f := U.toMeasurableEquiv) f
  change (∫ q, f (U q)) = ∫ q, f q at h
  simp_rw [hCompose] at h
  rw [integral_neg] at h
  linear_combination -h / 2

end QG.Scalar.Fields
