import QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAngular
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Axial rotation averaging on the whole momentum sphere for degree two. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace Pointwise

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null
open private plane plane_continuous from QG.Scalar.Measurements.Area.Modular.AreaFlux

private def quarterCoord (x : Space3) : Space3 := WithLp.toLp 2 ![x 0, -x 2, x 1]
private def quarterCoordInv (x : Space3) : Space3 := WithLp.toLp 2 ![x 0, x 2, -x 1]

private theorem quarterCoord_zero (x : Space3) : quarterCoord x 0 = x 0 := rfl
private theorem quarterCoord_one (x : Space3) : quarterCoord x 1 = -x 2 := rfl
private theorem quarterCoord_two (x : Space3) : quarterCoord x 2 = x 1 := rfl

private def quarter : Space3 ≃ₗᵢ[ℝ] Space3 where
  toFun := quarterCoord
  invFun := quarterCoordInv
  left_inv x := by
    ext i
    fin_cases i <;> simp [quarterCoord, quarterCoordInv]
  right_inv x := by
    ext i
    fin_cases i <;> simp [quarterCoord, quarterCoordInv]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [quarterCoord, add_comm]
  map_smul' a x := by
    ext i
    fin_cases i <;> simp [quarterCoord]
  norm_map' x := by
    change ‖quarterCoord x‖ = ‖x‖
    have h : ‖quarterCoord x‖^2 = ‖x‖^2 := by
      simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [quarterCoord]
      ring
    nlinarith [norm_nonneg (quarterCoord x), norm_nonneg x]

private def turn (b : OrthonormalBasis Axis ℝ Space3) : Space3 ≃ₗᵢ[ℝ] Space3 :=
  b.repr.trans (quarter.trans b.repr.symm)

private theorem turn_repr (b : OrthonormalBasis Axis ℝ Space3) (x : Space3) :
    b.repr (turn b x) = quarterCoord (b.repr x) := by
  simp only [turn, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

private def skyMap (S : Space3 ≃ₗᵢ[ℝ] Space3) (n : Angle) : Angle :=
  ⟨S n.val, mem_sphere_zero_iff_norm.mpr (by rw [S.norm_map]; exact mem_sphere_zero_iff_norm.mp n.property)⟩

private def skyEquiv (S : Space3 ≃ₗᵢ[ℝ] Space3) : Angle ≃ᵐ Angle where
  toFun := skyMap S
  invFun := skyMap S.symm
  left_inv n := Subtype.ext (S.symm_apply_apply n.val)
  right_inv n := Subtype.ext (S.apply_symm_apply n.val)
  measurable_toFun := (S.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (S.symm.continuous.measurable.comp measurable_subtype_coe).subtype_mk

private theorem skyEquiv_preserving (S : Space3 ≃ₗᵢ[ℝ] Space3) :
    MeasurePreserving (skyEquiv S) solid solid := by
  refine ⟨(skyEquiv S).measurable, ?_⟩
  apply Measure.ext
  intro a ha
  rw [Measure.map_apply (skyEquiv S).measurable ha, solid,
    Measure.toSphere_apply' _ ((skyEquiv S).measurable ha), Measure.toSphere_apply' _ ha]
  let K : Set Space3 := Ioo (0 : ℝ) 1 • (Subtype.val '' a)
  have he :
      Ioo (0 : ℝ) 1 • (Subtype.val '' ((skyEquiv S) ⁻¹' a)) = S ⁻¹' K := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨n, hn, rfl⟩, rfl⟩
      exact Set.mem_smul.mpr ⟨r, hr, S n.val, ⟨skyMap S n, hn, rfl⟩, (S.map_smul r n.val).symm⟩
    · intro hx
      change S x ∈ K at hx
      obtain ⟨r, hr, _, ⟨n, hn, rfl⟩, hx⟩ := Set.mem_smul.mp hx
      have hs : S.symm (r • n.val) = x := by rw [hx, S.symm_apply_apply]
      have hN : skyEquiv S (skyMap S.symm n) = n := Subtype.ext (S.apply_symm_apply _)
      refine Set.mem_smul.mpr ⟨r, hr, S.symm n.val, ⟨skyMap S.symm n, ?_, rfl⟩, ?_⟩
      · change skyEquiv S (skyMap S.symm n) ∈ a
        rwa [hN]
      · simpa only [map_smul] using hs
  rw [he]
  change _ * volume (S ⁻¹' K) = _
  have hp := S.measurePreserving
  have hm : MeasurableEmbedding S := S.toHomeomorph.measurableEmbedding
  rw [← hm.map_apply, hp.map_eq]

private theorem basis_at_direction (e : Space3) (he : ‖e‖ = 1) :
    ∃ b : OrthonormalBasis Axis ℝ Space3, b 0 = e := by
  let V : Axis → Space3 := fun _ => e
  let A : Set Axis := {0}
  have hA : Orthonormal ℝ (A.domRestrict V) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    have hi : (i : Axis) = 0 := i.property
    have hj : (j : Axis) = 0 := j.property
    have h : i = j := Subtype.ext (hi.trans hj.symm)
    subst j
    simp [A, V, Set.domRestrict, he]
  have hdim : Module.finrank ℝ Space3 = Fintype.card Axis := by simp [Space3]
  obtain ⟨b,hb⟩ := hA.exists_orthonormalBasis_extension_of_card_eq hdim
  exact ⟨b, hb 0 (by simp [A])⟩

private theorem quadrupole_trace_in_basis (H : Harmonics) (i : Fin 5)
    (b : OrthonormalBasis Axis ℝ Space3) :
    ∑ j, scalarQuadrupoleForm H i (b j) (b j) = 0 := by
  let Q := scalarQuadrupoleForm H i
  let A : Space3 →ₗ[ℝ] Space3 := (InnerProductSpace.toDual ℝ Space3).symm.toLinearEquiv.toLinearMap.comp
    Q.toLinearMap
  have hA (x : Space3) : ⟪x, A x⟫_ℝ = Q x x := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hstd : A.trace ℝ Space3 = 0 := by
    rw [A.trace_eq_sum_inner (EuclideanSpace.basisFun Axis ℝ)]
    simp_rw [hA]
    simpa only [Q, EuclideanSpace.basisFun_apply, axis] using scalarQuadrupoleForm_trace H i
  rw [A.trace_eq_sum_inner b] at hstd
  simpa only [Q, hA] using hstd

private theorem form_coords (Q : Space3 →L[ℝ] Space3 →L[ℝ] ℝ)
    (b : OrthonormalBasis Axis ℝ Space3) (x y : Space3) :
    Q x y = ∑ j, ∑ l, b.repr x j * (b.repr y l * Q (b j) (b l)) := by
  calc
    _ = Q (∑ j, b.repr x j • b j) (∑ l, b.repr y l • b l) := by
      rw [b.sum_repr, b.sum_repr]
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      ring

private theorem four_turns_quadratic (H : Harmonics) (i : Fin 5)
    (b : OrthonormalBasis Axis ℝ Space3) (x : Space3) (hx : ‖x‖ = 1) :
    let Y := H.atMode (scalarQuadrupoleMode i)
    let S := turn b
    Y x + Y (S x) + Y (S (S x)) + Y (S (S (S x))) =
      4 * Y (b 0) * ((3 * (b.repr x 0)^2 - 1) / 2) := by
  let Q := scalarQuadrupoleForm H i
  let S := turn b
  let Y := H.atMode (scalarQuadrupoleMode i)
  let c := b.repr x
  change Y x + Y (S x) + Y (S (S x)) + Y (S (S (S x))) =
    4 * Y (b 0) * ((3 * (c 0)^2 - 1) / 2)
  have hY : ∀ x, Y x = Q x x := fun x => (scalarQuadrupoleForm_diag H i x).symm
  have htrace : Q (b 0) (b 0) + Q (b 1) (b 1) + Q (b 2) (b 2) = 0 := by
    simpa only [Q, Fin.sum_univ_three] using quadrupole_trace_in_basis H i b
  have hnorm : (c 0)^2 + (c 1)^2 + (c 2)^2 = 1 := by
    have h : ‖c‖ = 1 := by simpa only [c, b.repr.norm_map] using hx
    have he := (EuclideanSpace.real_norm_sq_eq c).symm
    rw [h, one_pow, Fin.sum_univ_three] at he
    exact he
  rw [hY x, hY (S x), hY (S (S x)), hY (S (S (S x))), hY (b 0)]
  conv_lhs =>
    rw [form_coords Q b x x, form_coords Q b (S x) (S x),
      form_coords Q b (S (S x)) (S (S x)), form_coords Q b (S (S (S x))) (S (S (S x)))]
    simp only [Fin.sum_univ_three, S, turn_repr]
  rw [show Q (b 2) (b 2) = -Q (b 0) (b 0) - Q (b 1) (b 1) by linarith [htrace]]
  simp only [quarterCoord_zero, quarterCoord_one, quarterCoord_two, neg_neg]
  dsimp only [c] at hnorm ⊢
  linear_combination -2 * Q (b 0) (b 0) * hnorm

/-- Axial averaging on the actual solid-angle measure for all five real
degree-two harmonics. Four quarter-turns are sufficient on quadratic forms. -/
theorem scalarQuadrupoleAzimuth (H : Harmonics) : ScalarQuadrupoleAzimuth H := by
  intro i k hk r _
  let e := ‖k‖⁻¹ • k
  have hq : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hq]
  obtain ⟨b,hb⟩ := basis_at_direction e he
  let S := turn b
  let Y := H.atMode (scalarQuadrupoleMode i)
  let F (n : Angle) : ℂ := (Y n.val : ℂ) * plane k (r • n.val)
  let F₁ (n : Angle) : ℂ := F (skyMap S n)
  let F₂ (n : Angle) : ℂ := F (skyMap S (skyMap S n))
  let F₃ (n : Angle) : ℂ := F (skyMap S (skyMap S (skyMap S n)))
  let Z (n : Angle) : ℂ :=
    ((3 * ⟪k, n.val⟫_ℝ^2 / ‖k‖^2 - 1) / 2 : ℝ) * plane k (r • n.val)
  have hAxis (x : Space3) : b.repr x 0 = ⟪k,x⟫_ℝ / ‖k‖ := by
    rw [b.repr_apply_apply, hb]
    dsimp only [e]
    rw [real_inner_smul_left]
    ring
  have hPhase (x : Space3) : plane k (r • S x) = plane k (r • x) := by
    have h : b.repr (S x) 0 = b.repr x 0 := by
      change b.repr (turn b x) 0 = _
      rw [turn_repr]
      simp [quarterCoord]
    rw [hAxis, hAxis] at h
    unfold plane
    have h₁ : ⟪k, S x⟫_ℝ = ⟪k, x⟫_ℝ := by
      simpa only [div_mul_cancel₀ _ hq] using congrArg (· * ‖k‖) h
    rw [real_inner_smul_right, real_inner_smul_right, h₁]
  have hF₁ : (∫ n, F₁ n ∂solid) = ∫ n, F n ∂solid :=
    (skyEquiv_preserving S).integral_comp' F
  have hF₂ : (∫ n, F₂ n ∂solid) = ∫ n, F₁ n ∂solid :=
    (skyEquiv_preserving S).integral_comp' F₁
  have hF₃ : (∫ n, F₃ n ∂solid) = ∫ n, F₂ n ∂solid :=
    (skyEquiv_preserving S).integral_comp' F₂
  have hsum (n : Angle) : F n + F₁ n + F₂ n + F₃ n = (4 : ℂ) * (Y e : ℂ) * Z n := by
    have h := four_turns_quadratic H i b n.val (mem_sphere_zero_iff_norm.mp n.property)
    change Y n.val + Y (S n.val) + Y (S (S n.val)) + Y (S (S (S n.val))) =
      4 * Y (b 0) * ((3 * (b.repr n.val 0)^2 - 1) / 2) at h
    rw [hb, hAxis, div_pow] at h
    unfold F₁ F₂ F₃ F Z
    simp only [skyMap, hPhase]
    have hc := congrArg (fun x : ℝ => (x : ℂ)) h
    push_cast at hc ⊢
    linear_combination (plane k (r • n.val)) * hc
  have hY : Continuous Y := (H.smooth 2 i 0).continuous
  have hF : Continuous F := (Complex.continuous_ofReal.comp (hY.comp continuous_subtype_val)).mul
    ((plane_continuous k).comp ((continuous_const_smul r).comp continuous_subtype_val))
  have hI : Integrable F solid := by
    let : IsFiniteMeasure solid := by unfold solid; infer_instance
    exact hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI₁ : Integrable F₁ solid :=
    ((skyEquiv_preserving S).integrable_comp_emb (skyEquiv S).measurableEmbedding).2 hI
  have hI₂ : Integrable F₂ solid :=
    ((skyEquiv_preserving S).integrable_comp_emb (skyEquiv S).measurableEmbedding).2 hI₁
  have hI₃ : Integrable F₃ solid :=
    ((skyEquiv_preserving S).integrable_comp_emb (skyEquiv S).measurableEmbedding).2 hI₂
  have hI₀₁ : Integrable (fun n => F n + F₁ n) solid := hI.add hI₁
  have hI₀₁₂ : Integrable (fun n => F n + F₁ n + F₂ n) solid := hI₀₁.add hI₂
  have hi := integral_congr_ae (ae_of_all solid hsum)
  rw [integral_add hI₀₁₂ hI₃, integral_add hI₀₁ hI₂, integral_add hI hI₁,
    hF₃, hF₂, hF₁, integral_const_mul] at hi
  change (∫ n, F n ∂solid) = (Y e : ℂ) * ∫ n, Z n ∂solid
  linear_combination hi / 4

/-- Every scalar degree-two basis row has the full positive-ray fixed-mark
plane pairing, with its canonical angular coefficient. -/
theorem scalarQuadrupoleCanonicalPlane_flux (H : Harmonics) (i : Fin 5) {k : Space3}
    (hk : k ≠ 0) (I : Band) {g : ℝ → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ I.range) :
    let T := 2 * I.center
    (∫ r in Ioi (0 : ℝ),
      deriv (fun t => cis (-‖k‖ * (T-t)) * ((t : ℂ) * scalarQuadrupolePlane H i k t)) r *
        (g r : ℂ)) =
      ((H.atMode (scalarQuadrupoleMode i) (‖k‖⁻¹ • k) : ℂ) *
        scalarDipoleMarkCharacteristic k (-T)) *
        ∫ r in 0..T, cis (‖k‖ * (2*r)) * (scalarQuadrupoleRadialProfile T g r : ℂ) :=
  scalarQuadrupolePlane_flux H (scalarQuadrupoleAzimuth H) i hk I hg hs

end QG.Scalar.Laboratory
