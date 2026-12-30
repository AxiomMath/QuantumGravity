import QG.ScalarModel.Oscillators

/-! The mixed one-body estimate in the resolved stress calculation (`sp:III:stress`). -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- The mixed derivative legs after applying one input energy weight. -/
def labSplitSchurWeight (k l : Space3) : ℝ :=
  Real.sqrt (‖k‖ * ‖l‖) / (1 + ‖l‖)

/-- The weight costs at most a square root in the momentum difference. -/
theorem labSplitSchurWeight_le (k l : Space3) :
    labSplitSchurWeight k l ≤ Real.sqrt (1 + ‖k - l‖) := by
  have htri : ‖k‖ ≤ ‖k - l‖ + ‖l‖ := by
    simpa only [sub_add_cancel] using norm_add_le (k - l) l
  have hk : ‖k‖ ≤ (1 + ‖k - l‖) * (1 + ‖l‖) := by
    nlinarith [mul_nonneg (norm_nonneg (k - l)) (norm_nonneg l)]
  have h : ‖k‖ * ‖l‖ ≤ (1 + ‖k - l‖) * (1 + ‖l‖)^2 := by
    calc
      _ ≤ ((1 + ‖k - l‖) * (1 + ‖l‖)) * (1 + ‖l‖) :=
        mul_le_mul hk (by linarith) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  unfold labSplitSchurWeight
  apply (div_le_iff₀ (by positivity : 0 < 1 + ‖l‖)).2
  calc
    _ ≤ Real.sqrt ((1 + ‖k - l‖) * (1 + ‖l‖)^2) := Real.sqrt_le_sqrt h
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

private def schurEnvelope (g : SchwartzMap Space3 ℂ) (z : Space3) : ℝ := (1 + ‖z‖) * ‖g z‖

private theorem schurEnvelope_nonneg (g : SchwartzMap Space3 ℂ) (z : Space3) :
    0 ≤ schurEnvelope g z := by
  unfold schurEnvelope
  positivity

private theorem schurEnvelope_integrable (g : SchwartzMap Space3 ℂ) : Integrable (schurEnvelope g) := by
  have hi : Integrable (fun z : Space3 => ‖z‖ * ‖g z‖) := by
    simpa only [pow_one] using g.integrable_pow_mul volume 1
  change Integrable (fun z : Space3 => (1 + ‖z‖) * ‖g z‖) volume
  simp only [add_mul, one_mul]
  exact (g.integrable (μ := volume)).norm.add hi

private theorem schurEnvelope_le (g : SchwartzMap Space3 ℂ) (z : Space3) :
    schurEnvelope g z ≤ SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 1 0 g := by
  simp only [schurEnvelope, add_mul, one_mul]
  exact add_le_add
    (by simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using g.le_seminorm ℝ 0 0 z)
    (by simpa only [pow_one, norm_iteratedFDeriv_zero] using g.le_seminorm ℝ 1 0 z)

/-- The constant depends only on the spatial Schwartz factor. -/
def labSplitSchurConstant (g : SchwartzMap Space3 ℂ) : ℝ := ∫ z, schurEnvelope g z

theorem labSplitSchurConstant_nonneg (g : SchwartzMap Space3 ℂ) : 0 ≤ labSplitSchurConstant g :=
  integral_nonneg (schurEnvelope_nonneg g)

/-- The bound at arbitrary positive width, including widths below one. -/
def labSplitSchurBound (g : SchwartzMap Space3 ℂ) (ρ : ℝ) : ℝ :=
  max 1 ρ⁻¹ * labSplitSchurConstant g / ρ ^ 3

private theorem labSplitSchurBound_nonneg (g : SchwartzMap Space3 ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ labSplitSchurBound g ρ :=
  div_nonneg (mul_nonneg ((zero_le_one' ℝ).trans (le_max_left _ _))
    (labSplitSchurConstant_nonneg g)) (pow_nonneg hρ.le _)

theorem labSplitSchurBound_eq (g : SchwartzMap Space3 ℂ) {ρ : ℝ} (hρ : 2 ≤ ρ) :
    labSplitSchurBound g ρ = labSplitSchurConstant g / ρ ^ 3 := by
  have hρ₀ : 0 < ρ := by linarith
  rw [labSplitSchurBound, max_eq_left ((inv_le_one₀ hρ₀).2 (by linarith)), one_mul]

private theorem weighted_le_envelope (g : SchwartzMap Space3 ℂ) {ρ : ℝ} (hρ : 0 < ρ) (k l : Space3) :
    labSplitSchurWeight k l * ‖g (ρ • (k - l))‖ ≤
      max 1 ρ⁻¹ * schurEnvelope g (ρ • (k - l)) := by
  let z := k - l
  have hroot : Real.sqrt (1 + ‖z‖) ≤ 1 + ‖z‖ := by
    have h₁ : 1 ≤ Real.sqrt (1 + ‖z‖) := by
      calc
        1 = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (norm_nonneg z))
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖z‖)]
  have hnorm : ‖z‖ = ρ⁻¹ * ‖ρ • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le, ← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]
  have hscale : 1 + ‖z‖ ≤ max 1 ρ⁻¹ * (1 + ‖ρ • z‖) := by
    rw [hnorm, mul_add, mul_one]
    exact add_le_add (le_max_left _ _)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  calc
    _ ≤ (max 1 ρ⁻¹ * (1 + ‖ρ • z‖)) * ‖g (ρ • z)‖ :=
      mul_le_mul_of_nonneg_right ((labSplitSchurWeight_le k l).trans (hroot.trans hscale))
        (norm_nonneg _)
    _ = _ := by simp only [schurEnvelope, mul_assoc, z]

private theorem schurEnvelope_scaled_integrable (g : SchwartzMap Space3 ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun z => max 1 ρ⁻¹ * schurEnvelope g (ρ • z)) :=
  ((integrable_comp_smul_iff volume (schurEnvelope g) hρ.ne').2
    (schurEnvelope_integrable g)).const_mul _

private theorem schurEnvelope_scaled_integral (g : SchwartzMap Space3 ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ z, max 1 ρ⁻¹ * schurEnvelope g (ρ • z)) = labSplitSchurBound g ρ := by
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
    (schurEnvelope g) ρ (hR := hρ.le)]
  rw [smul_eq_mul, finrank_euclideanSpace_fin, labSplitSchurBound, div_eq_mul_inv,
    labSplitSchurConstant, mul_assoc, mul_comm (∫ z, schurEnvelope g z)]

variable {K : Space3 → Space3 → ℂ}
variable (hK : Measurable (fun p : Space3 × Space3 => K p.1 p.2))
variable {g : SchwartzMap Space3 ℂ} {ρ : ℝ}
variable (hdom : ∀ k l, ‖K k l‖ ≤ labSplitSchurWeight k l * ‖g (ρ • (k - l))‖)

include hK in
private theorem schur_row_measurable (k : Space3) : Measurable (K k) :=
  hK.comp (measurable_const.prodMk measurable_id)

include hK in
private theorem schur_col_measurable (l : Space3) : Measurable (fun k => K k l) :=
  hK.comp (measurable_id.prodMk measurable_const)

private theorem schur_marginal {F : Space3 → ℂ} {D : Space3 → ℝ} {B : ℝ}
    (hF : Measurable F) (hD : Integrable D) (h : ∀ z, ‖F z‖ ≤ D z)
    (hB : (∫ z, D z) = B) :
    Integrable (fun z => ‖F z‖) ∧ (∫ z, ‖F z‖) ≤ B := by
  have hi := hD.mono' hF.norm.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact h z)
  exact ⟨hi, (integral_mono hi hD h).trans_eq hB⟩

include hK hdom in
/-- The absolute row and column integrals exist and share the same uniform bound
on three-dimensional Lebesgue measure. -/
theorem labSplitSchur_marginals (hρ : 0 < ρ) :
    (∀ k, Integrable (fun l => ‖K k l‖) ∧ (∫ l, ‖K k l‖) ≤ labSplitSchurBound g ρ) ∧
    (∀ l, Integrable (fun k => ‖K k l‖) ∧ (∫ k, ‖K k l‖) ≤ labSplitSchurBound g ρ) := by
  let D (z : Space3) := max 1 ρ⁻¹ * schurEnvelope g (ρ • z)
  have hD : Integrable D := schurEnvelope_scaled_integrable g hρ
  have hb (k l : Space3) : ‖K k l‖ ≤ D (k - l) :=
    (hdom k l).trans (weighted_le_envelope g hρ k l)
  constructor
  · intro k
    exact schur_marginal (schur_row_measurable hK k) (hD.comp_sub_left k) (hb k)
      ((integral_sub_left_eq_self D volume k).trans (schurEnvelope_scaled_integral g hρ))
  · intro l
    exact schur_marginal (schur_col_measurable hK l) (hD.comp_sub_right l) (fun k => hb k l)
      ((integral_sub_right_eq_self D l).trans (schurEnvelope_scaled_integral g hρ))

include hK hdom in
/-- The two absolute integrals decay as the inverse cube of the width. -/
theorem labSplitSchur_marginals_large (hρ : 2 ≤ ρ) :
    (∀ k, (∫ l, ‖K k l‖) ≤ labSplitSchurConstant g / ρ ^ 3) ∧
    (∀ l, (∫ k, ‖K k l‖) ≤ labSplitSchurConstant g / ρ ^ 3) := by
  have h := labSplitSchur_marginals hK hdom (by linarith : 0 < ρ)
  rw [labSplitSchurBound_eq g hρ] at h
  exact ⟨fun k => (h.1 k).2, fun l => (h.2 l).2⟩

include hdom in
private theorem schur_entry_bound (hρ : 0 < ρ) :
    ∃ B : ℝ, ∀ k l, ‖K k l‖ ≤ B := by
  refine ⟨max 1 ρ⁻¹ * (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 1 0 g), ?_⟩
  intro k l
  exact ((hdom k l).trans (weighted_le_envelope g hρ k l)).trans
    (mul_le_mul_of_nonneg_left (schurEnvelope_le g _) ((zero_le_one' ℝ).trans (le_max_left _ _)))

private abbrev SchurL2 := Lp ℂ 2 (volume : Measure Space3)

private theorem schur_norm_sq_eq_integral (f : SchurL2) :
    ‖f‖ ^ 2 = ∫ k, ‖f k‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (ae_of_all _ fun k => (norm_sq_eq_re_inner (𝕜 := ℂ) (f k)).symm)

/-- The literal integral action on momentum space. -/
def labSplitSchurAct (K : Space3 → Space3 → ℂ) (f : Space3 → ℂ) (k : Space3) : ℂ :=
  ∫ l, K k l * f l

include hK hdom in
/-- For every output momentum, the kernel times an L² input is integrable. -/
theorem labSplitSchur_integrable_apply {f : Space3 → ℂ} (hρ : 0 < ρ)
    (hf : MemLp f 2 volume) (k : Space3) : Integrable (fun l => K k l * f l) := by
  obtain ⟨B, hB⟩ := schur_entry_bound hdom hρ
  have hm := schur_row_measurable hK k
  have hr := ((labSplitSchur_marginals hK hdom hρ).1 k).1
  have hk : MemLp (K k) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
    refine (hr.const_mul B).mono' (hm.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun l => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (hB k l) (norm_nonneg _)
  exact hk.integrable_mul hf

private theorem schur_act_sq_le (k : Space3) (f : SchurL2)
    (hm : Measurable (K k)) (hr : Integrable (fun l => ‖K k l‖))
    (hG : Integrable (fun l => ‖K k l‖ * ‖f l‖ ^ 2)) :
    ‖labSplitSchurAct K f k‖ ^ 2 ≤ (∫ l, ‖K k l‖) * (∫ l, ‖K k l‖ * ‖f l‖ ^ 2) := by
  let U (l : Space3) := Real.sqrt ‖K k l‖
  let V (l : Space3) := U l * ‖f l‖
  have hUm : Measurable U := hm.norm.sqrt
  have hU (l : Space3) : U l ^ 2 = ‖K k l‖ := Real.sq_sqrt (norm_nonneg _)
  have hV (l : Space3) : V l ^ 2 = ‖K k l‖ * ‖f l‖ ^ 2 := by
    change (U l * ‖f l‖) ^ 2 = _
    rw [mul_pow, hU]
  have hU2 : MemLp U 2 volume := by
    apply (memLp_two_iff_integrable_sq hUm.aestronglyMeasurable).2
    change Integrable (fun l => U l ^ 2) volume
    simp_rw [hU]
    exact hr
  have hV2 : MemLp V 2 volume := by
    apply (memLp_two_iff_integrable_sq (hUm.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f).norm)).2
    change Integrable (fun l => V l ^ 2) volume
    simp_rw [hV]
    exact hG
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
    (f := U) (g := V) (ae_of_all _ fun l => Real.sqrt_nonneg ‖K k l‖)
    (ae_of_all _ fun l => mul_nonneg (Real.sqrt_nonneg ‖K k l‖) (norm_nonneg (f l)))
    (by simpa using hU2) (by simpa using hV2)
  have hUV (l : Space3) : U l * V l = ‖K k l‖ * ‖f l‖ := by
    change U l * (U l * ‖f l‖) = _
    rw [← mul_assoc, ← pow_two, hU]
  simp_rw [hUV, Real.rpow_two, hU, hV, ← Real.sqrt_eq_rpow] at hcs
  have hnorm : ‖labSplitSchurAct K f k‖ ≤ ∫ l, ‖K k l‖ * ‖f l‖ := by
    simpa only [labSplitSchurAct, norm_mul] using
      norm_integral_le_integral_norm (fun l => K k l * f l)
  refine (pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans hcs) 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => norm_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))]

include hK in
private theorem schur_act_stronglyMeasurable (f : SchurL2) :
    StronglyMeasurable (labSplitSchurAct K f) :=
  (hK.stronglyMeasurable.mul ((Lp.stronglyMeasurable f).comp_measurable
    measurable_snd)).integral_prod_right

include hK hdom in
private theorem schur_applied_sq (hρ : 0 < ρ) (f : SchurL2) :
    Integrable (fun k => ‖labSplitSchurAct K f k‖ ^ 2) ∧
      (∫ k, ‖labSplitSchurAct K f k‖ ^ 2) ≤ (labSplitSchurBound g ρ * ‖f‖) ^ 2 := by
  let D := labSplitSchurBound g ρ
  have hD : 0 ≤ D := labSplitSchurBound_nonneg g hρ
  obtain ⟨hrow, hcol⟩ := labSplitSchur_marginals hK hdom hρ
  have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  let F (p : Space3 × Space3) := ‖K p.1 p.2‖ * ‖f p.2‖ ^ 2
  have hFm : StronglyMeasurable F := hK.norm.stronglyMeasurable.mul
    (((Lp.stronglyMeasurable f).norm.pow 2).comp_measurable measurable_snd)
  have hF₀ (k l : Space3) : 0 ≤ F (k,l) := mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have hcolF (l : Space3) : (∫ k, F (k,l)) ≤ D * ‖f l‖ ^ 2 := by
    change (∫ k, ‖K k l‖ * ‖f l‖ ^ 2) ≤ _
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hcol l).2 (sq_nonneg _)
  have hcolFnorm (l : Space3) : (∫ k, ‖F (k,l)‖) = ∫ k, F (k,l) := by
    simp_rw [Real.norm_of_nonneg (hF₀ _ l)]
  have hF : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff' hFm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · refine ae_of_all _ fun l => ?_
      exact (hcol l).1.mul_const (‖f l‖ ^ 2)
    · refine (hf.const_mul D).mono' hFm.norm.integral_prod_left.aestronglyMeasurable
        (ae_of_all _ fun l => ?_)
      rw [hcolFnorm, Real.norm_of_nonneg (integral_nonneg fun k => hF₀ k l)]
      exact hcolF l
  have hAct := schur_act_stronglyMeasurable hK f
  have hsq : ∀ᵐ k ∂(volume : Measure Space3), ‖labSplitSchurAct K f k‖ ^ 2 ≤
      D * (∫ l, F (k,l)) := by
    filter_upwards [hF.prod_right_ae] with k hG
    exact (schur_act_sq_le k f (schur_row_measurable hK k) (hrow k).1 hG).trans
      (mul_le_mul_of_nonneg_right (hrow k).2 (integral_nonneg (hF₀ k)))
  have hi : Integrable (fun k => ‖labSplitSchurAct K f k‖ ^ 2) := by
    refine (hF.integral_prod_left.const_mul D).mono' (hAct.norm.pow 2).aestronglyMeasurable ?_
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hsq
  refine ⟨hi, (integral_mono_ae hi (hF.integral_prod_left.const_mul D) hsq).trans ?_⟩
  rw [integral_const_mul, integral_integral_swap hF]
  calc
    _ ≤ D * (∫ l, D * ‖f l‖ ^ 2) := mul_le_mul_of_nonneg_left
      (integral_mono hF.integral_prod_right (hf.const_mul D) hcolF) hD
    _ = _ := by rw [integral_const_mul, ← schur_norm_sq_eq_integral]; ring

include hK hdom in
private theorem schur_act_memLp (hρ : 0 < ρ) (f : SchurL2) :
    MemLp (labSplitSchurAct K f) 2 volume := by
  have hm := schur_act_stronglyMeasurable hK f
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
    (schur_applied_sq hK hdom hρ f).1

include hK hdom in
/-- The integral applied to an L² input represents an L² output with the Schur bound. -/
theorem labSplitSchur_applied (hρ : 0 < ρ) (f : Lp ℂ 2 (volume : Measure Space3)) :
    ∃ hf : MemLp (labSplitSchurAct K f) 2 volume,
      ‖hf.toLp (labSplitSchurAct K f)‖ ≤ labSplitSchurBound g ρ * ‖f‖ := by
  let hf := schur_act_memLp hK hdom hρ f
  refine ⟨hf, le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (labSplitSchurBound_nonneg g hρ) (norm_nonneg f)) ?_⟩
  rw [schur_norm_sq_eq_integral]
  exact (integral_congr_ae (hf.coeFn_toLp.mono fun k hk => by rw [hk])).trans_le
    (schur_applied_sq hK hdom hρ f).2

include hK hdom in
/-- For widths at least two, the applied L² estimate has constant (C_g/
ho^3). -/
theorem labSplitSchur_applied_large (hρ : 2 ≤ ρ) (f : Lp ℂ 2 (volume : Measure Space3)) :
    ∃ hf : MemLp (labSplitSchurAct K f) 2 volume,
      ‖hf.toLp (labSplitSchurAct K f)‖ ≤ (labSplitSchurConstant g / ρ ^ 3) * ‖f‖ := by
  simpa only [labSplitSchurBound_eq g hρ] using
    labSplitSchur_applied hK hdom (by linarith : 0 < ρ) f

include hK hdom in
private def schurLinearMap (hρ : 0 < ρ) : SchurL2 →ₗ[ℂ] SchurL2 where
  toFun f := (schur_act_memLp hK hdom hρ f).toLp _
  map_add' f u := by
    let hf := schur_act_memLp hK hdom hρ f
    let hu := schur_act_memLp hK hdom hρ u
    apply Lp.ext
    filter_upwards [(schur_act_memLp hK hdom hρ (f + u)).coeFn_toLp, hf.coeFn_toLp,
      hu.coeFn_toLp, Lp.coeFn_add (hf.toLp _) (hu.toLp _)] with k hfu hfk huk hadd
    rw [hfu, hadd, Pi.add_apply, hfk, huk]
    unfold labSplitSchurAct
    rw [← integral_add (labSplitSchur_integrable_apply hK hdom hρ (Lp.memLp f) k)
      (labSplitSchur_integrable_apply hK hdom hρ (Lp.memLp u) k)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f u] with l hl
    rw [hl, Pi.add_apply, mul_add]
  map_smul' a f := by
    let hf := schur_act_memLp hK hdom hρ f
    apply Lp.ext
    filter_upwards [(schur_act_memLp hK hdom hρ (a • f)).coeFn_toLp, hf.coeFn_toLp,
      Lp.coeFn_smul a (hf.toLp _)] with k haf hfk hsmul
    rw [RingHom.id_apply, haf, hsmul, Pi.smul_apply, hfk]
    unfold labSplitSchurAct
    change (∫ l, K k l * (a • f) l) = a * (∫ l, K k l * f l)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul a f] with l hl
    rw [hl, Pi.smul_apply, smul_eq_mul, mul_left_comm (K k l)]

include hK hdom in
/-- The mixed one-body integral operator on complex L² of Lebesgue measure. -/
def labSplitSchurOperator (hρ : 0 < ρ) :
    Lp ℂ 2 (volume : Measure Space3) →L[ℂ] Lp ℂ 2 (volume : Measure Space3) :=
  (schurLinearMap hK hdom hρ).mkContinuous (labSplitSchurBound g ρ)
    (fun f => (labSplitSchur_applied hK hdom hρ f).choose_spec)

include hK hdom in
/-- The operator agrees almost everywhere with the literal integral. -/
theorem labSplitSchurOperator_ae_eq (hρ : 0 < ρ) (f : Lp ℂ 2 (volume : Measure Space3)) :
    labSplitSchurOperator hK hdom hρ f =ᵐ[volume] labSplitSchurAct K f :=
  (schur_act_memLp hK hdom hρ f).coeFn_toLp

include hK hdom in
/-- The operator norm is bounded at every positive width. -/
theorem labSplitSchurOperator_norm_le (hρ : 0 < ρ) :
    ‖labSplitSchurOperator hK hdom hρ‖ ≤ labSplitSchurBound g ρ :=
  ContinuousLinearMap.opNorm_le_bound _ (labSplitSchurBound_nonneg g hρ)
    (fun f => (labSplitSchur_applied hK hdom hρ f).choose_spec)

include hK hdom in
/-- The operator norm decays as the inverse cube of the width. -/
theorem labSplitSchurOperator_norm_le_large (hρ : 2 ≤ ρ) :
    ‖labSplitSchurOperator hK hdom (by linarith : 0 < ρ)‖ ≤ labSplitSchurConstant g / ρ ^ 3 := by
  simpa only [labSplitSchurBound_eq g hρ] using
    labSplitSchurOperator_norm_le hK hdom (by linarith : 0 < ρ)

end QG.Scalar.Fields
