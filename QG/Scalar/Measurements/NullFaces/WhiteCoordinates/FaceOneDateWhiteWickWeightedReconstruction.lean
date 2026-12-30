import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickPlanePosition

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped ContDiff Topology
open QG.Scalar.Evaporation.TerminalContractedShell

namespace QG.Scalar.Laboratory

open private exterior_rpow from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterLocalization

private def wickRadialEnvelope (x : Space3) : ℝ :=
  if ‖x‖ ≤ 1 then ‖x‖ ^ (-(5/2) : ℝ) else ‖x‖ ^ (-(4 : ℝ))

private theorem wickRadialEnvelope_nonneg (x : Space3) : 0 ≤ wickRadialEnvelope x := by
  unfold wickRadialEnvelope
  split <;> positivity

private theorem wickRadialEnvelope_integrable : Integrable wickRadialEnvelope volume := by
  have hm : Measurable wickRadialEnvelope := by
    unfold wickRadialEnvelope
    exact Measurable.ite (measurableSet_le measurable_norm measurable_const) (by fun_prop) (by fun_prop)
  have hBall : IntegrableOn wickRadialEnvelope (Metric.ball 0 2) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 5/2)
      (by simp [Space3]) (by norm_num [Space3]) ?_ hm.aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (wickRadialEnvelope_nonneg x), one_mul]
    by_cases hx : ‖x‖ ≤ 1
    · simp [wickRadialEnvelope, hx]
    · have h₁ := lt_of_not_ge hx
      simp only [wickRadialEnvelope, ite_eq_right hx]
      apply Real.rpow_le_rpow_of_exponent_le h₁.le
      norm_num
  have hExt : IntegrableOn wickRadialEnvelope {x : Space3 | 1 < ‖x‖} volume := by
    refine (exterior_rpow (a := 1) (p := -4) one_pos (by norm_num)).1.congr_fun ?_
      (measurableSet_lt measurable_const measurable_norm)
    intro x hx
    change 1 < ‖x‖ at hx
    simp only [wickRadialEnvelope, ite_eq_right (not_le_of_gt hx)]
  have hCover : Metric.ball (0 : Space3) 2 ∪ {x : Space3 | 1 < ‖x‖} = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : 1 < ‖x‖
    · exact Or.inr hx
    · exact Or.inl (mem_ball_zero_iff.mpr ((le_of_not_gt hx).trans_lt (by norm_num)))
  simpa [hCover] using hBall.union hExt

private theorem wick_leg_envelope (d : ℕ) {w : Space3 → ℝ}
    (hlo : ∀ x, ‖x‖ ≤ 1 → w x ≤ ‖x‖ ^ (-(5/2) : ℝ))
    (hhi : ∀ x, 1 < ‖x‖ → w x ≤ (‖x‖^d)^2) (x : Space3) :
    w x * (((max 1 ‖x‖)^(d+2))⁻¹)^2 ≤ wickRadialEnvelope x := by
  by_cases hx : ‖x‖ ≤ 1
  · simpa [wickRadialEnvelope, hx, max_eq_left hx] using hlo x hx
  · have hp := lt_of_not_ge hx
    simp only [wickRadialEnvelope, ite_eq_right hx, max_eq_right hp.le]
    refine (mul_le_mul_of_nonneg_right (hhi x hp) (sq_nonneg _)).trans_eq ?_
    have hx₀ := (zero_lt_one.trans hp).ne'
    rw [pow_add, mul_inv, mul_pow]
    rw [Real.rpow_neg (norm_nonneg x)]
    field_simp [hx₀]
    norm_num

private theorem wick_fourier_decay (f : Plane → ℂ) (hf : ContDiff ℝ ∞ f)
    (L N : ℕ) (hI : ∀ j ≤ L+N, Integrable (iteratedFDeriv ℝ j f) whiteWickPlaneVolume)
    {B : ℝ} (hB : ∀ j ≤ L+N,
      (∫ x : Plane, ‖iteratedFDeriv ℝ j f x‖ ∂whiteWickPlaneVolume) ≤ B)
    (q : Plane) :
    ‖whiteWickPlaneMomentum f q‖ ≤ B * ((max 1 ‖q.1‖)^L)⁻¹ * ((max 1 ‖q.2‖)^N)⁻¹ := by
  let a := if ‖q.1‖ ≤ 1 then 0 else L
  let b := if ‖q.2‖ ≤ 1 then 0 else N
  have hIdx (x : Space3) (j : ℕ) : (if ‖x‖ ≤ 1 then 0 else j) ≤ j := by split <;> omega
  have hab : a+b ≤ L+N := Nat.add_le_add (hIdx q.1 L) (hIdx q.2 N)
  have hFactor (x : Space3) (j : ℕ) :
      (max 1 ‖x‖)^j ≤ ‖x‖^(if ‖x‖ ≤ 1 then 0 else j) := by
    by_cases hx : ‖x‖ ≤ 1
    · simp [hx]
    · simp [ite_eq_right hx, max_eq_right (le_of_not_ge hx)]

  have hPos (x : Space3) (j : ℕ) : 0 < (max 1 ‖x‖)^j :=
    pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _
  have h :=
    (whiteWickPlaneMomentum_mul_pow_le f hf a b (fun j hj => hI j (hj.trans hab)) q).trans (hB _ hab)
  have hle : (max 1 ‖q.1‖)^L * (max 1 ‖q.2‖)^N * ‖whiteWickPlaneMomentum f q‖ ≤ B :=
    (mul_le_mul_of_nonneg_right (mul_le_mul (hFactor q.1 L) (hFactor q.2 N)
      (hPos _ _).le (pow_nonneg (by positivity) _)) (norm_nonneg _)).trans h
  have hdiv := (le_div_iff₀ (mul_pos (hPos q.1 L) (hPos q.2 N))).mpr (by simpa [mul_comm] using hle)
  simpa only [div_eq_mul_inv, mul_inv, mul_assoc] using hdiv

/-- Weighted Hilbert reconstruction on both legs at once. The supplied weights
are squared reconstruction norms, including any fixed graph factors. The
constant is independent of the omitted potential and of its L¹ derivative budget. -/
theorem whiteWickPlaneMomentum_weighted_sq_le (d e : ℕ) :
    ∃ C ≥ 0, ∀ (f : Plane → ℂ) (w₁ w₂ : Space3 → ℝ) (B : ℝ),
      ContDiff ℝ ∞ f → 0 ≤ B →
      (∀ j ≤ d+e+4, Integrable (iteratedFDeriv ℝ j f) whiteWickPlaneVolume) →
      (∀ j ≤ d+e+4, (∫ x : Plane, ‖iteratedFDeriv ℝ j f x‖ ∂whiteWickPlaneVolume) ≤ B) →
      Measurable w₁ → Measurable w₂ →
      (∀ x, 0 ≤ w₁ x) → (∀ x, 0 ≤ w₂ x) →
      (∀ x, ‖x‖ ≤ 1 → w₁ x ≤ ‖x‖ ^ (-(5/2) : ℝ)) → (∀ x, ‖x‖ ≤ 1 → w₂ x ≤ ‖x‖ ^ (-(5/2) : ℝ)) →
      (∀ x, 1 < ‖x‖ → w₁ x ≤ (‖x‖^d)^2) → (∀ x, 1 < ‖x‖ → w₂ x ≤ (‖x‖^e)^2) →
      let g := fun q : Plane => w₁ q.1 * w₂ q.2 * ‖whiteWickPlaneMomentum f q‖^2
      Integrable g whiteWickPlaneVolume ∧ (∫ q, g q ∂whiteWickPlaneVolume) ≤ C * B^2 := by
  let E := fun q : Plane => wickRadialEnvelope q.1 * wickRadialEnvelope q.2
  have hE : Integrable E whiteWickPlaneVolume :=
    wickRadialEnvelope_integrable.mul_prod wickRadialEnvelope_integrable
  refine ⟨∫ q, E q ∂whiteWickPlaneVolume,
    integral_nonneg (fun _ => mul_nonneg (wickRadialEnvelope_nonneg _) (wickRadialEnvelope_nonneg _)),
    fun f w₁ w₂ B hf hB₀ hI hB hm₁ hm₂ hw₁ hw₂ hlo₁ hlo₂ hhi₁ hhi₂ => ?_⟩
  let g := fun q : Plane => w₁ q.1 * w₂ q.2 * ‖whiteWickPlaneMomentum f q‖^2
  have hindex : d+2+(e+2) = d+e+4 := by omega
  have hfc : Continuous (whiteWickPlaneMomentum f) := by
    have hfI := hI 0 (Nat.zero_le _)
    have hfI' : Integrable f whiteWickPlaneVolume :=
      (LinearIsometryEquiv.integrable_comp_iff
        (φ := f) (continuousMultilinearCurryFin0 ℝ Plane ℂ).symm).mp
      (by simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using hfI)
    exact whiteWickPlaneMomentum_continuous f hfI'
  have hgm : AEStronglyMeasurable g whiteWickPlaneVolume :=
    ((hm₁.comp measurable_fst).mul (hm₂.comp measurable_snd) |>.mul
      (hfc.norm.pow 2).measurable).aestronglyMeasurable
  have hdom (q : Plane) : g q ≤ B^2 * E q := by
    let u := ((max 1 ‖q.1‖)^(d+2))⁻¹
    let v := ((max 1 ‖q.2‖)^(e+2))⁻¹
    have hb : ‖whiteWickPlaneMomentum f q‖ ≤ B * u * v :=
      wick_fourier_decay f hf (d+2) (e+2) (by simpa only [hindex] using hI)
        (by simpa only [hindex] using hB) q
    calc
      g q ≤ w₁ q.1 * w₂ q.2 * (B*u*v)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb _) (mul_nonneg (hw₁ _) (hw₂ _))
      _ = B^2 * ((w₁ q.1 * u^2) * (w₂ q.2 * v^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul (wick_leg_envelope d hlo₁ hhi₁ q.1) (wick_leg_envelope e hlo₂ hhi₂ q.2)
          (mul_nonneg (hw₂ _) (sq_nonneg _)) (wickRadialEnvelope_nonneg _)) (sq_nonneg _)
  have hg : Integrable g whiteWickPlaneVolume := (hE.const_mul (B^2)).mono' hgm
    (ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (show 0 ≤ g q from
        mul_nonneg (mul_nonneg (hw₁ _) (hw₂ _)) (sq_nonneg _))]
      exact hdom q)
  refine ⟨hg, (integral_mono hg (hE.const_mul (B^2)) hdom).trans_eq ?_⟩
  rw [integral_const_mul, mul_comm]

end QG.Scalar.Laboratory
