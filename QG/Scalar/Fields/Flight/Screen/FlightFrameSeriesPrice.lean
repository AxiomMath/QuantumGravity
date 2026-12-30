import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesPropagation

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations Filter MeasureTheory
open scoped ContDiff SchwartzMap

set_option autoImplicit false

local notation "Phase" => Space3 × Space3

theorem flight_frame_series_price (k : ℕ) {J : ℝ} (hJ : 1 ≤ J) :
    ∃ M ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ (y p : Space3) (Z : Matrix (Fin 3) (Fin 3) ℂ)
      (q : ℕ → Component → MvPolynomial (Fin 3) ℂ) (a : Component)
      (g : ℕ → Component → 𝓢(Space3, ℂ)) (F : Phase → ℂ)
      (G : Component → Component → Phase → ℂ),
    (∀ i ≤ k, ∀ x : Space3, g i a x = pilotGrazingEval Z (q i a) (fun j => x j)) →
    (∀ i ≤ k, Measurable (pilotGrazingEnvelopeAction l F G (g i) a)) →
    (∀ i ≤ k, ∀ X : Space3,
      (1+‖X‖)^3 * ‖pilotGrazingEnvelopeAction l F G (g i) a X - ((l:ℂ)^2 * F 0) * g i a X‖ ≤ J*l) →
    ∀ u : Lp ℂ 2 (volume : Measure Space3),
    (⇑u =ᵐ[volume] pilotGrazingSeries l y p Z q k a) →
    ∃ D : Lp ℂ 2 (volume : Measure Space3),
      (⇑D =ᵐ[volume] fun z =>
        ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p) (z-y) *
          ∑ i ∈ Finset.range (k+1), ((l⁻¹:ℝ):ℂ)^i *
            pilotGrazingEnvelopeAction l F G (g i) a (l • (z-y))) ∧
      ‖D - ((l:ℂ)^2 * F 0) • u‖ ≤ M*l := by
  obtain ⟨C,hC,l2⟩ := pilotGrazingSeries_L2
  let N : ℝ := (k : ℝ) + 1
  have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg k)
  refine ⟨C * N * J,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hN) hJ,?_⟩
  intro l hl y p Z q a g F G hg hMeas hPrice u hu
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  let A := l * Real.sqrt l
  have hA : 0 ≤ A := mul_nonneg hl₀.le (Real.sqrt_nonneg _)
  let ε : ℂ := ((l⁻¹ : ℝ) : ℂ)
  have hε : ‖ε‖ ≤ 1 := by
    dsimp only [ε]
    rw [Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hl₀.le)]
    exact inv_le_one_of_one_le₀ hl
  let X (z : Space3) := l • (z-y)
  let phase (z : Space3) := (A : ℂ) * grazingCarrierPhase (l^2 • p) (z-y)
  let principal : ℂ := (l : ℂ)^2 * F 0
  let action (i : ℕ) := pilotGrazingEnvelopeAction l F G (g i) a
  let op (z : Space3) := phase z * ∑ i ∈ Finset.range (k+1), ε^i * action i (X z)
  let f (z : Space3) := op z - principal * pilotGrazingSeries l y p Z q k a z
  have hX : Measurable X := by unfold X; fun_prop
  have hPhase : Measurable phase := by unfold phase grazingCarrierPhase; fun_prop
  have hOp : Measurable op := hPhase.mul (Finset.measurable_sum _ fun i hi =>
    measurable_const.mul ((hMeas i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).comp hX))
  have hf : AEStronglyMeasurable f volume := hOp.aestronglyMeasurable.sub
    (aestronglyMeasurable_const.mul ((Lp.aestronglyMeasurable u).congr hu))
  have hRep (z : Space3) : pilotGrazingSeries l y p Z q k a z =
      phase z * ∑ i ∈ Finset.range (k+1), ε^i * g i a (X z) := by
    rw [pilotGrazingSeries,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hg i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (X z)]
    change ε^i * (phase z * pilotGrazingEval Z (q i a) (fun j => X z j)) =
      phase z * (ε^i * pilotGrazingEval Z (q i a) (fun j => X z j))
    rw [mul_left_comm]
  let err (i : ℕ) (z : Space3) := action i (X z) - principal * g i a (X z)
  have hResidual (z : Space3) :
      f z = phase z * ∑ i ∈ Finset.range (k+1), ε^i * err i z := by
    dsimp only [f,op]
    rw [hRep z,mul_left_comm principal (phase z),← mul_sub,Finset.mul_sum,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm principal,← mul_sub]
  have hWeighted (z : Space3) : (1+‖X z‖)^3 * ‖f z‖ ≤ A * (N * J * l) := by
    have hNorm : ‖phase z‖ = A := by
      dsimp only [phase]
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hA,grazingCarrierPhase,
        Complex.norm_exp_I_mul_ofReal,mul_one]
    rw [hResidual z,norm_mul,hNorm,mul_left_comm _ A]
    apply mul_le_mul_of_nonneg_left _ hA
    let w := (1+‖X z‖)^3
    have hw : 0 ≤ w := by dsimp only [w]; positivity
    calc
      _ ≤ w * ∑ i ∈ Finset.range (k+1), ‖err i z‖ := by
        apply mul_le_mul_of_nonneg_left _ hw
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [norm_mul,norm_pow]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hε)
      _ = ∑ i ∈ Finset.range (k+1), w * ‖err i z‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ Finset.range (k+1), J * l := Finset.sum_le_sum fun i hi =>
        hPrice i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (X z)
      _ = N * J * l := by simp [N,mul_assoc]
  have hB : 0 ≤ N * J * l :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hN) (zero_le_one.trans hJ)) hl₀.le
  obtain ⟨h,hBound⟩ := l2 hl₀ hB y f hf hWeighted
  refine ⟨h.toLp f + principal • u,?_,?_⟩
  · filter_upwards [Lp.coeFn_add (h.toLp f) (principal • u),h.coeFn_toLp,
      Lp.coeFn_smul principal u,hu] with z hAdd hfz hSmul huz
    change (h.toLp f + principal • u) z = op z
    rw [hAdd,Pi.add_apply,hfz,hSmul,Pi.smul_apply,huz,smul_eq_mul]
    exact sub_add_cancel _ _
  · change ‖h.toLp f + principal • u - principal • u‖ ≤ _
    rw [add_sub_cancel_right]
    exact hBound.trans_eq (by ring)

end QG.Scalar.Fields
