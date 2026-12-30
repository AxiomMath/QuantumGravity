import QG.Scalar.BlackHoles.Records.Histories.Drift
import Mathlib.Analysis.Calculus.MeanValue

/-! Quantitative reduction of thermal Lipschitz control to transmission regularity. -/

noncomputable section
open scoped Classical NNReal

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.Scalar.Barriers

variable (d : Mesh) (F : Barrier)

private theorem planck_hasDerivAt {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (Real.exp (a * y) - 1)⁻¹)
      (-a * Real.exp (-(a * x)) / (1 - Real.exp (-(a * x))) ^ 2) x := by
  have hax : 0 < a * x := mul_pos ha hx
  let q (y : ℝ) := Real.exp (-(a * y))
  have hq : HasDerivAt q (-a * q x) x := by
    have hd := (hasDerivAt_id x).const_mul (-a)
    simpa only [q, id_eq, neg_mul, mul_one, mul_comm (Real.exp _)] using hd.exp
  have hqden : 0 < 1 - q x :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hax))
  have hd := hq.div (hq.const_sub 1) hqden.ne'
  have heq : ((-a * q x) * (1 - q x) - q x * -(-a * q x)) / (1 - q x) ^ 2 =
      -a * q x / (1 - q x) ^ 2 := by ring
  rw [heq] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  have hn : Real.exp (a * y) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha hy)).ne'
  have hnq : 1 - q y ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha hy)))).ne'
  change (Real.exp (a * y) - 1)⁻¹ = q y / (1 - q y)
  have hh : q y * Real.exp (a * y) = 1 := by dsimp only [q]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  field_simp
  nlinarith

/-- An exponential-growth bound on the transmission derivative suffices
for a summable Lipschitz envelope. Polynomial growth is more than sufficient.
The assumed exponential rate leaves half of the Planck exponential available. -/
theorem thermalSummand_lipschitz_envelope_of_transmission_deriv {x₀ C : ℝ}
    (hx₀ : 0 < x₀) (hC : 0 ≤ C)
    (hΓ : ∀ i ∈ d.list, ∀ z ≥ x₀ * d.δ,
      ‖deriv (Γ F i.type i.degree) z‖ ≤ C * Real.exp (d.rate * z)) :
    ∃ L : ℕ → ℝ, Summable L ∧ (∀ j, 0 ≤ L j) ∧
      ∀ i ∈ d.list, ∀ (j : ℕ) {x y : ℝ}, x₀ ≤ x → x₀ ≤ y →
        |(-(d.δ * ((j : ℝ) + 1)) * nThermal d F x i j) -
          (-(d.δ * ((j : ℝ) + 1)) * nThermal d F y i j)| ≤ L j * |x - y| := by
  let r := d.rate
  let ρ := Real.exp (-(r * x₀ * d.δ))
  let D := 1 - ρ
  let w (j : ℕ) := ((j : ℝ) + 1) * d.δ
  let K := C / D + 2 * r / D ^ 2
  let L (j : ℕ) := (w j) ^ 2 * K * ρ ^ (j + 1)
  have hr : 0 < r := d.positive.2.2.2.2.2.1
  have hδ : 0 < d.δ := d.positive.2.1
  have hρ : 0 < ρ := Real.exp_pos _
  have hρ₁ : ρ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hD : 0 < D := sub_pos.mpr hρ₁
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hw (j : ℕ) : 0 < w j := by dsimp only [w]; positivity
  have hw₀ (j : ℕ) : d.δ ≤ w j := by
    dsimp only [w]
    nlinarith [mul_nonneg (Nat.cast_nonneg j) hδ.le]
  have hsum : Summable L := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 2
      (show ‖ρ‖ < 1 by simpa only [Real.norm_of_nonneg hρ.le] using hρ₁)
    have hh := (summable_nat_add_iff (f := fun j : ℕ => (j : ℝ) ^ 2 * ρ ^ j) 1).mpr h
    convert hh.mul_left (d.δ ^ 2 * K) using 1
    funext j
    simp only [L, w, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨L, hsum, fun j => mul_nonneg (mul_nonneg (sq_nonneg _) hK) (pow_nonneg hρ.le _), ?_⟩
  intro i hi j x y hx hy
  let f (z : ℝ) := -(d.δ * ((j : ℝ) + 1)) * nThermal d F z i j
  let a := 2 * r * w j
  let G := Γ F i.type i.degree
  let P (z : ℝ) := (Real.exp (a * z) - 1)⁻¹
  have ha : 0 < a := by dsimp only [a]; positivity
  have hf (z : ℝ) : f z = -w j * (G (z * w j) * P z) := by
    dsimp only [f, nThermal, w, G, P, a, r]
    rw [div_eq_mul_inv, mul_comm d.δ, show 2 * d.rate * z * (((j : ℝ) + 1) * d.δ) =
      2 * d.rate * (((j : ℝ) + 1) * d.δ) * z by ring]
  have hder (z : ℝ) (hz : x₀ ≤ z) :
      ∃ f' : ℝ, HasDerivAt f f' z ∧ ‖f'‖ ≤ L j := by
    let q := Real.exp (-(a * z))
    let e := Real.exp (-(r * z * w j))
    let B := ρ ^ (j + 1)
    have hz₀ := hx₀.trans_le hz
    have hzW : x₀ * d.δ ≤ z * w j :=
      (mul_le_mul_of_nonneg_left (hw₀ j) hx₀.le).trans (mul_le_mul_of_nonneg_right hz (hw j).le)
    have hq : 0 < q := Real.exp_pos _
    have he : 0 < e := Real.exp_pos _
    have heB : e ≤ B := by
      dsimp only [e, B, ρ]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hr.le) (hw j).le
      dsimp only [w] at h ⊢
      linarith
    have hqE : q ≤ e := by
      apply Real.exp_le_exp.mpr
      dsimp only [q, e, a]
      nlinarith [mul_nonneg (mul_nonneg hr.le hz₀.le) (hw j).le]
    have hBρ : B ≤ ρ := by
      dsimp only [B]
      rw [pow_succ]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hρ.le hρ₁.le : ρ ^ j ≤ 1) hρ.le
    have hqd : D ≤ 1 - q := sub_le_sub_left ((hqE.trans heB).trans hBρ) 1
    have hqd₀ := hD.trans_le hqd
    have hP : P z = q / (1 - q) := by
      have hh : q * Real.exp (a * z) = 1 := by dsimp only [q]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hd : Real.exp (a * z) - 1 ≠ 0 :=
        sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha hz₀)).ne'
      dsimp only [P]
      field_simp [hqd₀.ne', hd]
      nlinarith
    have dP : HasDerivAt P (-a * q / (1 - q) ^ 2) z := planck_hasDerivAt ha hz₀
    have hGs := (gamma_smooth F i.high 1).differentiableOn (by norm_num)
    have hGd : HasDerivAt G (deriv G (z * w j)) (z * w j) :=
      (hGs.differentiableAt (lt_mem_nhds (mul_pos hz₀ (hw j)))).hasDerivAt
    have hdZ : HasDerivAt (fun v : ℝ => v * w j) (w j) z := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id z).mul_const (w j)
    have dG : HasDerivAt (fun v : ℝ => G (v * w j)) (deriv G (z * w j) * w j) z := by
      simpa only [Function.comp_def] using
        (HasDerivAt.comp z (h₂ := G) (h := fun v => v * w j) hGd hdZ)
    have hGT : 0 < G (z * w j) ∧ G (z * w j) ≤ 1 :=
      transmission_bounds F i.high (mul_pos hz₀ (hw j))
    have hprod : ‖deriv G (z * w j) * w j * P z‖ ≤ w j * C * B / D := by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (hw j).le, hP,
        Real.norm_of_nonneg (div_nonneg hq.le hqd₀.le)]
      have hEq : Real.exp (r * z * w j) * q = e := by
        dsimp only [q, e, a]
        rw [← Real.exp_add]
        congr 1
        ring
      have hΓz : ‖deriv G (z * w j)‖ ≤ C * Real.exp (r * z * w j) := by
        simpa only [G, r, mul_assoc] using hΓ i hi (z * w j) hzW
      calc
        _ ≤ (C * Real.exp (r * z * w j)) * w j * (q / (1 - q)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΓz (hw j).le)
            (div_nonneg hq.le hqd₀.le)
        _ = w j * C * e / (1 - q) := by rw [← hEq]; ring
        _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left heB (mul_nonneg (hw j).le hC))
          hqd₀.le).trans (div_le_div_of_nonneg_left (by positivity) hD hqd)
    have hprod' : ‖G (z * w j) * (-a * q / (1 - q) ^ 2)‖ ≤ a * B / D ^ 2 := by
      rw [norm_mul, Real.norm_of_nonneg hGT.1.le, Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_pos hqd₀, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg ha.le hq.le)]
      calc
        _ ≤ 1 * (a * q / (1 - q) ^ 2) :=
          mul_le_mul_of_nonneg_right hGT.2 (by positivity)
        _ ≤ _ := by
          rw [one_mul]
          exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hqE.trans heB) ha.le)
            (sq_nonneg _)).trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hD)
              (pow_le_pow_left₀ hD.le hqd 2))
    let f' := -w j * ((deriv G (z * w j) * w j) * P z + G (z * w j) * (-a * q / (1 - q) ^ 2))
    refine ⟨f', ?_, ?_⟩
    · rw [show f = (fun v => -w j * (G (v * w j) * P v)) from funext hf]
      exact (dG.mul dP).const_mul (-w j)
    · dsimp only [f']
      rw [norm_mul, norm_neg, Real.norm_of_nonneg (hw j).le]
      refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hprod hprod')) (hw j).le).trans_eq ?_
      dsimp only [L, K, a, B]
      ring
  have hc : Convex ℝ (Set.Ici x₀) := convex_Ici x₀
  have hdiff (z : ℝ) (hz : z ∈ Set.Ici x₀) : DifferentiableAt ℝ f z :=
    (hder z hz).choose_spec.1.differentiableAt
  have hnorm (z : ℝ) (hz : z ∈ Set.Ici x₀) : ‖deriv f z‖ ≤ L j := by
    obtain ⟨b, hb, hnorm⟩ := hder z hz
    rw [hb.deriv]
    exact hnorm
  simpa only [f, Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) hdiff hnorm hc
      (show y ∈ Set.Ici x₀ from hy) (show x ∈ Set.Ici x₀ from hx)

/-- At fixed mesh a frequency-summable envelope controls the entire normalized thermal drift. -/
theorem drift_lipschitzOnWith_of_thermalSummand_envelope {x₀ : ℝ} (hx₀ : 0 < x₀)
    {L : ℕ → ℝ} (hL : Summable L) (hL₀ : ∀ j, 0 ≤ L j)
    (hbound : ∀ i ∈ d.list, ∀ (j : ℕ) {x y : ℝ}, x₀ ≤ x → x₀ ≤ y →
        |(-(d.δ * ((j : ℝ) + 1)) * nThermal d F x i j) -
          (-(d.δ * ((j : ℝ) + 1)) * nThermal d F y i j)| ≤ L j * |x - y|) :
    ∃ K : ℝ≥0, LipschitzOnWith K (drift d F) (Set.Ici x₀) := by
  let S : ℝ := ∑' j, L j
  let K : ℝ := (∑ _i ∈ d.list, S) / τ₀ d
  have hδ : 0 < d.δ := d.positive.2.1
  have hv := d.positive.2.2.2.2.1.1
  have hτ : 0 < τ₀ d := by unfold τ₀; positivity
  have hS : 0 ≤ S := tsum_nonneg hL₀
  have hK : 0 ≤ K := div_nonneg (Finset.sum_nonneg fun _ _ => hS) hτ.le
  refine ⟨⟨K, hK⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  change x₀ ≤ x at hx
  change x₀ ≤ y at hy
  let g (z : ℝ) (i : ModeIndex) (j : ℕ) := ((j : ℝ) + 1) * d.δ * nThermal d F z i j
  have hline (i : ModeIndex) (hi : i ∈ d.list) :
      |(∑' j, g x i j) - (∑' j, g y i j)| ≤ S * |x - y| := by
    have hp (j : ℕ) : ‖g x i j - g y i j‖ ≤ L j * |x - y| := by
      rw [Real.norm_eq_abs, ← abs_neg]
      rw [show -(g x i j - g y i j) =
        -(d.δ * ((j : ℝ) + 1)) * nThermal d F x i j -
          -(d.δ * ((j : ℝ) + 1)) * nThermal d F y i j by dsimp only [g]; ring]
      exact hbound i hi j hx hy
    have hsx : Summable (g x i) := drift_summable d F (hx₀.trans_le hx) i
    have hsy : Summable (g y i) := drift_summable d F (hx₀.trans_le hy) i
    have hs := hL.mul_right |x - y|
    have hnorm : Summable (fun j => ‖g x i j - g y i j‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hp hs
    rw [← hsx.tsum_sub hsy, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum hp hs).trans_eq tsum_mul_right)
  rw [Real.dist_eq, Real.dist_eq]
  change |(∑ i ∈ d.list, ∑' j, g x i j) / τ₀ d - (∑ i ∈ d.list, ∑' j, g y i j) / τ₀ d| ≤
    K * |x - y|
  rw [← sub_div, abs_div, abs_of_pos hτ, ← Finset.sum_sub_distrib]
  refine (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum hline)) hτ.le).trans_eq ?_
  rw [← Finset.sum_mul]
  dsimp only [K]
  ring

/-- The derivative supplier yields a Lipschitz constant on every positive mass half-line. -/
theorem drift_lipschitzOnWith_of_transmission_deriv {x₀ C : ℝ}
    (hx₀ : 0 < x₀) (hC : 0 ≤ C)
    (hΓ : ∀ i ∈ d.list, ∀ z ≥ x₀ * d.δ,
      ‖deriv (Γ F i.type i.degree) z‖ ≤ C * Real.exp (d.rate * z)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (drift d F) (Set.Ici x₀) := by
  obtain ⟨_, hsum, hnonneg, hbound⟩ :=
    thermalSummand_lipschitz_envelope_of_transmission_deriv d F hx₀ hC hΓ
  exact drift_lipschitzOnWith_of_thermalSummand_envelope d F hx₀ hsum hnonneg hbound


end QG.Scalar.Records
