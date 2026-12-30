import QG.Scalar.Laboratory.Newton.Shear.NewtonTangentForm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A two-sided time estimate for the real form and its restriction to a spectral band. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The real form controls the norm over either orientation of the time interval. -/
theorem broad_form_growth {H : Hilbert} {r t M : ℝ} {v w : ℝ → H.E}
    (h : ∀ s ∈ uIcc r t, HasDerivAt v (w s) s ∧
      |(⟪v s, w s⟫_ℂ).re| ≤ M * ‖v s‖ ^ 2) :
    ‖v t‖ ≤ Real.exp (M * |t - r|) * ‖v r‖ := by
  let : InnerProductSpace ℝ H.E := InnerProductSpace.rclikeToReal ℂ _
  let a (s : ℝ) := r + (t - r) * s
  let K := M * |t - r|
  let f (s : ℝ) := Real.exp (-(2 * K) * s) * ‖v (a s)‖ ^ 2
  have ha (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : a s ∈ uIcc r t := by
    by_cases hrt : r ≤ t
    · rw [uIcc_of_le hrt]
      exact ⟨by dsimp [a]; nlinarith [mul_nonneg (sub_nonneg.mpr hrt) hs.1],
        by dsimp [a]; nlinarith [mul_nonneg (sub_nonneg.mpr hrt) (sub_nonneg.mpr hs.2)]⟩
    · have htr := le_of_not_ge hrt
      rw [uIcc_comm, uIcc_of_le htr]
      exact ⟨by dsimp [a]; nlinarith [mul_nonneg (sub_nonneg.mpr htr) (sub_nonneg.mpr hs.2)],
        by dsimp [a]; nlinarith [mul_nonneg (sub_nonneg.mpr htr) hs.1]⟩
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∃ d, HasDerivAt f d s ∧ d ≤ 0 := by
    obtain ⟨hv, hForm⟩ := h (a s) (ha s hs)
    have hₐ : HasDerivAt a (t-r) s := by
      simpa only [a, mul_one] using (((hasDerivAt_id' s).const_mul (t-r)).const_add r)
    have hn := hv.norm_sq.comp s hₐ
    have he : HasDerivAt (fun q : ℝ => Real.exp (-(2*K) * q))
        (Real.exp (-(2*K) * s) * (-(2*K))) s := by
      simpa only [mul_one] using (((hasDerivAt_id' s).const_mul (-(2*K))).exp)
    have hprod : (⟪v (a s), w (a s)⟫_ℂ).re * (t-r) ≤ K * ‖v (a s)‖^2 := calc
      _ ≤ |(⟪v (a s), w (a s)⟫_ℂ).re * (t-r)| := le_abs_self _
      _ = |(⟪v (a s), w (a s)⟫_ℂ).re| * |t-r| := abs_mul _ _
      _ ≤ (M * ‖v (a s)‖^2) * |t-r| := mul_le_mul_of_nonneg_right hForm (abs_nonneg _)
      _ = _ := by dsimp [K]; ring
    refine ⟨_, he.mul hn, ?_⟩
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-(2*K)*s)).le
      (sub_nonpos.mpr hprod)
    change Real.exp (-(2*K)*s) * (-(2*K)) * ‖v (a s)‖^2 +
      Real.exp (-(2*K)*s) * (2 * (⟪v (a s), w (a s)⟫_ℂ).re * (t-r)) ≤ 0
    calc
      _ = 2 * (Real.exp (-(2*K)*s) *
          ((⟪v (a s), w (a s)⟫_ℂ).re * (t-r) - K * ‖v (a s)‖^2)) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) hnonpos
  have hAnti : AntitoneOn f (Icc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s hs => (hd s hs).choose_spec.1.continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s (interior_subset hs)).choose_spec.1.deriv.trans_le
        (hd s (interior_subset hs)).choose_spec.2)
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hbound := hAnti (left_mem_Icc.mpr h01) (right_mem_Icc.mpr h01) h01
  have ha1 : a 1 = t := by dsimp [a]; ring
  have ha0 : a 0 = r := by simp [a]
  change Real.exp (-(2*K)*1) * ‖v (a 1)‖^2 ≤
    Real.exp (-(2*K)*0) * ‖v (a 0)‖^2 at hbound
  rw [ha1, ha0, mul_one, mul_zero, Real.exp_zero, one_mul] at hbound
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hbound
  have heq : Real.exp (2*K) * ‖v r‖^2 = (Real.exp K * ‖v r‖)^2 := by
    rw [show 2*K = K+K by ring, Real.exp_add, mul_pow, pow_two (Real.exp K)]
  rw [heq] at hbound
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp hbound

/-- The same estimate applies to shifted energy norms for a curve and
velocity fixed by the spectral projection onto the bounded band. -/
theorem broad_capped_growth {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {r t M B : ℝ} (hB : 0 ≤ B) (p : ℕ) {v w : ℝ → H.E}
    (h : ∀ s, E.P (Iic B) (v s) = v s ∧ E.P (Iic B) (w s) = w s ∧ HasDerivAt v (w s) s)
    (hForm : ∀ s ∈ uIcc r t, ∀ y z, Graph (E.power p) (v s) y →
      Graph (E.power ((p : ℝ) + p)) (v s) z → |(⟪z, w s⟫_ℂ).re| ≤ M * ‖y‖ ^ 2)
    {y : H.E} (hy : Graph (E.power p) (v r) y) :
    E.graphBound p (v t) (Real.exp (M * |t-r|) * ‖y‖) := by
  let P := E.P (Iic B)
  have hCap (u : H.E) : E.graphBound p (P u) ((1+B)^(p : ℝ)*‖u‖) :=
    QG.Scalar.Laboratory.newton_projected_power hE (Nat.cast_nonneg p) hB u
  let T : H.E →ₗ[ℂ] H.E := (E.power p).toFun.comp
    (P.toLinearMap.codRestrict (E.power p).domain (fun u => (hCap u).choose_spec.1.1))
  have hT (u : H.E) : Graph (E.power p) (P u) (T u) :=
    ⟨(hCap u).choose_spec.1.1, rfl⟩
  let A := T.mkContinuous ((1+B)^(p : ℝ)) (fun u => by
    rw [graphUnique (hT u) (hCap u).choose_spec.1]
    exact (hCap u).choose_spec.2)
  have hA (u : H.E) (hu : P u = u) : Graph (E.power p) u (A u) := by
    have hGraph : Graph (E.power p) (P u) (A u) := hT u
    rwa [hu] at hGraph
  refine ⟨A (v t), hA _ (h t).1, ?_⟩
  rw [← graphUnique (hA _ (h r).1) hy]
  apply broad_form_growth (H := H) (v := fun s => A (v s)) (w := fun s => A (w s))
  intro s hs
  have hv := hA _ (h s).1
  have hw := hA _ (h s).2.1
  have hdouble : E.graphBound ((p : ℝ) + p) (P (v s))
      ((1+B)^((p : ℝ) + p)*‖v s‖) :=
    QG.Scalar.Laboratory.newton_projected_power hE (add_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg p)) hB (v s)
  obtain ⟨z, hz, _⟩ := hdouble
  rw [show P (v s) = v s from (h s).1] at hz
  have hzz := (powerProduct hE hv p z).mpr hz
  have hInner : ⟪z, w s⟫_ℂ = ⟪A (v s), A (w s)⟫_ℂ :=
    symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint E p)) hzz hw
  refine ⟨(A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (h s).2.2, ?_⟩
  exact hInner ▸ hForm s hs _ _ hv hz

end QG.Scalar.Dynamics.Radiation
