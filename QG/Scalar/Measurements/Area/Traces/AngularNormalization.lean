import QG.Scalar.Measurements.Area.Traces.AngularMoments
import QG.Scalar.Measurements.Area.VacuumArea
import Mathlib.Analysis.SpecificLimits.Normed

/-! The exact scalar angular multiplier, normalized at the tip direction. -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Measurements.Area.Cone
open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Barriers

open private solid_continuous_integrable from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private solid_mass from QG.Scalar.Measurements.Area.VacuumArea

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance

private theorem angularLaplace_one (n : Angle) : angularLaplace (fun _ => 1) n.val = 0 := by
  have hp (i : Axis) : partialD (fun _ => 1) i = fun _ => 0 := by
    funext x
    simp [partialD]
  simp only [angularLaplace, grad2, hp]
  simp [partialD]

private theorem zonalMass (e : Angle) (m : ℕ) :
    (∫ n : Angle, zonalCoordinate e.val n.val ^ m ∂solid) = 4*Real.pi/((m : ℝ)+1) := by
  induction m with
  | zero => simpa using solid_mass
  | succ m ih =>
    have h := zonalMoment_eigen_recurrence e (Y := fun _ => 1) contDiff_const
      (eigenvalue := 0) (by simp only [angularLaplace_one, zero_mul, implies_true]) m
    dsimp only at h
    simp only [one_mul, sub_zero, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
    rw [ih] at h
    push_cast
    have hm : 0 < (m : ℝ)+1 := by positivity
    have hrhs : ((m : ℝ)+1)^2 * (4*Real.pi/((m : ℝ)+1)) = ((m : ℝ)+1)*(4*Real.pi) := by
      field_simp [hm.ne']
    rw [hrhs, mul_assoc] at h
    apply (eq_div_iff (by linarith : (m : ℝ)+1+1 ≠ 0)).2
    rw [show (m : ℝ)+1+1 = (m : ℝ)+2 by ring, mul_comm]
    exact mul_left_cancel₀ hm.ne' h

/-- Solid-angle moment with the degree-zero mass removed. -/
def zonalAverage (e : Angle) (Y : Function3) (m : ℕ) : ℝ :=
  (((m : ℝ)+1)/(4*Real.pi)) * ∫ n : Angle, Y n.val * zonalCoordinate e.val n.val^m ∂solid

private theorem zonalAverage_tendsto (e : Angle) {Y : Function3} (hY : Continuous Y) :
    Tendsto (zonalAverage e Y) atTop (𝓝 (Y e.val)) := by
  let v := zonalCoordinate e.val
  let K := 4*Real.pi
  let f : Angle → ℝ := fun n => Y n.val - Y e.val
  have hf : Continuous f := (hY.comp continuous_subtype_val).sub continuous_const
  have hV : Continuous v := by unfold v zonalCoordinate; fun_prop
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨M, hM⟩ := (HasCompactSupport.of_compactSpace f).exists_bound_of_continuous hf
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM e)
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hNear⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := e)) (ε/2) (by positivity)
  let b := max 0 (1-δ^2/4)
  have hb₀ : 0 ≤ b := le_max_left _ _
  have hb₁ : b < 1 := max_lt zero_lt_one (by nlinarith [sq_pos_of_pos hδ])
  have hdist (n : Angle) : dist n e ^2 = 4*(1-v n.val) := by
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real,
      mem_sphere_zero_iff_norm.mp n.property, mem_sphere_zero_iff_norm.mp e.property, real_inner_comm]
    unfold v zonalCoordinate
    ring
  have hLocal (n : Angle) (hn : b < v n.val) : ‖f n‖ ≤ ε/2 := by
    have hd : dist n e < δ := by
      apply (sq_lt_sq₀ dist_nonneg hδ.le).mp
      rw [hdist]
      linarith [(le_max_right 0 (1-δ^2/4)).trans_lt hn]
    exact le_of_lt (by simpa [f, Real.dist_eq, Real.norm_eq_abs] using hNear hd)
  have hDecay : Tendsto (fun m : ℕ => M * (((m : ℝ)+1)*b^m)) atTop (𝓝 0) := by
    have h₁ := tendsto_self_mul_const_pow_of_lt_one hb₀ hb₁
    have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one hb₀ hb₁
    have h := (h₁.add h₂).const_mul M
    simp only [add_zero, mul_zero] at h
    refine h.congr' (Eventually.of_forall fun m => ?_)
    ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hDecay.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, fun m hm => ?_⟩
  have hvInt : Integrable (fun n : Angle => v n.val ^ m) solid := solid_continuous_integrable (hV.pow m)
  have hW (n : Angle) : ‖f n * v n.val ^ m‖ ≤ (ε/2) * v n.val ^ m + M * b^m := by
    have hv := zonalCoordinate_mem e n
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hv.1 _)]
    by_cases h : b < v n.val
    · exact (mul_le_mul_of_nonneg_right (hLocal n h) (pow_nonneg hv.1 _)).trans
        (le_add_of_nonneg_right (mul_nonneg hM₀ (pow_nonneg hb₀ _)))
    · exact (mul_le_mul (hM n) (pow_le_pow_left₀ hv.1 (le_of_not_gt h) _) (pow_nonneg hv.1 _) hM₀).trans
        (le_add_of_nonneg_left (mul_nonneg (half_pos hε).le (pow_nonneg hv.1 _)))
  have hBound := norm_integral_le_of_norm_le ((hvInt.const_mul (ε/2)).add (integrable_const (M * b^m)))
    (ae_of_all _ hW)
  change ‖∫ n : Angle, f n * v n.val ^ m ∂solid‖ ≤
    ∫ n : Angle, ε/2 * v n.val ^ m + M*b^m ∂solid at hBound
  rw [integral_add (hvInt.const_mul (ε/2)) (integrable_const (M * b^m)), integral_const_mul,
    zonalMass e m, integral_const, smul_eq_mul, solid_mass] at hBound
  let w := ((m : ℝ)+1)/K
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hNorm : w * (K/((m : ℝ)+1)) = 1 := by dsimp [w]; field_simp [hK.ne']
  have hHead : zonalAverage e Y m - Y e.val = w * ∫ n : Angle, f n * v n.val^m ∂solid := by
    have hA : Integrable (fun n : Angle => Y n.val * v n.val ^ m) solid :=
      solid_continuous_integrable (hY.mul (hV.pow m))
    simp_rw [f, sub_mul]
    rw [integral_sub hA (hvInt.const_mul (Y e.val)), integral_const_mul, zonalMass e m]
    change w * (∫ n : Angle, Y n.val * v n.val ^ m ∂solid) - Y e.val = _
    rw [mul_sub, mul_left_comm w (Y e.val), hNorm, mul_one]
  rw [Real.dist_eq, hHead, ← Real.norm_eq_abs, norm_mul, Real.norm_of_nonneg hw]
  calc
    _ ≤ w * ((ε/2)*(K/((m : ℝ)+1)) + K*(M*b^m)) := mul_le_mul_of_nonneg_left hBound hw
    _ = ε/2 + M * (((m : ℝ)+1)*b^m) := by dsimp [w]; field_simp [hK.ne']
    _ < ε := by linarith [hN m hm]

/-- Mellin multiplier of the degree change on a radial monomial. -/
def degreeMultiplier : ℕ → ℝ → ℝ
  | 0, _ => 1
  | l+1, m => (m-(l : ℝ))/(m+(l : ℝ)+2) * degreeMultiplier l m

private theorem degreeMultiplier_recurrence (l : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    (m+1-(l : ℝ))*(m+(l : ℝ)+2)*degreeMultiplier l (m+1) =
      (m+1)*(m+2)*degreeMultiplier l m := by
  induction l with
  | zero => simp [degreeMultiplier]
  | succ l ih =>
    have h₁ : m+(l : ℝ)+2 ≠ 0 := by positivity
    have h₂ : m+1+(l : ℝ)+2 ≠ 0 := by positivity
    simp only [degreeMultiplier, Nat.cast_succ]
    have hh : m+((l : ℝ)+1)+2 = m+1+(l : ℝ)+2 := by ring
    rw [hh]
    field_simp [h₁, h₂]
    linear_combination (m-(l : ℝ)) * ih

private theorem degreeMultiplier_pos {l m : ℕ} (h : l ≤ m) : 0 < degreeMultiplier l m := by
  induction l with
  | zero => exact zero_lt_one
  | succ l ih =>
    have hl : (l : ℝ) < m := by exact_mod_cast (show l < m from h)
    exact mul_pos (div_pos (sub_pos.mpr hl) (by positivity)) (ih (by omega))

private theorem degreeMultiplier_zero {l m : ℕ} (h : m < l) : degreeMultiplier l m = 0 := by
  induction l with
  | zero => omega
  | succ l ih =>
    rcases lt_or_eq_of_le (show m ≤ l by omega) with h' | rfl
    · simp [degreeMultiplier, ih h']
    · simp [degreeMultiplier]

private theorem degreeMultiplier_tendsto (l : ℕ) :
    Tendsto (fun m : ℕ => degreeMultiplier l m) atTop (𝓝 1) := by
  induction l with
  | zero => exact tendsto_const_nhds
  | succ l ih =>
    have hDen : Tendsto (fun m : ℕ => (m : ℝ)+(l : ℝ)+2) atTop atTop :=
      tendsto_atTop_add_const_right atTop 2
        (tendsto_atTop_add_const_right atTop (l : ℝ) tendsto_natCast_atTop_atTop)
    have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub
      (hDen.const_div_atTop ((2 : ℝ)*(l : ℝ)+2))
    simp only [sub_zero] at h
    convert (h.mul ih).congr' (Eventually.of_forall fun m => ?_) using 1
    · simp
    simp only [degreeMultiplier]
    congr 1
    field_simp
    ring

/-- Normalized scalar angular moments, with the direction value fixed by
the concentration of the positive shifted monomials at the tip direction. -/
theorem zonalAverage_modes (e : Angle) (l : ℕ) (i : Fin (2*l+1)) (m : ℕ) :
    zonalAverage e (modes.Y l i) m = modes.Y l i e.val * degreeMultiplier l m := by
  let Y := modes.Y l i
  let B (r : ℕ) := zonalAverage e Y r
  let D (r : ℕ) := degreeMultiplier l r
  have hY := modes.smooth l i 2
  have hR (r : ℕ) : ((r : ℝ)+1-(l : ℝ))*((r : ℝ)+(l : ℝ)+2)*B (r+1) =
      ((r : ℝ)+1)*((r : ℝ)+2)*B r := by
    have h := zonalMoment_recurrence e l i r
    dsimp only at h
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
    simp only [B, zonalAverage, Nat.cast_add, Nat.cast_one, Y]
    field_simp [Real.pi_ne_zero]
    linear_combination ((r : ℝ)+2) * h
  have hZero (r : ℕ) (hr : r < l) : B r = 0 := by
    induction r with
    | zero =>
      have h := angularLaplace_solid_adjoint (f := Y) (g := fun _ => 1) hY contDiff_const
      simp only [Y, angularLaplace_modes, mul_one] at h
      simp only [angularLaplace_one, mul_zero, integral_zero, mul_assoc, integral_const_mul] at h
      have hL : 0 < (l : ℝ) := by exact_mod_cast hr
      have hz : (∫ n : Angle, Y n.val ∂solid) = 0 := by
        rcases mul_eq_zero.mp h.symm with h' | h'
        · exact False.elim (hL.ne' h')
        · exact (mul_eq_zero.mp h').resolve_left (by positivity)
      simp [B, zonalAverage, hz]
    | succ r ih =>
      have h := hR r
      rw [ih (by omega), mul_zero] at h
      have hl : (r : ℝ)+1 < l := by exact_mod_cast hr
      exact (mul_eq_zero.mp h).resolve_left
        (mul_ne_zero (sub_ne_zero_of_ne hl.ne) (by positivity))
  let C := B l / D l
  have hD : D l ≠ 0 := (degreeMultiplier_pos le_rfl).ne'
  have hCompare (r : ℕ) : B (l+r) = C * D (l+r) := by
    induction r with
    | zero => simpa only [Nat.add_zero, C] using (div_mul_cancel₀ (B l) hD).symm
    | succ r ih =>
      have h := hR (l+r)
      have hd := degreeMultiplier_recurrence l (m := ((l+r : ℕ) : ℝ)) (by positivity)
      rw [ih] at h
      have hp : (0 : ℝ) < ((l+r : ℕ) : ℝ)+1-(l : ℝ) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) r]
      have hp' : (0 : ℝ) < ((l+r : ℕ) : ℝ)+(l : ℝ)+2 := by positivity
      rw [show l+(r+1) = l+r+1 by omega]
      apply mul_left_cancel₀ (mul_ne_zero hp.ne' hp'.ne')
      rw [h]
      rw [show D (l+r+1) = degreeMultiplier l (((l+r : ℕ) : ℝ)+1) by
        simp [D]]
      dsimp only [D]
      linear_combination -C * hd
  have hEq : B =ᶠ[atTop] fun r => C * D r := by
    filter_upwards [eventually_ge_atTop l] with r hr
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
    exact hCompare s
  have hBT := zonalAverage_tendsto e hY.continuous
  have hDT := (degreeMultiplier_tendsto l).const_mul C
  have hC : C = Y e.val := by
    exact tendsto_nhds_unique (by simpa only [mul_one] using hDT) (hBT.congr' hEq)
  change B m = Y e.val * D m
  by_cases hm : l ≤ m
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [hCompare, hC]
  · have hml := lt_of_not_ge hm
    rw [hZero m hml, show D m = 0 from degreeMultiplier_zero hml, mul_zero]

theorem zonalMoment_modes (e : Angle) (l : ℕ) (i : Fin (2*l+1)) (m : ℕ) :
    (∫ n : Angle, modes.Y l i n.val * zonalCoordinate e.val n.val ^ m ∂solid) =
      (4*Real.pi/((m : ℝ)+1)) * (modes.Y l i e.val * degreeMultiplier l m) := by
  have h := zonalAverage_modes e l i m
  unfold zonalAverage at h
  have hpi : 4*Real.pi ≠ 0 := by positivity
  have hm : (m : ℝ)+1 ≠ 0 := by positivity
  have hCancel : (((m : ℝ)+1)/(4*Real.pi)) * (4*Real.pi/((m : ℝ)+1)) = 1 := by
    field_simp
  apply mul_left_cancel₀ (div_ne_zero hm hpi)
  rw [h, ← mul_assoc, hCancel, one_mul]

end QG.Scalar.Measurements.Area.Cone
