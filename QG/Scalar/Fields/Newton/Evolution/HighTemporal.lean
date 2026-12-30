import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadSequence

/-! Lower fitted time projections from the centered broad-ball graph. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private theorem high_temporal_control {H : Hilbert} (A : Spectral H Four)
    {a b d : ℝ} (hb : 0 < b) (hd : d+b ≤ a) {x g : H.E}
    (hg : Graph (A.mult fun p => (p.1 : ℂ)) x g) :
    let P := A.P {p | p.1 < d}
    ‖P x‖ ≤ b⁻¹ * ‖P (g-a • x)‖ ∧ ‖P (d • x-g)‖ ≤ ‖P (g-a • x)‖ := by
  intro P
  let B : Set Four := {p | p.1 < d}
  let T (p : Four) : ℂ := p.1
  let G (p : Four) : ℂ := (p.1-a : ℝ)
  let F (p : Four) : ℂ := (d-p.1 : ℝ)
  have hB : MeasurableSet B := measurableSet_lt measurable_fst measurable_const
  have hT : Measurable T := measurable_fst.complex_ofReal
  have hG : Measurable G := (measurable_fst.sub_const a).complex_ofReal
  have hF : Measurable F := (measurable_const.sub measurable_fst).complex_ofReal
  have hCenter : Graph (A.mult G) x (g-a • x) := by
    have h := graphAdd hT measurable_const hg (graphConst A x ((-a : ℝ) : ℂ))
    have hEq : T + (fun _ : Four => ((-a : ℝ) : ℂ)) = G := by
      funext p
      simp [T, G, sub_eq_add_neg]
    rw [hEq] at h
    simpa only [Complex.coe_smul, neg_smul, ← sub_eq_add_neg] using h
  have hDefect : Graph (A.mult F) x (d • x-g) := by
    have h := graphAdd measurable_const (hT.const_smul (-1 : ℂ)) (graphConst A x (d : ℂ))
      (graphSmul hT hg (-1))
    have hEq : (fun _ : Four => (d : ℂ)) + (-1 : ℂ) • T = F := by
      funext p
      simp [T, F, sub_eq_add_neg]
    rw [hEq] at h
    simpa only [Complex.coe_smul, neg_one_smul, ← sub_eq_add_neg] using h
  have hPCenter : Graph (A.mult (ind B * G)) x (P (g-a • x)) := by
    simpa only [boundedInd _ hB] using boundedAfterGraph hG (indBB hB) hCenter
  have hPDefect : Graph (A.mult (ind B * F)) x (P (d • x-g)) := by
    simpa only [boundedInd _ hB] using boundedAfterGraph hF (indBB hB) hDefect
  have hCut (p : Four) :
      ‖ind B p‖ ≤ b⁻¹ * ‖(ind B * G) p‖ ∧ ‖(ind B * F) p‖ ≤ ‖(ind B * G) p‖ := by
    by_cases hp : p ∈ B
    · have hp' : p.1 < d := hp
      have hda : d ≤ a := by linarith
      have hG₀ : p.1-a ≤ 0 := sub_nonpos.mpr (hp'.le.trans hda)
      have hF₀ : 0 ≤ d-p.1 := sub_nonneg.mpr hp'.le
      simp only [Pi.mul_apply, show ind B p = 1 by simp [ind, hp], one_mul, norm_one, G, F,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hG₀, abs_of_nonneg hF₀]
      constructor
      · rw [← div_eq_inv_mul, le_div_iff₀ hb, one_mul]
        linarith
      · linarith
    · simp [Pi.mul_apply, show ind B p = 0 by simp [ind, hp]]
  obtain ⟨z, hz, hzN⟩ := graphOfDomination (indBB hB).1 ((indBB hB).1.mul hG)
    hPCenter (inv_nonneg.mpr hb.le) (Eventually.of_forall fun p => (hCut p).1)
  obtain ⟨w, hw, hwN⟩ := graphOfDomination ((indBB hB).1.mul hF) ((indBB hB).1.mul hG)
    hPCenter zero_le_one (Eventually.of_forall fun p => by simpa only [one_mul] using (hCut p).2)
  rw [graphUnique hz (graphBounded A (indBB hB) x), boundedInd A hB] at hzN
  rw [graphUnique hw hPDefect, one_mul] at hwN
  exact ⟨hzN, hwN⟩

private theorem high_temporal_projection_bound {H : Hilbert} (A : Spectral H Four)
    (d : ℝ) {x y : H.E} {ε : ℝ} (h : ‖x-y‖ ≤ ε) :
    let P := A.P {p | p.1 < d}
    ‖P x‖ ≤ ε + ‖P y‖ := by
  intro P
  have h₁ : ‖P x-P y‖ ≤ ε := by
    rw [← map_sub]
    exact (Events.contract ⟨A.P, A.unit, A.symm, A.inter⟩
      (measurableSet_lt measurable_fst measurable_const) (x-y)).trans h
  calc
    ‖P x‖ = ‖P x - P y + P y‖ := by rw [sub_add_cancel]
    _ ≤ ‖P x - P y‖ + ‖P y‖ := norm_add_le _ _
    _ ≤ ε + ‖P y‖ := add_le_add h₁ le_rfl

private theorem high_temporal_gain {l D : ℝ} (hl : 1 ≤ l) (hLarge : 2 ≤ l^(3/20:ℝ))
    (hD : 0 ≤ D) (j : ℕ) :
    (l^(9/10:ℝ))⁻¹ * ((l^j)⁻¹ * D + l^(-(j:ℝ)/4) * (l^(1/2:ℝ)*D)) ≤
      l^(-((j+1:ℕ):ℝ)/4) * D := by
  have hl' := zero_lt_one.trans_le hl
  have hExponent : -(j:ℝ) ≤ -(j:ℝ)/4+1/2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hWeak : (l^j)⁻¹ * D ≤ l^(-(j:ℝ)/4+1/2) * D := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hl'.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hl hExponent) hD
  have hProduct : l^(-(j:ℝ)/4) * (l^(1/2:ℝ)*D) = l^(-(j:ℝ)/4+1/2) * D := by
    rw [← mul_assoc, ← Real.rpow_add hl']
  have hCombined : (l^(9/10:ℝ))⁻¹ * l^(-(j:ℝ)/4+1/2) = l^(-(j:ℝ)/4-2/5) := by
    rw [← Real.rpow_neg hl'.le, ← Real.rpow_add hl']
    congr 1
    ring
  calc
    _ ≤ (l^(9/10:ℝ))⁻¹ * (l^(-(j:ℝ)/4+1/2)*D + l^(-(j:ℝ)/4+1/2)*D) :=
      mul_le_mul_of_nonneg_left (add_le_add hWeak hProduct.le) (by positivity)
    _ = 2 * l^(-(j:ℝ)/4-2/5) * D := by rw [← hCombined]; ring
    _ ≤ l^(3/20:ℝ) * l^(-(j:ℝ)/4-2/5) * D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLarge (by positivity)) hD
    _ = _ := by rw [← Real.rpow_add hl']; congr 2; push_cast; ring

/-- Iteration on the same frame gives rapidly small lower projections of
the column and of the signed distance from the lower spectral threshold. -/
theorem high_temporal_cut {c : Constants} (A : Spectral completedHilbert Four)
    (U : ℕ → Unitary completedHilbert completedHilbert) {a L R : ℕ → ℝ}
    (hL : Tendsto L atTop atTop)
    (step : ∀ (D : ℕ → ℝ) (v : ℕ → completedHilbert.E),
      BroadInputs (base c) L R D v → ∀ k : ℕ,
        ∃ w : ℕ → completedHilbert.E,
          BroadInputs (base c) L R (fun n => L n^(1/2:ℝ)*D n) w ∧
            ∀ᶠ n in atTop, ∃ g, Graph (A.mult fun p => (p.1 : ℂ)) (U n (v n)) g ∧
              ‖(g-a n • U n (v n))-U n (w n)‖ ≤ (L n^k)⁻¹*D n) :
    ∀ (D : ℕ → ℝ) (v : ℕ → completedHilbert.E), BroadInputs (base c) L R D v →
      ∀ k : ℕ, ∀ᶠ n in atTop, ∀ d : ℝ, d+L n^(9/10:ℝ) ≤ a n →
        ∀ g, Graph (A.mult fun p => (p.1 : ℂ)) (U n (v n)) g →
          let P := A.P {p | p.1 < d}
          ‖P (U n (v n))‖ ≤ (L n^k)⁻¹*D n ∧
            ‖P (d • U n (v n)-g)‖ ≤ (L n^k)⁻¹*D n := by
  have hLarge : ∀ᶠ n in atTop, 2 ≤ L n^(3/20:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/20)).comp hL).eventually_ge_atTop 2
  have bound (j : ℕ) (D : ℕ → ℝ) (v : ℕ → completedHilbert.E)
      (hv : BroadInputs (base c) L R D v) :
      ∀ᶠ n in atTop, ∀ d : ℝ, d+L n^(9/10:ℝ) ≤ a n →
        ‖A.P {p | p.1 < d} (U n (v n))‖ ≤ L n^(-(j:ℝ)/4)*D n := by
    induction j generalizing D v with
    | zero =>
      filter_upwards [hv.1] with n hRange
      intro d _
      have hNorm : ‖A.P {p | p.1 < d} (U n (v n))‖ ≤ D n := calc
        _ ≤ ‖U n (v n)‖ := Events.contract ⟨A.P, A.unit, A.symm, A.inter⟩
          (measurableSet_lt measurable_fst measurable_const) (U n (v n))
        _ = ‖v n‖ := (U n).norm_map _
        _ ≤ D n := hRange.2.2
      simpa only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_mul] using hNorm
    | succ j ih =>
      obtain ⟨w, hw, hMove⟩ := step D v hv j
      filter_upwards [hv.1, hMove, ih _ w hw, hL.eventually_ge_atTop 1, hLarge]
        with n hRange hMove hTail hl hBig
      intro d hd
      obtain ⟨g, hg, hgN⟩ := hMove
      have hb := Real.rpow_pos_of_pos (zero_lt_one.trans_le hl) (9/10:ℝ)
      have hControl := (high_temporal_control A hb hd hg).1
      have hNext := (high_temporal_projection_bound A d hgN).trans
        (add_le_add le_rfl (hTail d hd))
      exact (hControl.trans (mul_le_mul_of_nonneg_left hNext (inv_nonneg.mpr hb.le))).trans
        (high_temporal_gain hl hBig ((norm_nonneg _).trans hRange.2.2) j)
  intro D v hv k
  let j := 4*(k+1)+2
  obtain ⟨w, hw, hMove⟩ := step D v hv (k+1)
  filter_upwards [hv.1, hMove, bound (4*k) D v hv, bound j _ w hw, hL.eventually_ge_atTop 2]
    with n hRange hMove hFirst hTail hl
  intro d hd g hg P
  obtain ⟨g', hg', hgN⟩ := hMove
  have hEq := graphUnique hg hg'
  have hl' : 0 < L n := (by norm_num : (0 : ℝ) < 2).trans_le hl
  have hb := Real.rpow_pos_of_pos hl' (9/10:ℝ)
  have hFirstEq : -((4*k:ℕ):ℝ)/4 = -(k:ℝ) := by push_cast; ring
  have hMain : ‖P (U n (v n))‖ ≤ (L n^k)⁻¹*D n := by
    simpa only [hFirstEq, Real.rpow_neg hl'.le, Real.rpow_natCast] using hFirst d hd
  have hExponent : -(j:ℝ)/4+1/2 = -((k+1:ℕ):ℝ) := by dsimp only [j]; push_cast; ring
  have hTailEq : L n^(-(j:ℝ)/4) * (L n^(1/2:ℝ)*D n) = (L n^(k+1))⁻¹ * D n := by
    rw [← mul_assoc, ← Real.rpow_add hl', hExponent, Real.rpow_neg hl'.le, Real.rpow_natCast]
  refine ⟨hMain, ?_⟩
  rw [hEq]
  calc
    _ ≤ ‖P (g'-a n • U n (v n))‖ := (high_temporal_control A hb hd hg').2
    _ ≤ (L n^(k+1))⁻¹*D n + ‖P (U n (w n))‖ := high_temporal_projection_bound A d hgN
    _ ≤ (L n^(k+1))⁻¹*D n + (L n^(k+1))⁻¹*D n :=
      add_le_add le_rfl ((hTail d hd).trans_eq hTailEq)
    _ = 2 * ((L n^(k+1))⁻¹*D n) := by ring
    _ ≤ L n * ((L n^(k+1))⁻¹*D n) := mul_le_mul_of_nonneg_right hl
      (mul_nonneg (inv_nonneg.mpr (pow_nonneg hl'.le _)) ((norm_nonneg _).trans hRange.2.2))
    _ = (L n^k)⁻¹*D n := by rw [pow_succ]; field_simp

end QG.Scalar.Fields
