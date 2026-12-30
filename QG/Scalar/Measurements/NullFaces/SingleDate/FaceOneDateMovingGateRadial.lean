import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCollarPotentialTail
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Derivative costs of both ramps of the literal binding frequency gate. -/

noncomputable section

open Filter Set Metric QG.ScalarModel
open scoped BigOperators ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding.PressureFillingSemiclassical (radialGate radialGate_support)
private theorem compact_derivative_bound {S : Set Space3} (hS : IsCompact S)
    {f : Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ r ≤ m, ∀ z ∈ S, ‖iteratedFDeriv ℝ r f z‖ ≤ C := by
  have hb (r : ℕ) : ∃ A : ℝ, ∀ z ∈ S, ‖iteratedFDeriv ℝ r f z‖ ≤ A := by
    obtain ⟨A, hA⟩ := hS.bddAbove_image
      (hf.continuous_iteratedFDeriv (by simp : (r : ℕ∞ω) ≤ ∞)).norm.continuousOn
    exact ⟨A, fun z hz => hA (mem_image_of_mem _ hz)⟩
  choose A hA using hb
  let C := ∑ r ∈ Finset.range (m + 1), max 0 (A r)
  have hnonneg (r : ℕ) : 0 ≤ max 0 (A r) := le_max_left _ _
  refine ⟨C, Finset.sum_nonneg (fun r _ => hnonneg r), ?_⟩
  intro r hr z hz
  exact (hA r z hz).trans ((le_max_right 0 (A r)).trans
    (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))))

private theorem bump_argument_derivative {q : Space3 → ℝ} (hq : ContDiff ℝ ∞ q)
    (a : ℝ) {w : ℝ} (hw : 0 < w) {r : ℕ} (hr : 1 ≤ r) (z : Space3) :
    ‖iteratedFDeriv ℝ r (fun x => (q x - a) / w) z‖ =
      w⁻¹ * ‖iteratedFDeriv ℝ r q z‖ := by
  let f : Space3 → ℝ := fun x => q x - a
  have hq' : ContDiff ℝ r q := hq.of_le (by simp)
  have hf : ContDiff ℝ r f := hq'.sub contDiff_const
  have hEq : (fun x => (q x - a) / w) = w⁻¹ • f := by
    funext x
    change (q x - a) / w = w⁻¹ * (q x - a)
    rw [div_eq_mul_inv, mul_comm]
  have hsub : iteratedFDeriv ℝ r f z = iteratedFDeriv ℝ r q z := by
    change iteratedFDeriv ℝ r (q - fun _ => a) z = _
    rw [iteratedFDeriv_sub_apply hq'.contDiffAt contDiffAt_const,
      iteratedFDeriv_const_of_ne (by omega : r ≠ 0), Pi.zero_apply, sub_zero]
  rw [hEq, iteratedFDeriv_const_smul_apply hf.contDiffAt, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hw.le), hsub]

private theorem scaled_mul_derivative {F : Type*} [NormedRing F] [NormedAlgebra ℝ F]
    {f g : Space3 → F} (z : Space3) {n : ℕ} {S : Set Space3}
    (hS : IsOpen S) (hz : z ∈ S) (hf : ContDiffOn ℝ n f S) (hg : ContDiffOn ℝ n g S)
    {A B ρ : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hF : ∀ j ≤ n, ‖iteratedFDeriv ℝ j f z‖ ≤ A * ρ^j)
    (hG : ∀ j ≤ n, ‖iteratedFDeriv ℝ j g z‖ ≤ B * ρ^j) :
    ‖iteratedFDeriv ℝ n (fun x => f x * g x) z‖ ≤ ((2 : ℝ)^n * A * B) * ρ^n := by
  have hx := norm_iteratedFDerivWithin_mul_le hf hg hS.uniqueDiffOn hz le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ hS hz] at hx
  refine hx.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * ρ^i) * (B * ρ^(n-i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      gcongr
      · exact hF i hin
      · exact hG (n-i) (Nat.sub_le _ _)
    _ = _ := by
      calc
        _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B * ρ^n) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          rw [show ρ^n = ρ^i * ρ^(n-i) by rw [← pow_add, Nat.add_sub_of_le hin]]
          ring
        _ = _ := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
          ring

private theorem transition_jet_bounded (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x : ℝ,
      ‖iteratedFDeriv ℝ n Real.smoothTransition x‖ ≤ C := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hK : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨C, hC⟩ := hK.bddAbove_image
    (hs.continuous_iteratedFDeriv (by simp : (n : ℕ∞ω) ≤ ∞)).norm.continuousOn
  refine ⟨max 1 C, zero_le_one.trans (le_max_left _ _), fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hC (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  simp only [mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · have heq : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      (gt_mem_nhds hx).mono fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
    rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds]
    cases n <;> simp
  · have heq : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      (lt_mem_nhds hx).mono fun y hy => Real.smoothTransition.one_of_one_le hy.le
    rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds]
    cases n with
    | zero => simp
    | succ n =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, norm_zero]
      exact zero_le_one.trans (le_max_left _ _)

private theorem transition_jet_bounded_up_to (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ i ≤ m, ∀ x : ℝ,
      ‖iteratedFDeriv ℝ i Real.smoothTransition x‖ ≤ C := by
  choose C hC hc using transition_jet_bounded
  let D := ∑ i ∈ Finset.range (m + 1), C i
  refine ⟨D, Finset.sum_nonneg (fun i _ => hC i), fun i hi x => ?_⟩
  exact (hc i x).trans (Finset.single_le_sum (fun j _ => hC j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

private theorem transition_ramp_jet_bound {q : Space3 → ℝ} (hq : ContDiff ℝ ∞ q)
    {S : Set Space3} (hS : IsCompact S) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ a : ℝ, ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ n ≤ m, ∀ x ∈ S,
      ‖iteratedFDeriv ℝ n (fun p => Real.smoothTransition ((q p - a) / d)) x‖ ≤
        C * (d⁻¹)^n := by
  obtain ⟨B, hB, hQ⟩ := compact_derivative_bound hS hq m
  obtain ⟨D, hD, hTransition⟩ := transition_jet_bounded_up_to m
  let A := max 1 B
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨(m.factorial : ℝ) * D * A^m, by positivity, ?_⟩
  intro a d hd hd₁ n hn x hx
  let g : Space3 → ℝ := fun p => (q p - a) / d
  have hg : ContDiff ℝ ∞ g := (hq.sub contDiff_const).div_const d
  have hd' : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr hd₁
  have hScale : 1 ≤ A * d⁻¹ := one_le_mul_of_one_le_of_one_le hA hd'
  have hInner (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i g x‖ ≤ (A * d⁻¹)^i := by
    change ‖iteratedFDeriv ℝ i (fun p => (q p - a) / d) x‖ ≤ _
    rw [bump_argument_derivative hq a hd hi]
    calc
      _ ≤ d⁻¹ * B := mul_le_mul_of_nonneg_left (hQ i (hin.trans hn) x hx) (by positivity)
      _ ≤ A * d⁻¹ := by
        rw [mul_comm A]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      _ ≤ _ := by simpa only [pow_one] using pow_le_pow_right₀ hScale hi
  change ‖iteratedFDeriv ℝ n (Real.smoothTransition ∘ g) x‖ ≤ _
  calc
    _ ≤ (n.factorial : ℝ) * D * (A * d⁻¹)^n :=
      norm_iteratedFDeriv_comp_le Real.smoothTransition.contDiff hg (by simp) x
        (fun i hin => hTransition i (hin.trans hn) (g x)) hInner
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc]
      gcongr

/-- Both radial factors of the actual gate retain the same derivative scale, with constants
chosen before the moving lower edge. -/
theorem oneDate_movingRadialGate_jet (u : ℝ) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 0 < L → L ≤ 1 → ∀ n ≤ m, ∀ k : Space3, ‖k‖ ≤ 2*u →
      ‖iteratedFDeriv ℝ n (fun p : Space3 => radialGate (L/2) (2*u) (L^2/2) ‖p‖) k‖ ≤
        C * ((L^2/2)⁻¹)^n := by
  let S := closedBall (0 : Space3) (2*u)
  let q : Space3 → ℝ := fun p => ‖p‖^2
  have hq : ContDiff ℝ ∞ q := contDiff_norm_sq ℝ
  obtain ⟨A, hA, hLow⟩ := transition_ramp_jet_bound hq (isCompact_closedBall (0 : Space3) (2*u)) m
  obtain ⟨B, hB, hHigh⟩ := transition_ramp_jet_bound hq.neg (isCompact_closedBall (0 : Space3) (2*u)) m
  refine ⟨(2 : ℝ)^m * A * B, by positivity, ?_⟩
  intro L hL hL₁ n hn k hk
  let d := L^2/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hd₁ : d ≤ 1 := by
    dsimp [d]
    nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hL₁)]
  have hkS : k ∈ S := by simpa [S, dist_zero_right] using hk
  let lo : Space3 → ℝ := fun p => Real.smoothTransition ((q p - (L/2)^2) / d)
  let hi : Space3 → ℝ := fun p => Real.smoothTransition ((-q p - (-(2*u)^2)) / d)
  have hlo : ContDiff ℝ ∞ lo := Real.smoothTransition.contDiff.comp ((hq.sub contDiff_const).div_const d)
  have hhi : ContDiff ℝ ∞ hi := Real.smoothTransition.contDiff.comp ((hq.neg.sub contDiff_const).div_const d)
  have hEq : (fun p : Space3 => radialGate (L/2) (2*u) (L^2/2) ‖p‖) = (fun p => lo p * hi p) := by
    funext p
    unfold radialGate lo hi q d
    congr 3
    ring
  rw [hEq]
  refine (scaled_mul_derivative k isOpen_univ (mem_univ _) (hlo.contDiffOn.of_le (by simp))
    (hhi.contDiffOn.of_le (by simp)) hA hB (by positivity)
    (fun i hi' => hLow ((L/2)^2) hd hd₁ i (hi'.trans hn) k hkS)
    (fun i hi' => hHigh (-(2*u)^2) hd hd₁ i (hi'.trans hn) k hkS)).trans ?_
  gcongr
  norm_num

end QG.Scalar.Laboratory
