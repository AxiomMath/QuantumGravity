import QG.Scalar.Dynamics.Radiation.Profiles.BroadCubic

/-! At the threshold cap, the missed dyads make no contribution to either
choice of mask. The floor for a meeting radius lies below the pruning edge. -/

noncomputable section

open Filter
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- A leg contributing to the strict selector would already exceed a
cap equal to the threshold. -/
private theorem broad_high_zero_at_threshold {c : Constants} {x : Realized c} {h : ℝ}
    {v : x.H.E} (hv : BroadHighCap x h h v) : BroadHighCap x h 0 v := by
  intro m
  filter_upwards [hv m] with k hk σ hσ
  have hNo (i : Fin m) : ¬ h < c.hbar*‖k i‖ := by
    intro hi
    have hLeg : c.hbar*‖k i‖ ≤ ∑ j, if h < c.hbar*‖k j‖ then c.hbar*‖k j‖ else 0 := by
      have hTerm (j : Fin m) : 0 ≤ if h < c.hbar*‖k j‖ then c.hbar*‖k j‖ else 0 := by
        split
        · exact mul_nonneg c.quantum.le (norm_nonneg _)
        · exact le_rfl
      simpa only [ite_eq_left hi] using Finset.single_le_sum (fun j _ => hTerm j) (Finset.mem_univ i)
    exact (hi.trans_le (hLeg.trans (hk σ hσ))).false
  simp only [ite_eq_right (hNo _), Finset.sum_const_zero, le_rfl]

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}

theorem broad_newton_pruned (Y : NewtonRows Z visible Ec δ a) :
    ∀ᶠ l : ℝ in atTop, ∀ {D R : ℝ}, 0 ≤ D → 1 ≤ R → ∀ j masked (I : Finset ℕ),
      (∀ i ∈ I, r (Z.window.d+i) ≤ l^(98/100:ℝ)) →
      ∀ {v}, BroadHighCap (base c) (l^(1/100:ℝ)/l) (l^(1/100:ℝ)*R/l) v →
        ‖broadNewtonSum Y D j masked I v‖ ≤
          (if R = 1 then 0 else l^(-97/100:ℝ)*R^(3/2:ℝ))*‖v‖ := by
  obtain ⟨K,hK,hCost⟩ := broad_dated_cap Y.windows (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2
  filter_upwards [broad_newton_missed Y, broad_radius_price c K hK] with l hMiss hRadius
  intro D R hD hR j masked I hi v hv
  by_cases hOne : R = 1
  · subst R
    let b := l^(1/100:ℝ)/l
    have hv₀ : BroadHighCap (base c) b 0 v := broad_high_zero_at_threshold
      (by simpa only [b, mul_one] using hv)
    have hZero : broadNewtonSum Y D j masked I v = 0 := by
      unfold broadNewtonSum
      erw [sum_apply]
      apply Finset.sum_eq_zero
      intro i hii
      let P : Op completedHilbert := if masked then Y.mask j i else 1
      let S := Z.window.datedShell completedSectors (Y.U D) i
      have hPv : BroadHighCap (base c) b 0 (P v) := by
        cases masked
        · exact hv₀
        · let m (n : ℕ) (k : Shell n) : ℂ :=
            (newtonColourGlobal c W₀ Ec δ a (r j) (r (Z.window.d+i)) (Z.window.J i)).value n k
          exact hv₀.mask m (Y.profiles j i)
      have hs : 1 ≤ r (Z.window.d+i) := one_le_pow₀ (by norm_num)
      have hEdge := (hRadius (R := 1) hs (hi i hii) (Z.window.stage i).1
        (Z.window.stage i).2 le_rfl).1
      have hS : S (P v) = 0 := by
        apply norm_le_zero_iff.mp
        simpa only [zero_div, Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0), mul_zero, zero_mul] using
          hCost hD (show (0:ℝ) ≤ 0 from le_rfl) i hEdge hPv
      change P (S (P v)) = 0
      rw [hS, map_zero]
    simp only [hZero, norm_zero, ite_true, zero_mul, le_rfl]
  · rw [ite_eq_right hOne]
    exact hMiss hD hR j masked I hi hv

theorem broad_meeting_edge (c : Constants) :
    ∀ᶠ l : ℝ in atTop, ∀ k : ℕ, c.mass*r k ≤ 16*l → r k^(2/3:ℝ) ≤ l^(98/100:ℝ) := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually_ge_atTop (16/c.mass)]
    with l hl hLarge k hk
  have hl₀ := zero_lt_one.trans_le hl
  have hr : r k ≤ l^(11/10:ℝ) := calc
    _ ≤ (16/c.mass)*l := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm (r k)]
      exact hk
    _ ≤ l^(1/10:ℝ)*l := mul_le_mul_of_nonneg_right hLarge hl₀.le
    _ = _ := by rw [← Real.rpow_add_one hl₀.ne']; norm_num
  calc
    _ ≤ (l^(11/10:ℝ))^(2/3:ℝ) :=
      Real.rpow_le_rpow (by unfold r; positivity) hr (by norm_num)
    _ = l^(11/15:ℝ) := by rw [← Real.rpow_mul hl₀.le]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)

end QG.Scalar.Dynamics.Radiation
