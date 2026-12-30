import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateStageCapacity

/-! A monotone diagonal choice of stage with uniform control across a factor-four window. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Binding.PrivateSlowStage

open QG.Canonical.BindingRanges (scale)

/-- Impose each stage's starting floor and space successive floors far enough
apart that a factor-four increase of the index crosses at most one. -/
theorem exists_stage (start : ℕ → ℕ) :
    ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧ (∀ m, 0 < k m) ∧
      (∀ᶠ m : ℕ in atTop, start (k m) ≤ m ∧ k m ≤ m ∧
        ∀ j : ℕ, j ≤ 4*m → k j ≤ k m + 1) := by
  let F : ℕ → ℕ := Nat.rec 0 fun n prev => max (start (n+1)) (4*prev+1)
  have hstep (n : ℕ) : 4*F n + 1 ≤ F (n+1) := le_max_right _ _
  have hindex (n : ℕ) : n ≤ F n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have h := hstep n
      omega
  have hmonoF : Monotone F := monotone_nat_of_le_succ fun n => by
    have h := hstep n
    omega
  have hex (m : ℕ) : ∃ n : ℕ, m < F (n+2) :=
    ⟨m, (show m < m + 2 by omega).trans_le (hindex _)⟩
  let k (m : ℕ) := Nat.find (hex m) + 1
  have hcut (m : ℕ) : m < F (k m + 1) := Nat.find_spec (hex m)
  refine ⟨k, ?_, ?_, fun m => Nat.succ_pos _, ?_⟩
  · intro m j hmj
    have h := Nat.find_min' (hex m) (hmj.trans_lt (Nat.find_spec (hex j)))
    exact Nat.add_le_add_right h 1
  · refine tendsto_atTop_atTop.mpr (fun n => ⟨F n, ?_⟩)
    intro m hm
    by_contra! h
    have hle : k m + 1 ≤ n := by omega
    exact (not_lt_of_ge hm) ((hcut m).trans_le (hmonoF hle))
  · filter_upwards [eventually_ge_atTop (F 1)] with m hm
    have hfloor : F (k m) ≤ m := by
      change F (Nat.find (hex m) + 1) ≤ m
      rcases he : Nat.find (hex m) with _ | t
      · exact hm
      · have ht : t < Nat.find (hex m) := by omega
        exact le_of_not_gt (Nat.find_min (hex m) ht)
    have hstart : start (k m) ≤ F (k m) := le_max_left _ _
    refine ⟨hstart.trans hfloor, (hindex _).trans hfloor, ?_⟩
    intro j hj
    have hsafe : j < F (k m + 1 + 1) := by
      have hu := hcut m
      have hs := hstep (k m + 1)
      omega
    have h := Nat.find_min' (hex j) hsafe
    exact Nat.add_le_add_right h 1

private theorem tendsto_inv_stage {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun m : ℕ => (k m : ℝ)⁻¹) atTop (𝓝 0) := by
  have hcast : Tendsto (fun m : ℕ => (k m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  exact hcast.inv_tendsto_atTop

/-- Every positive divergent stage gives the limiting normalized entropy
of the exact floored stage radix. -/
theorem tendsto_log_radix {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (hkpos : ∀ m, 0 < k m) :
    Tendsto (fun m : ℕ => Real.log (PrivateStage.radix (k m) m : ℝ) / (scale m)^2)
      atTop (𝓝 (4*Real.pi)) := by
  have hscale : Tendsto (fun m : ℕ => (scale m)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hround : Tendsto (fun m : ℕ => Real.log 2 / (scale m)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hscale
  have hupper : Tendsto (fun m : ℕ => 4*Real.pi - (k m : ℝ)⁻¹) atTop (𝓝 (4*Real.pi)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_inv_stage hk)
  have hlower : Tendsto (fun m : ℕ => 4*Real.pi - (k m : ℝ)⁻¹ - Real.log 2 / (scale m)^2)
      atTop (𝓝 (4*Real.pi)) := by
    simpa only [sub_zero] using hupper.sub hround
  refine hlower.squeeze' hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have h := (PrivateStageCapacity.log_deficit_bounds (hkpos m) hm).2
    linarith only [h]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have h := (PrivateStageCapacity.log_deficit_bounds (hkpos m) hm).1
    linarith only [h]

/-- The entropy margin used in the uniform row-capacity bound tends to zero. -/
theorem tendsto_slack {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun m : ℕ => 3*(k m : ℝ)⁻¹) atTop (𝓝 0) := by
  simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_inv_stage hk)


end QG.Scalar.Binding.PrivateSlowStage
