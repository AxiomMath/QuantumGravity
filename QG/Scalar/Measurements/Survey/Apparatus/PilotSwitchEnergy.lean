import QG.Scalar.Measurements.Survey.Apparatus.PilotMeshConvergence
import QG.Scalar.Measurements.Survey.Apparatus.NativePilotSwitchForm

/-! Energy on the original installed flight from autonomous freezing. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Interval Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission
open QG.ScalarModel QG.Recognition QG.Canonical.Stations

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}

private theorem pilotSwitch_selfAdjoint {H : Hilbert} {V : ℝ → Op H} {s b t : ℝ}
    (trace : SwitchTrace V s b) (ht : t ∈ Icc s b) :
    IsSelfAdjoint (V t) := by
  have hi : IntervalIntegrable (deriv V) volume s t := by
    apply trace.finite.mono_set
    rw [uIcc_of_le ht.1, uIcc_of_le trace.ordered]
    exact Icc_subset_Icc_right ht.2
  let S : Op H →L[ℝ] Op H := (starL ℝ).toContinuousLinearMap
  have he : ∀ᵐ u ∂volume.restrict (uIoc s t), S (deriv V u) = deriv V u := by
    have hsub : uIoc s t ⊆ Icc s b := by
      rw [uIoc_of_le ht.1]
      exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hae : ∀ᵐ u ∂volume.restrict (uIoc s t), IsSelfAdjoint (deriv V u) :=
      ae_mono (Measure.restrict_mono_set volume hsub) trace.symmetric
    exact hae.mono fun u hu => hu.star_eq
  have hv := trace.primitive t ht
  rw [trace.endpoints.1, sub_zero] at hv
  change S (V t) = V t
  rw [hv, ← S.intervalIntegral_comp_comm hi]
  exact intervalIntegral.integral_congr_ae_restrict he

private theorem pilotArm_force_nonneg (a : Arm w L) (j : Fin a.P) {t : ℝ}
    (trace : SwitchTrace (a.H j) (L*a.start) (L*a.stop))
    (ht : t ∈ Icc (L*a.start) (L*a.stop)) : 0 ≤ a.H j t := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  intro v
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (pilotSwitch_selfAdjoint trace ht)
  have hre := (a.force j t).2 v
  have hRe : 0 ≤ RCLike.re ⟪v, a.H j t v⟫_ℂ := hre
  refine ⟨hsym.coe_re_inner_apply_self v, ?_⟩
  rw [inner_re_symm (𝕜 := ℂ) (a.H j t v) v]
  exact hRe

private theorem pilotForce_jump_le {H : Hilbert} (V W : Op H) (v : H.E) :
    (⟪v, W v⟫_ℂ).re - (⟪v, V v⟫_ℂ).re ≤ ‖W - V‖ * ‖v‖ ^ 2 := by
  rw [← Complex.sub_re, ← inner_sub_right, ← sub_apply]
  calc
    _ ≤ ‖⟪v, (W-V) v⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖v‖ * ‖(W-V) v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖W-V‖ * ‖v‖) := mul_le_mul_of_nonneg_left ((W-V).le_opNorm v) (norm_nonneg v)
    _ = _ := by ring

/-- Autonomous conservation plus each change of frozen force controls the
whole finite product in the bare energy form. -/
theorem pilotArm_mesh_energy (a : Arm w L) (j : Fin a.P) {t : ℝ}
    (trace : SwitchTrace (a.H j) (L*a.start) (L*a.stop))
    (ht : t ∈ Icc (L*a.start) (L*a.stop)) (B : ℕ → ℕ → Spectrum x.H) (n : ℕ)
    (hStep : ∀ k < n+1, (B n k).nonnegative ∧
      ∀ v z, Graph (B n k).operator v z ↔
        Graph x.D.energy.operator v (z - a.H j (pilotMeshDate (L*a.start) t n k) v))
    {v p : x.H.E} (hp : Graph x.D.energy.root v p) :
    ∃ q, Graph x.D.energy.root (pilotMeshColumn B (L*a.start) t n v (n+1)) q ∧
      ‖q‖ ^ 2 ≤ ‖p‖ ^ 2 + (∫ r in (L*a.start)..t, ‖deriv (a.H j) r‖) * ‖v‖ ^ 2 := by
  let s := L*a.start
  let d := pilotMeshDate s t n
  let V := a.H j
  let u := pilotMeshColumn B s t n v
  have hd (k : ℕ) (hk : k ≤ n+1) : d k ∈ Icc s (L*a.stop) :=
    Icc_subset_Icc_right ht.2 (pilotMeshDate_mem ht.1 n k hk)
  have hBudget : ∀ k ≤ n+1, ∃ q, Graph x.D.energy.root (u k) q ∧
      ‖q‖ ^ 2 + (⟪u k, V (d k) (u k)⟫_ℂ).re ≤
        ‖p‖ ^ 2 + (∑ i ∈ Finset.range k, ‖V (d (i+1)) - V (d i)‖) * ‖v‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨p, hp, ?_⟩
        change ‖p‖ ^ 2 + (⟪v, V (pilotMeshDate s t n 0) v⟫_ℂ).re ≤ _
        have hZero : V s = 0 := trace.endpoints.1
        rw [pilotMeshDate_zero, hZero]
        simp
    | succ k ih =>
        intro hk
        have hk' : k < n+1 := hk
        obtain ⟨q, hq, hqN⟩ := ih hk'.le
        obtain ⟨hB, hGraph⟩ := hStep k hk'
        obtain ⟨z, hz, hLaw⟩ := pilotAutonomous_root_law x.D.positive hB (V (d k))
          hGraph c.hbar (pilotMeshWidth s t n) hq
        change Graph x.D.energy.root (u (k+1)) z at hz
        change ‖z‖ ^ 2 + (⟪u (k+1), V (d k) (u (k+1))⟫_ℂ).re =
          ‖q‖ ^ 2 + (⟪u k, V (d k) (u k)⟫_ℂ).re at hLaw
        have hJump := pilotForce_jump_le (V (d k)) (V (d (k+1))) (u (k+1))
        have hNorm : ‖u (k+1)‖ = ‖v‖ := pilotMeshColumn_norm B s t n v (k+1)
        rw [hNorm] at hJump
        refine ⟨z, hz, ?_⟩
        rw [Finset.sum_range_succ, add_mul]
        linarith only [hLaw, hqN, hJump]
  obtain ⟨q, hq, hqN⟩ := hBudget (n+1) le_rfl
  have hPot := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (pilotArm_force_nonneg a j trace (hd (n+1) le_rfl))).re_inner_nonneg_right (u (n+1))
  have hSum := pilotSwitch_mesh_variation trace hd
    (fun k _ => pilotMeshDate_mono ht.1 n (Nat.le_succ k))
  change (∑ i ∈ Finset.range (n+1), ‖V (d (i+1)) - V (d i)‖) ≤
    ∫ r in pilotMeshDate s t n 0..pilotMeshDate s t n (n+1), ‖deriv V r‖ at hSum
  rw [pilotMeshDate_zero, pilotMeshDate_last] at hSum
  exact ⟨q, hq, (le_add_of_nonneg_right hPot).trans
    (hqN.trans (add_le_add_right (mul_le_mul_of_nonneg_right hSum (sq_nonneg _)) _))⟩

/-- An installed switch with its original trace acts on the full bare
energy form domain. The energy increase at a reached time is controlled
by the norm variation up to that time, times the input norm squared. -/
theorem pilotArm_switch_energy (a : Arm w L) (j : Fin a.P) {t : ℝ}
    (trace : SwitchTrace (a.H j) (L*a.start) (L*a.stop))
    (ht : t ∈ Icc (L*a.start) (L*a.stop))
    {v p : x.H.E} (hp : Graph x.D.energy.root v p) :
    ∃ q, Graph x.D.energy.root (a.U j t v) q ∧
      ‖q‖ ^ 2 ≤ ‖p‖ ^ 2 + (∫ r in (L*a.start)..t, ‖deriv (a.H j) r‖) * ‖v‖ ^ 2 := by
  let s := L*a.start
  let V (n k : ℕ) := a.H j (pilotMeshDate s t n k)
  have hExists (n k : ℕ) : ∃ B : Spectrum x.H, k < n+1 →
      (B.nonnegative ∧ (∀ v z, Graph B.operator v z ↔ Graph x.D.energy.operator v (z - V n k v))) ∧
      PilotFrozenDuhamel (V n k) B := by
    by_cases hk : k < n+1
    · have hd := Icc_subset_Icc_right ht.2 (pilotMeshDate_mem ht.1 n k hk.le)
      obtain ⟨B, hB, hGraph, hFreeze⟩ :=
        pilotFrozenDuhamel_exists (V n k) (pilotArm_force_nonneg a j trace hd)
      exact ⟨B, fun _ => ⟨⟨hB, hGraph⟩, hFreeze⟩⟩
    · exact ⟨x.D.energy, fun h => (hk h).elim⟩
  choose B hB using hExists
  have hConv := pilotArm_mesh_convergence a j trace ht B (fun n k hk => (hB n k hk).2) v
  have hVar := intervalIntegral.integral_nonneg (μ := volume) ht.1 (fun r _ => norm_nonneg (deriv (a.H j) r))
  exact pilotRootBound_of_step_limit x.D.energy (add_nonneg (sq_nonneg _)
    (mul_nonneg hVar (sq_nonneg _))) hConv
    (fun n => pilotArm_mesh_energy a j trace ht B n (fun k hk => (hB n k hk).1) hp)

end QG.Scalar.Laboratory.NativePilotAdmission
