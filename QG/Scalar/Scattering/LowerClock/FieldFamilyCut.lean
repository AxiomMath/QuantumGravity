import QG.Scalar.Scattering.Transport.FieldFamilies
import QG.Scalar.Scattering.Radial.FockRadialAssembly
import QG.Scalar.Scattering.LowerClock.LowerClockGate
import QG.Scalar.Scattering.LowerClock.LowerClockTotalAction

/-! Bounds and diagonal cutoffs for finite field phase families. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical

open private fibrePhase_norm from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate

variable {c : Constants}

private theorem fieldEnergy_family_norm_le (x : Realized c) {k : ℕ} (e : FieldEnergy c k)
    (v : x.H.E) (t : ℝ) : ‖e.family x v t‖ ≤ ‖v‖ := by
  let w := e.family x v t
  have hw (l : ℕ) (hl : l ≠ k) :
      (sectorInner (x.F.wave l w) (x.F.wave l w)).re = 0 := by
    rw [sectorInner_congr (e.other x v t hl) (e.other x v t hl)]
    simp [sectorInner]
  have hdiag :
      (sectorInner (x.F.wave k w) (x.F.wave k w)).re =
        (sectorInner (x.F.wave k v) (x.F.wave k v)).re := by
    rw [sectorInner_diag_re, sectorInner_diag_re]
    apply integral_congr_ae
    filter_upwards [(fieldSectorPhase_wave x e.measurable e.symm t v).1] with q hq
    change x.F.wave k w q = cis (-(t / c.hbar) * e.value q) • x.F.wave k v q at hq
    simp only [hq, Pi.smul_apply, norm_smul, fibrePhase_norm, one_mul]
  have hsq : ‖w‖ ^ 2 = (sectorInner (x.F.wave k v) (x.F.wave k v)).re := by
    rw [← (fock_sector_diagonal_hasSum x.F w).tsum_eq, tsum_eq_single k hw, hdiag]
  have hsum := fock_sector_diagonal_hasSum x.F v
  apply le_of_sq_le_sq _ (norm_nonneg v)
  rw [hsq, ← hsum.tsum_eq]
  exact hsum.summable.le_tsum k (fun l _ => sectorInner_diag_nonneg (x.F.wave l v))

/-- A finite field phase family is bounded in norm for all real times. -/
theorem fieldFamilies_bounded {x : Realized c} {u : ℝ → x.H.E}
    (hu : u ∈ fieldFamilies x) : ∃ C : ℝ, ∀ t, ‖u t‖ ≤ C := by
  unfold fieldFamilies at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k, e, v, rfl⟩ := hu
    exact ⟨‖v‖, fieldEnergy_family_norm_le x e v⟩
  | zero =>
    exact ⟨0, fun _ => by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨C, hC⟩ := hu
    obtain ⟨D, hD⟩ := hv
    exact ⟨C + D, fun t => (norm_add_le (u t) (v t)).trans (add_le_add (hC t) (hD t))⟩
  | smul z u _ hu =>
    obtain ⟨C, hC⟩ := hu
    refine ⟨‖z‖ * C, fun t => ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg z)

/-- An operator acting as a scalar on each shell wave preserves the phase span. -/
theorem fieldFamilies_diagonal (x : Realized c) (T : Op x.H)
    (h : ∀ n, ∃ a : Shell n → ℂ, ∀ v,
      x.F.wave n (T v) =ᵐ[volume] fun q => a q • x.F.wave n v q) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) T := by
  apply FieldAction.families
  intro k e v
  have heq : (fun t => T (e.family x v t)) = e.family x (T v) := by
    funext t
    apply wave_extensionality x.F
    intro n
    obtain ⟨a, ha⟩ := h n
    by_cases hn : n = k
    · subst n
      filter_upwards [ha (e.family x v t),
        (fieldSectorPhase_wave x e.measurable e.symm t v).1,
        (fieldSectorPhase_wave x e.measurable e.symm t (T v)).1, ha v]
        with q hleft hv hright hT
      change x.F.wave k (e.family x (T v) t) q =
        cis (-(t / c.hbar) * e.value q) • x.F.wave k (T v) q at hright
      change x.F.wave k (e.family x v t) q =
        cis (-(t / c.hbar) * e.value q) • x.F.wave k v q at hv
      rw [hleft, hv, hright, hT, smul_smul, smul_smul, mul_comm (a q)]
    · filter_upwards [ha (e.family x v t), e.other x v t hn, e.other x (T v) t hn]
        with q hleft hv hright
      simp only [hleft, hv, hright, Pi.zero_apply, smul_zero]
  rw [heq]
  exact fieldClose_base out (e.mem x (T v))

theorem fieldFamilies_cut (x : Realized c) (B : ℝ) (N : ℕ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (LowerClock.cut x B N) := by
  classical
  apply fieldFamilies_diagonal
  intro n
  refine ⟨fun q => if n ∈ Finset.Icc 2 N ∧ (freeTotal c.hbar q).1 ∈
    LowerClock.energySlice c B n then 1 else 0, fun v => ?_⟩
  filter_upwards [LowerClock.cut_wave x B N n v] with q hq
  rw [hq]
  split_ifs <;> simp

theorem fieldFamilies_gate (x : Realized c) (B : ℝ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (LowerClock.gate x B) := by
  classical
  apply fieldFamilies_diagonal
  intro n
  refine ⟨fun q => if 2 ≤ n ∧ (freeTotal c.hbar q).1 ∈
    LowerClock.energySlice c B n then 1 else 0, fun v => ?_⟩
  filter_upwards [LowerClock.gate_wave x B n v] with q hq
  rw [hq]
  split_ifs <;> simp

theorem fieldFamilies_number (x : Realized c) (N : ℕ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (x.F.number.P (Iic (N : ℝ))) := by
  classical
  apply fieldFamilies_diagonal
  intro n
  refine ⟨fun _ => if (n : ℝ) ∈ Iic (N : ℝ) then 1 else 0, fun v => ?_⟩
  filter_upwards [x.F.count (Iic (N : ℝ)) measurableSet_Iic n v] with q hq
  rw [hq]
  split_ifs <;> simp

theorem fieldFamilies_low (x : Realized c) (B : ℝ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (LowerClock.low x B) := by
  classical
  apply fieldFamilies_diagonal
  intro n
  refine ⟨fun q => if (freeTotal c.hbar q).1 ∈ Ioo 0 B then 1 else 0, fun v => ?_⟩
  filter_upwards [energy_wave x (measurableSet_Ioo (a := (0 : ℝ)) (b := B)) n v] with q hq
  rw [LowerClock.low, hq]
  split_ifs <;> simp

end QG.Scalar.Scattering
