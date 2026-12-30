import QG.Scalar.Measurements.Survey.Estimation.ApparatusMesh
import QG.Scalar.Measurements.Survey.Apparatus.PilotSwitchEnergy

/-! The positive bounded apparatus drive preserves the full free energy form domain. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Interval Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Canonical.Stations
open QG.Scalar.Laboratory.NativePilotAdmission
open private pilotForce_jump_le from QG.Scalar.Measurements.Survey.Apparatus.PilotSwitchEnergy

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {P : Apparatus x}

/-- Autonomous conservation plus each change of frozen force controls the
whole finite product in the bare energy form. -/
private theorem apparatus_mesh_energy (A : Spectrum P.H) (hA : A.nonnegative)
    {F : ℝ → Op P.H} {a b t : ℝ} (trace : SwitchTrace F a b)
    (hPositive : ∀ r ∈ Icc a b, 0 ≤ F r)
    (ht : t ∈ Icc a b) (B : ℕ → ℕ → Spectrum P.H) (n : ℕ)
    (hStep : ∀ k < n+1, (B n k).nonnegative ∧
      ∀ v z, Graph (B n k).operator v z ↔
        Graph A.operator v (z - F (pilotMeshDate a t n k) v))
    {v p : P.H.E} (hp : Graph A.root v p) :
    ∃ q, Graph A.root (apparatusMeshColumn c.hbar B a t n v (n+1)) q ∧
      ‖q‖ ^ 2 ≤ ‖p‖ ^ 2 + (∫ r in a..t, ‖deriv F r‖) * ‖v‖ ^ 2 := by
  let s := a
  let d := pilotMeshDate s t n
  let V := F
  let u := apparatusMeshColumn c.hbar B s t n v
  have hd (k : ℕ) (hk : k ≤ n+1) : d k ∈ Icc s b :=
    Icc_subset_Icc_right ht.2 (pilotMeshDate_mem ht.1 n k hk)
  have hBudget : ∀ k ≤ n+1, ∃ q, Graph A.root (u k) q ∧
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
        obtain ⟨z, hz, hLaw⟩ := pilotAutonomous_root_law hA hB (V (d k))
          hGraph c.hbar (pilotMeshWidth s t n) hq
        change Graph A.root (u (k+1)) z at hz
        change ‖z‖ ^ 2 + (⟪u (k+1), V (d k) (u (k+1))⟫_ℂ).re =
          ‖q‖ ^ 2 + (⟪u k, V (d k) (u k)⟫_ℂ).re at hLaw
        have hJump := pilotForce_jump_le (V (d k)) (V (d (k+1))) (u (k+1))
        have hNorm : ‖u (k+1)‖ = ‖v‖ := apparatusMeshColumn_norm c.hbar B s t n v (k+1)
        rw [hNorm] at hJump
        refine ⟨z, hz, ?_⟩
        rw [Finset.sum_range_succ, add_mul]
        linarith only [hLaw, hqN, hJump]
  obtain ⟨q, hq, hqN⟩ := hBudget (n+1) le_rfl
  have hPot := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (hPositive _ (hd (n+1) le_rfl))).re_inner_nonneg_right (u (n+1))
  have hSum := pilotSwitch_mesh_variation trace hd
    (fun k _ => pilotMeshDate_mono ht.1 n (Nat.le_succ k))
  change (∑ i ∈ Finset.range (n+1), ‖V (d (i+1)) - V (d i)‖) ≤
    ∫ r in pilotMeshDate s t n 0..pilotMeshDate s t n (n+1), ‖deriv V r‖ at hSum
  rw [pilotMeshDate_zero, pilotMeshDate_last] at hSum
  exact ⟨q, hq, (le_add_of_nonneg_right hPot).trans
    (hqN.trans (add_le_add_right (mul_le_mul_of_nonneg_right hSum (sq_nonneg _)) _))⟩

/-- The positive apparatus switch acts on the full free energy form
domain with energy increase bounded by the accrued variation times the
input norm squared. -/
theorem apparatus_switch_energy (A : Spectrum P.H) (hA : A.nonnegative)
    (hFree : ∀ t, A.bounded (forward c.hbar t) = unitaryOp (P.free t))
    {F : ℝ → Op P.H} {Φ : ℝ → Unitary P.H P.H} {a b t : ℝ}
    (evolved : Evolved P F a b Φ) (trace : SwitchTrace F a b)
    (hPositive : ∀ r ∈ Icc a b, 0 ≤ F r)
    (ht : t ∈ Icc a b)
    {v p : P.H.E} (hp : Graph A.root v p) :
    ∃ q, Graph A.root (Φ t v) q ∧
      ‖q‖ ^ 2 ≤ ‖p‖ ^ 2 + (∫ r in a..t, ‖deriv F r‖) * ‖v‖ ^ 2 := by
  let s := a
  let V (n k : ℕ) := F (pilotMeshDate s t n k)
  have hExists (n k : ℕ) : ∃ B : Spectrum P.H, k < n+1 →
      (B.nonnegative ∧ (∀ v z, Graph B.operator v z ↔ Graph A.operator v (z - V n k v))) ∧
      ApparatusFrozenDuhamel P (V n k) B := by
    by_cases hk : k < n+1
    · have hd := Icc_subset_Icc_right ht.2 (pilotMeshDate_mem ht.1 n k hk.le)
      obtain ⟨B, hB, hGraph, hFreeze⟩ :=
        apparatusFrozenDuhamel_exists A hA hFree (V n k) (hPositive _ hd)
      exact ⟨B, fun _ => ⟨⟨hB, hGraph⟩, hFreeze⟩⟩
    · exact ⟨A, fun h => (hk h).elim⟩
  choose B hB using hExists
  have hConv := apparatus_mesh_convergence evolved hFree trace ht B (fun n k hk => (hB n k hk).2) v
  have hVar := intervalIntegral.integral_nonneg (μ := volume) ht.1 (fun r _ => norm_nonneg (deriv F r))
  exact pilotRootBound_of_step_limit A (add_nonneg (sq_nonneg _)
    (mul_nonneg hVar (sq_nonneg _))) hConv
    (fun n => apparatus_mesh_energy A hA trace hPositive ht B n (fun k hk => (hB n k hk).1) hp)

end QG.Scalar.Measurements.Stations
