import QG.Scalar.Laboratory.Communication.Offers.TrajectoryRows
import QG.Scalar.Laboratory.Dials.LabCircleReachedBranch

/-! Input and row-dependent output paths at the physical dates of one
preset. The squared envelopes are in the form used by the reflected lift. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Laboratory.PresetTable

open ScalarModel Canonical.Timing Recognition
open ScalarModel.Lab (Ordinary Program pilotShift)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ} {ε : ℝ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H} {s : Preset}
  {D : Ordinary E.modes}

local notation "S" => physicalS j

variable {C : Circle D (physicalS j) ε (means E install s) (gates E install s) (slots E install s)}
  {G : ℝ → Unitary x.H x.H} {M R κ : ℝ}

local notation "e" => R * (3 / M) * 5 + κ

/-- Before the opening, the phase-dependent ordinary path starts at the
original shifted input and is compared with the dated displacement of the
gate path. Its norm is exactly that of the unshifted column. -/
theorem pilot_pre_trajectory_bounds (h : PilotTrajectoryControl C G M R κ) (P : Trajectory C)
    (a : Icc (-S) (4 * S)) (v : x.H.E) (hv : v ∈ range (D.V 0)) :
    let f := fun θ => P.U θ a (pilotShift E.modes (means E install s) v)
    let target := x.F.D (datedPilotLabel E.modes (means E install s) (a / S)) (G (a / S) v)
    Continuous f ∧ ∀ θ, |θ| ≤ C.Δ →
      ‖f θ - target‖ ≤ e * ‖v‖ ∧ ‖f θ‖ ^ 2 ≤ ‖target‖ ^ 2 + (e * ‖v‖) ^ 2 := by
  let seed := pilotShift E.modes (means E install s) v
  let u₀ : Icc (-S) (4 * S) := ⟨-S, le_rfl, by linarith [E.hS]⟩
  have hvPilots (i : StageIndex n) (_ : i ∈ StageLayout.pilotModes n) :
      v ∈ zeroOccupation D.toColumns i := by
    obtain ⟨r, rfl⟩ := hv
    exact column_mem_zeroOccupation D.toColumns rfl r
  refine ⟨(P.continuous seed).comp (continuous_id.prodMk continuous_const), ?_⟩
  intro θ hθ
  have hU₀ : (P.U θ (-S)).symm seed = seed :=
    (LinearIsometryEquiv.symm_apply_eq _).mpr (P.initial θ hθ seed).symm
  have hG₀ : (G (-1)).symm v = v :=
    (LinearIsometryEquiv.symm_apply_eq _).mpr (h.initial v).symm
  have hCompare := pilot_restart_physical_le h P u₀ a v hvPilots θ hθ
  change ‖P.U θ a ((P.U θ (-S)).symm
      (x.F.D (datedPilotLabel E.modes (means E install s) (-S / S)) v)) -
      x.F.D (datedPilotLabel E.modes (means E install s) (a / S))
        (G (a / S) ((G (-S / S)).symm v))‖ ≤ e * ‖v‖ at hCompare
  rw [neg_div, div_self E.hS.ne', hG₀,
    show x.F.D (datedPilotLabel E.modes (means E install s) (-1)) v = seed from rfl,
    hU₀] at hCompare
  refine ⟨hCompare, ?_⟩
  simp only [LinearIsometryEquiv.norm_map]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- After applying the actual ordinary row, restart the comparison at the
physical offer date. The returned pilot-vacant column may have equal norm
or be zero, with the same estimate in both cases. -/
theorem pilot_post_trajectory_bounds (h : PilotTrajectoryControl C G M R κ) (P : Trajectory C)
    (t a : Icc (-S) (4 * S)) (v : x.H.E) (hv : v ∈ range (D.V 0)) (hFix : G (t / S) v = v)
    (Q : Op x.H) (hQ : ‖Q‖ ≤ 1) (z : x.H.E)
    (hz : ∀ i ∈ StageLayout.pilotModes n, z ∈ zeroOccupation D.toColumns i)
    (hzNorm : ‖z‖ = ‖v‖ ∨ z = 0) {γ : ℝ}
    (hRow : ‖Q (x.F.D (datedPilotLabel E.modes (means E install s) (t / S)) v) -
      x.F.D (datedPilotLabel E.modes (means E install s) (t / S)) z‖ ≤ γ * ‖v‖) :
    let f := fun θ => P.U θ a ((P.U θ t).symm (Q (P.U θ t (pilotShift E.modes (means E install s) v))))
    let target := x.F.D (datedPilotLabel E.modes (means E install s) (a / S))
      (G (a / S) ((G (t / S)).symm z))
    Continuous f ∧ ∀ θ, |θ| ≤ C.Δ →
      ‖f θ - target‖ ≤ (2 * e + γ) * ‖v‖ ∧
      ‖f θ‖ ^ 2 ≤ ‖target‖ ^ 2 + ((2 * e + γ) * ‖v‖) ^ 2 := by
  let seed := pilotShift E.modes (means E install s) v
  let V (u : ℝ) := x.F.D (datedPilotLabel E.modes (means E install s) (u / S))
  let target := V a (G (a / S) ((G (t / S)).symm z))
  let incoming (θ : ℝ) := P.U θ t seed
  let forward (θ : ℝ) := (P.U θ t).symm.trans (P.U θ a)
  let f (θ : ℝ) := forward θ (Q (incoming θ))
  change Continuous f ∧ ∀ θ, |θ| ≤ C.Δ →
    ‖f θ - target‖ ≤ (2 * e + γ) * ‖v‖ ∧ ‖f θ‖ ^ 2 ≤ ‖target‖ ^ 2 + ((2 * e + γ) * ‖v‖) ^ 2
  have hFibre (u : x.H.E) : Continuous (fun θ => P.U θ a u) :=
    (P.continuous u).comp (continuous_id.prodMk continuous_const)
  refine ⟨continuousAction (fun θ => P.U θ a) hFibre
    (QG.Scalar.Laboratory.labCircle_reachedBranch_continuous P t Q continuous_const), ?_⟩
  intro θ hθ
  have hPre := ((pilot_pre_trajectory_bounds h P t v hv).2 θ hθ).1
  rw [hFix] at hPre
  have hW : ‖Q (incoming θ) - V t z‖ ≤ (e + γ) * ‖v‖ := by
    change ‖incoming θ - V t v‖ ≤ e * ‖v‖ at hPre
    change ‖Q (V t v) - V t z‖ ≤ γ * ‖v‖ at hRow
    calc
      _ ≤ ‖Q (incoming θ) - Q (V t v)‖ + ‖Q (V t v) - V t z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ e * ‖v‖ + γ * ‖v‖ := add_le_add
        ((by rw [← map_sub, ← one_mul ‖incoming θ - V t v‖]
             exact Q.le_of_opNorm_le hQ _ :
            ‖Q (incoming θ) - Q (V t v)‖ ≤ ‖incoming θ - V t v‖).trans hPre) hRow
      _ = _ := by ring
  have he : 0 ≤ e := by positivity [h.motion_pos, h.cutoff_pos, h.allowance_nonneg]
  have hzLe : ‖z‖ ≤ ‖v‖ := by
    rcases hzNorm with hEq | hZero
    · rw [hEq]
    · simpa only [hZero, norm_zero] using norm_nonneg v
  have hRestart : ‖forward θ (V t z) - target‖ ≤ e * ‖z‖ :=
    pilot_restart_physical_le h P t a z hz θ hθ
  have hDist : ‖f θ - target‖ ≤ (2 * e + γ) * ‖v‖ := by
    calc
      _ ≤ ‖f θ - forward θ (V t z)‖ + ‖forward θ (V t z) - target‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (e + γ) * ‖v‖ + e * ‖v‖ := by
        refine add_le_add ?_ (hRestart.trans (mul_le_mul_of_nonneg_left hzLe he))
        change ‖forward θ (Q (incoming θ)) - forward θ (V t z)‖ ≤ _
        rw [← map_sub, (forward θ).norm_map]
        exact hW
      _ = _ := by ring
  refine ⟨hDist, ?_⟩
  rcases hzNorm with hEq | hZero
  · have hContract : ‖f θ‖ ≤ ‖target‖ := by
      change ‖forward θ (Q (incoming θ))‖ ≤ ‖target‖
      rw [(forward θ).norm_map, show ‖target‖ = ‖z‖ by simp [target, V], hEq]
      have hIncoming : ‖incoming θ‖ = ‖v‖ := by simp [incoming, seed]
      exact (Q.le_of_opNorm_le hQ (incoming θ)).trans_eq (by rw [hIncoming, one_mul])
    exact (pow_le_pow_left₀ (norm_nonneg _) hContract 2).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  · have hTarget : target = 0 := by simp [target, hZero]
    rw [hTarget, sub_zero] at hDist
    simpa only [hTarget, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using
      pow_le_pow_left₀ (norm_nonneg _) hDist 2

end QG.Scalar.Measurements.Laboratory.PresetTable
