import QG.Scalar.Fields.Newton.Cubic.NewtonTrialOpening
import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnEntry

/-! A quantitative joint cutoff for the actual scaled Newton opening. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private turn_graph_tail from QG.Scalar.Laboratory.Newton.Shear.NewtonTurnEntry
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false

/-- Any fixed positive cutoff exponent works. Choose the incident
joint order after that exponent and keep the opening phase in the
band vector. -/
theorem newton_compact_joint_rate {c : Constants} {x : Realized c}
    (F : Factors x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (D : Set Label) (hD : IsCompact D) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ z ∈ D, ∃ v : x.H.E,
      (S.jointEnergy c.hbar 1).P (Iic (L^θ)) v = v ∧ ‖v‖ ≤ 1 ∧
      ‖newtonParticleEntry F A S B L z S.vac -
        newtonRegularFrame F A S hL (amplitude c.hbar z) v‖ ≤ L⁻¹ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / θ)
  have hmθ := (div_lt_iff₀ hθ).mp hm
  filter_upwards [eventually_ge_atTop (1:ℝ),
    newton_initial_residual_graph A S B D hD m 1 one_pos]
    with L hLarge step hL z hz
  let E := S.jointEnergy c.hbar 1
  let Q := (responseLargeKickQuadratic A hL (amplitude c.hbar z)).action S B (-1/c.hbar)
  let U := newtonRegularFrame F A S hL (amplitude c.hbar z)
  let u := Q S.vac
  let P := E.P (Iic (L^θ))
  have hθL := Real.rpow_pos_of_pos hL θ
  have hGraph : E.graphBound m u L := by
    simpa only [S.vac_norm, mul_one, Real.rpow_one] using
      step hL z hz S.vac S.vac (relativeEntry_vacuum_joint_graph S c.hbar _)
  have hPaid : L ≤ L⁻¹ * (1 + L^θ)^(m:ℝ) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hL, ← pow_two, ← Real.rpow_two]
    calc
      L^(2:ℝ) ≤ L^(θ * m) := Real.rpow_le_rpow_of_exponent_le hLarge
        (by rw [mul_comm]; exact hmθ.le)
      _ = (L^θ)^(m:ℝ) := Real.rpow_mul hL.le _ _
      _ ≤ _ := Real.rpow_le_rpow hθL.le (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg _)
  have hTail : ‖u - P u‖ ≤ L⁻¹ := by
    have he : u - P u = E.P (Ioi (L^θ)) u := by
      simpa only [compl_Iic, P] using
        (eq_sub_of_add_eq' (outer_projection_compl E (measurableSet_Iic (a := L^θ)) u)).symm
    rw [he]
    exact turn_graph_tail (Nat.cast_nonneg m) hθL.le hPaid hGraph
  obtain ⟨ζ,hζ,frame⟩ := newton_particle_entry_frame F A S B z hL
  refine ⟨ζ • P u, ?_, ?_, ?_⟩
  · have h := E.inter (Iic (L^θ)) (Iic (L^θ)) measurableSet_Iic measurableSet_Iic
    rw [inter_self] at h
    have hP : P (P u) = P u := (DFunLike.congr_fun h u).symm
    change P (ζ • P u) = _
    rw [map_smul,hP]
  · rw [norm_smul,hζ,one_mul]
    exact ((fromSpectral E).contract measurableSet_Iic u).trans
      ((Q.norm_map S.vac).le.trans S.vac_norm.le)
  · have hEntry : newtonParticleEntry F A S B L z S.vac = ζ • U u := frame S.vac
    change ‖_ - U (ζ • P u)‖ ≤ L⁻¹
    rw [hEntry,map_smul,← smul_sub,← map_sub,norm_smul,hζ,one_mul,U.norm_map]
    exact hTail

/-- The singleton version used for the terminal signed flight. -/
theorem newton_initial_joint_rate {c : Constants} {x : Realized c}
    (F : Factors x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (z : Label) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∃ v : x.H.E,
      (S.jointEnergy c.hbar 1).P (Iic (L^θ)) v = v ∧ ‖v‖ ≤ 1 ∧
      ‖newtonParticleEntry F A S B L z S.vac -
        newtonRegularFrame F A S hL (amplitude c.hbar z) v‖ ≤ L⁻¹ := by
  filter_upwards [newton_compact_joint_rate F A S B {z} isCompact_singleton hθ]
    with L start hL
  exact start hL z rfl

end QG.Scalar.Fields
