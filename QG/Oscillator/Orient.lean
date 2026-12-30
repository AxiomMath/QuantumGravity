import QG.Oscillator.Dynamics
import QG.Oscillator.NumberScale
import QG.Cutoffs.Degree

/-! A normalized ground vector with the reference phase wherever its projection is nonzero. -/

noncomputable section

open NormedSpace
open scoped InnerProductSpace

namespace QG.Oscillator

open ScalarModel

variable {H : Hilbert} {n : ℕ} {hbar : ℝ}

private theorem groundOccupation_exists (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (E : Spectrum H) (hex : ∃ v : H.E, v ≠ 0 ∧ Graph E.operator v 0) :
    ∃ m : Occupation n, E.P {0} (occupationBasis hh U m) ≠ 0 := by
  by_contra h
  push Not at h
  have ht := Spectral.basisTotal (occupationBasis hh U)
  have hp : E.P {0} = 0 := Recognition.onTotal ht fun m => by simpa only [zero_apply] using h m
  obtain ⟨v, hv, hg⟩ := hex
  apply hv
  have he := Recognition.projectGround E v hg
  rwa [hp, zero_apply, eq_comm] at he

private theorem groundCode_exists (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (E : Spectrum H) (hex : ∃ v : H.E, v ≠ 0 ∧ Graph E.operator v 0) :
    ∃ k : ℕ, ∃ m : Occupation n, Encodable.encode m = k ∧
      E.P {0} (occupationBasis hh U m) ≠ 0 := by
  obtain ⟨m, hm⟩ := groundOccupation_exists hh U E hex
  exact ⟨Encodable.encode m, m, rfl, hm⟩

/-- The Hermite occupation of least code with nonzero projection onto the ground space. -/
def firstGroundOccupation (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (E : Spectrum H) (hex : ∃ v : H.E, v ≠ 0 ∧ Graph E.operator v 0) : Occupation n := by
  classical
  exact (Encodable.decode (α := Occupation n) (Nat.find (groundCode_exists hh U E hex))).getD 0

theorem firstGroundOccupation_spec (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (E : Spectrum H) (hex : ∃ v : H.E, v ≠ 0 ∧ Graph E.operator v 0) :
    E.P {0} (occupationBasis hh U (firstGroundOccupation hh U E hex)) ≠ 0 ∧
      ∀ m : Occupation n, E.P {0} (occupationBasis hh U m) ≠ 0 →
        Encodable.encode (firstGroundOccupation hh U E hex) ≤ Encodable.encode m := by
  classical
  obtain ⟨m, hm, hne⟩ := Nat.find_spec (groundCode_exists hh U E hex)
  have hfirst : firstGroundOccupation hh U E hex = m := by
    unfold firstGroundOccupation
    rw [← hm, Encodable.encodek]
    rfl
  refine ⟨by rwa [hfirst], fun k hk => ?_⟩
  rw [hfirst, hm]
  exact Nat.find_min' (groundCode_exists hh U E hex) ⟨k, rfl, hk⟩

/-- Normalize the projected reference, with a fixed Hermite fallback at zero projection. -/
def oriented (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (E : Spectrum H)
    (hex : ∃ v : H.E, v ≠ 0 ∧ Graph E.operator v 0) (r : H.E) : H.E := by
  classical
  exact if E.P {0} r ≠ 0 then NormedSpace.normalize (E.P {0} r)
    else NormedSpace.normalize (E.P {0} (occupationBasis hh U (firstGroundOccupation hh U E hex)))

theorem oriented_of_ne (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (E : Spectrum H)
    (hex : ∃ v : H.E, v ≠ 0 ∧ Graph E.operator v 0) (r : H.E) (hr : E.P {0} r ≠ 0) :
    oriented hh U E hex r = NormedSpace.normalize (E.P {0} r) := by
  simp [oriented, hr]

theorem oriented_norm (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (E : Spectrum H)
    (hex : ∃ v : H.E, v ≠ 0 ∧ Graph E.operator v 0) (r : H.E) :
    ‖oriented hh U E hex r‖ = 1 := by
  unfold oriented
  split
  · exact norm_normalize ‹E.P {0} r ≠ 0›
  · exact norm_normalize (firstGroundOccupation_spec hh U E hex).1

theorem oriented_ground (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (E : Spectrum H)
    (hex : ∃ v : H.E, v ≠ 0 ∧ Graph E.operator v 0) (r : H.E) :
    Graph E.operator (oriented hh U E hex r) 0 := by
  have hg (x : H.E) : Graph E.operator (NormedSpace.normalize (E.P {0} x)) 0 := by
    unfold NormedSpace.normalize
    simpa only [smul_zero] using Cutoffs.scaleGraph (Recognition.groundProject E x) _
  unfold oriented
  split <;> exact hg _

/-- The orthogonal projection onto the minimizing space is the spectral atom at zero. -/
theorem groundProjection_eq (D : ScalarModel.Dynamics H hbar) :
    Cutoffs.groundProjection D = D.energy.P {0} := by
  ext v
  let w := v - Cutoffs.groundProjection D v
  have hw := Recognition.groundProject D.energy w
  have hfix := Recognition.projectGround D.energy _ hw
  have horth := Cutoffs.projectOrthogonal D v _ hw
  have hflip := (Recognition.fromSpectral D.energy).flip (measurableSet_singleton (0 : ℝ))
    w (D.energy.P {0} w)
  change ⟪D.energy.P {0} w, D.energy.P {0} w⟫_ℂ =
    ⟪w, D.energy.P {0} (D.energy.P {0} w)⟫_ℂ at hflip
  change ⟪w, D.energy.P {0} w⟫_ℂ = 0 at horth
  rw [hfix, horth] at hflip
  have hzero := inner_self_eq_zero.mp hflip
  have hv := Recognition.projectGround D.energy _ (Cutoffs.projectGround D v)
  change D.energy.P {0} (v - Cutoffs.groundProjection D v) = 0 at hzero
  rw [map_sub, hv, sub_eq_zero] at hzero
  exact hzero.symm

theorem oriented_of_groundProjection_ne (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (D : ScalarModel.Dynamics H hbar) (hex : ∃ v : H.E, v ≠ 0 ∧ Graph D.energy.operator v 0)
    (r : H.E) (hr : Cutoffs.groundProjection D r ≠ 0) :
    oriented hh U D.energy hex r = NormedSpace.normalize (Cutoffs.groundProjection D r) := by
  rw [groundProjection_eq] at hr ⊢
  exact oriented_of_ne hh U D.energy hex r hr

/-- The nonzero projected reference fixes the phase by a strictly positive real overlap. -/
theorem oriented_overlap (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (D : ScalarModel.Dynamics H hbar) (hex : ∃ v : H.E, v ≠ 0 ∧ Graph D.energy.operator v 0)
    (r : H.E) (hr : Cutoffs.groundProjection D r ≠ 0) :
    ⟪r, oriented hh U D.energy hex r⟫_ℂ = (‖Cutoffs.groundProjection D r‖ : ℂ) := by
  rw [oriented_of_groundProjection_ne hh U D hex r hr]
  let p := Cutoffs.groundProjection D r
  have ho := Cutoffs.projectOrthogonal D r p (Cutoffs.projectGround D r)
  rw [inner_sub_left, sub_eq_zero, inner_self_eq_norm_sq_to_K] at ho
  change ⟪r, ‖p‖⁻¹ • p⟫_ℂ = (‖p‖ : ℂ)
  rw [← Complex.coe_smul, inner_smul_right, ho, Complex.ofReal_inv, sq]
  exact inv_mul_cancel_left₀ (by exact_mod_cast norm_ne_zero_iff.mpr hr) _

theorem oriented_overlap_re_pos (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (D : ScalarModel.Dynamics H hbar) (hex : ∃ v : H.E, v ≠ 0 ∧ Graph D.energy.operator v 0)
    (r : H.E) (hr : Cutoffs.groundProjection D r ≠ 0) :
    0 < (⟪r, oriented hh U D.energy hex r⟫_ℂ).re := by
  rw [oriented_overlap hh U D hex r hr, Complex.ofReal_re]
  exact norm_pos_iff.mpr hr

end QG.Oscillator
