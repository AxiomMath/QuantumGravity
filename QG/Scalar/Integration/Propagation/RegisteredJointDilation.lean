import QG.Scalar.Integration.Propagation.RegisteredJointDifference
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentWaitGraph

/-! Dilation of the full shifted graph. In laboratory coordinates
the energy coefficient is L hbar and the number coefficient is one. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel Boson QG.Spectral
open private shiftedConjugate shiftedConjugate_eq thirdEnergyDifference
  from QG.Scalar.Integration.Calibration.QuadraticEnergyIteration

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert} {c : Constants}

/-- The joint first power intertwines exactly. Control of the
pulled-back quadratic suffices to establish the physical domain
invariance needed for the scalar third difference. -/
theorem joint_pullback_thirdScalar (E : Shear c) (S : Sectors H) (B : WhiteBasis)
    {L : ℝ} (hL : 0 < L) (d : realFrameSpace) {K : ℕ → ℝ}
    (hCom : ((E.form d).quadraticPart.pullback (dilationFrame hL)).GraphControl
      S B (S.jointEnergy c.hbar 1) K) (r s : ℝ) :
    let A := S.jointEnergy c.hbar 1
    let Q := (E.form d).quadraticPart.pullback (dilationFrame hL)
    ∃ z : ℂ, ∀ v ∈ (A.power 1).domain, thirdEnergyDifference A (Q.action S B) r s v = z • v := by
  intro A Q
  let D := S.jointEnergy (L*c.hbar) 1
  let U := S.scaling L
  let P := (E.form d).quadraticPart
  let V := Q.action S B
  let W := P.action S B
  have hInter (t : ℝ) (v : H.E) : W t (U v) = U (V t v) :=
    U.symm_apply_eq.mp (P.action_pullback_dilation S B hL t v)
  have hGraph (v y : H.E) :
      Graph (D.power 1) (U v) (U y) ↔ Graph (A.power 1) v y := by
    simpa only [Nat.cast_one] using
      Fields.rareReturn_incident_joint_dilation S (h := c.hbar) hL 1 v y
  have hRun (t : ℝ) (v : H.E) (hv : v ∈ (A.power 1).domain) :
      ∃ b, Graph (A.power 1) (V t v) b ∧ Graph (D.power 1) (W t (U v)) (U b) := by
    obtain ⟨y, hy⟩ := graphExists.mp hv
    obtain ⟨b, hb, _⟩ := hCom.action_bound (S.jointScale c.quantum zero_le_one).nonnegative 1 t
      (by simpa only [Nat.cast_one] using hy)
    have hb' : Graph (A.power 1) (V t v) b := by simpa only [Nat.cast_one] using hb
    exact ⟨b, hb', by rw [hInter]; exact (hGraph _ _).mpr hb'⟩
  have hDom (t : ℝ) (v : H.E) (hv : v ∈ (D.power 1).domain) :
      W t v ∈ (D.power 1).domain := by
    obtain ⟨y, hy⟩ := graphExists.mp hv
    have hu := (hGraph (U.symm v) (U.symm y)).mp (by simpa only [U.apply_symm_apply] using hy)
    obtain ⟨_, _, hw⟩ := hRun t _ hu.choose
    simpa only [U.apply_symm_apply] using hw.choose
  obtain ⟨z, hz⟩ := wickJoint_thirdScalar S B E d (mul_pos hL c.quantum) r s hDom
  refine ⟨z, fun v hv => ?_⟩
  have hShift (t : ℝ) :
      shiftedConjugate D W t (U v) = U (shiftedConjugate A V t v) := by
    obtain ⟨b, hb, he⟩ := hRun t v hv
    rw [shiftedConjugate_eq D W he, shiftedConjugate_eq A V hb, hInter]
  obtain ⟨y, hy⟩ := graphExists.mp hv
  have he := hz (U v) ((hGraph _ _).mpr hy).choose
  change thirdEnergyDifference D W r s (U v) = z • U v at he
  change thirdEnergyDifference A V r s v = z • v
  apply U.injective
  rw [map_smul, ← he]
  simp only [thirdEnergyDifference, hShift, map_sub, map_add, ← Complex.coe_smul, map_smul]

end QG.Scalar.Integration.RegisteredQuiet
