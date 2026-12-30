import QG.Scalar.Dynamics.Einstein.Rotations.RotationProduct
import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourBound
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadIteration
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointEvolution

/-! Cut expansions of the phased comparison at a sequence of signed dates. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open QG.Scalar.Geometry (tangentId)
open private cut_expansion_congr from QG.Scalar.Dynamics.Einstein.Rotations.RotationProduct

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "J[" c "]" => completedSectors.jointEnergy (Constants.hbar c) 1
local notation "Auto" => Unitary completedHilbert completedHilbert

/-- Complete the eventual tangent implementation and retain the scalar
phase in the forward expansion at the moving endpoint. -/
theorem high_moving_cut (c : Constants) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {t : ℝ} {s : ℕ → ℝ} (hs : ∀ n, s n ∈ uIcc 0 t)
    {A : ℕ → ℝ → Module.End ℂ (movingEnergyCore J[c])}
    {U V : ℕ → ℝ → ℝ → Auto} (hV : BroadJointFlow J[c] L t (-1 / c.hbar) A V)
    (h : BroadVariation J[c] L t U V) {θ : ℕ → ℝ} {W : ℕ → Auto}
    (hW : ∀ᶠ n in atTop, ∀ v, broadPhased (U n 0 (s n)) (θ n) v = W n v)
    {R : ℕ → Tangent} (hR : ∀ᶠ n in atTop, ImplementsCut completedSectors (V n 0 (s n)) (R n)) :
    ∃ R', R' =ᶠ[atTop] R ∧ CutExpansion completedSectors c.hbar L W R' := by
  classical
  let good (n : ℕ) := ImplementsCut completedSectors (V n 0 (s n)) (R n)
  let R' (n : ℕ) := if good n then R n else tangentId
  let V' (n : ℕ) : Auto := if good n then V n 0 (s n) else LinearIsometryEquiv.refl ℂ completedHilbert.E
  have hR' : R' =ᶠ[atTop] R := hR.mono fun n hn => ite_eq_left hn
  have hV' : ∀ᶠ n in atTop, V' n = V n 0 (s n) := hR.mono fun n hn => ite_eq_left hn
  have hZero : ∀ _ : ℕ, (0 : ℝ) ∈ uIcc 0 t := fun _ => left_mem_uIcc
  have hExpand := h.expansion (completedSectors.joint_nonnegative c.quantum zero_le_one) hL hZero hs
  have hCut : CutExpansion completedSectors c.hbar L (fun n => U n 0 (s n)) R' := by
    refine ⟨V', ?_, ?_, ?_, ?_⟩
    · intro n
      by_cases hn : good n
      · simpa only [V', R', ite_eq_left hn] using hn
      · simp only [V', R', ite_eq_right hn]
        intro f _ a v
        rfl
    · intro v hv m p hp
      obtain ⟨C, hC, hGraph⟩ := hV.columns (fun _ => 0) s hZero hs v hv m p hp
      refine ⟨C, hC, ?_⟩
      filter_upwards [hV', hGraph] with n he hn
      rwa [he]
    · intro v hv m p hp
      obtain ⟨C, hC, hGraph⟩ := hV.columns s (fun _ => 0) hs hZero v hv m p hp
      refine ⟨C, hC, ?_⟩
      filter_upwards [hV', hGraph, hV.orbit] with n he hGraph hn
      have hInverse : V n (s n) 0 (v n) = (V n 0 (s n)).symm (v n) := by
        apply (V n 0 (s n)).injective
        rw [LinearIsometryEquiv.apply_symm_apply, hn.2.1 (s n) 0 (s n), hn.1 (s n)]
      rwa [he, ← hInverse]
    · intro v hv p hp
      obtain ⟨w, hw, hError⟩ := hExpand v hv p hp
      refine ⟨w, hw, ?_⟩
      filter_upwards [hV', hError] with n he hn
      rwa [he]
  have hPhase : CutExpansion completedSectors c.hbar L
      (fun n => broadPhased (U n 0 (s n)) (θ n)) R' :=
    hCut.phase (ω := fun n => cis (θ n)) (fun n => Complex.norm_exp_I_mul_ofReal (θ n)) (fun _ _ => rfl)
  exact ⟨R', hR', cut_expansion_congr hPhase hW⟩

end QG.Scalar.Fields
