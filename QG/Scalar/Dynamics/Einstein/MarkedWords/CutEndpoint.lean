import QG.Scalar.Dynamics.Einstein.MarkedWords.CutExpansion
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointEvolution

/-! The two-date joint flow supplies the leading unitary at the cut. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open QG.Scalar.Geometry (tangentId)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Complete the eventual cut implementation by the identity. The
replacement preserves both directions of column transport and the expansion. -/
theorem cut_endpoint {c : Constants} {x : Realized c} {S : Sectors x.H} {L : ℕ → ℝ}
    {t κ : ℝ} {A : ℕ → ℝ → Module.End ℂ (movingEnergyCore (S.jointEnergy c.hbar 1))}
    {V : ℕ → ℝ → ℝ → Unitary x.H x.H} {U : ℕ → Unitary x.H x.H} {R : ℕ → Tangent}
    (h : BroadJointFlow (S.jointEnergy c.hbar 1) L t κ A V)
    (hImpl : ∀ᶠ n in atTop, ImplementsCut S (V n 0 t) (R n))
    (hF : ForwardExpansion (S.jointEnergy c.hbar 1) L U (fun n => V n 0 t)) :
    ∃ R' : ℕ → Tangent, R' =ᶠ[atTop] R ∧ CutExpansion S c.hbar L U R' := by
  classical
  let good (n : ℕ) := ImplementsCut S (V n 0 t) (R n)
  let R' (n : ℕ) := if good n then R n else tangentId
  let V' (n : ℕ) := if good n then V n 0 t else LinearIsometryEquiv.refl ℂ x.H.E
  have hR : R' =ᶠ[atTop] R := hImpl.mono fun n hn => ite_eq_left hn
  have hV : ∀ᶠ n in atTop, V' n = V n 0 t := hImpl.mono fun n hn => ite_eq_left hn
  refine ⟨R', hR, V', ?_, ?_, ?_, ?_⟩
  · intro n
    by_cases hn : good n
    · simpa only [V', R', ite_eq_left hn] using hn
    · simp only [V', R', ite_eq_right hn]
      intro f _ s v
      rfl
  · intro v hv m p hp
    obtain ⟨D, hD, hGraph⟩ := h.columns (fun _ => 0) (fun _ => t)
      (fun _ => left_mem_uIcc) (fun _ => right_mem_uIcc) v hv m p hp
    refine ⟨D, hD, ?_⟩
    filter_upwards [hV, hGraph] with n he hn
    rwa [he]
  · intro v hv m p hp
    obtain ⟨D, hD, hGraph⟩ := h.columns (fun _ => t) (fun _ => 0)
      (fun _ => right_mem_uIcc) (fun _ => left_mem_uIcc) v hv m p hp
    refine ⟨D, hD, ?_⟩
    filter_upwards [hV, hGraph, h.orbit] with n he hGraph hn
    have hInverse : V n t 0 (v n) = (V n 0 t).symm (v n) := by
      apply (V n 0 t).injective
      rw [LinearIsometryEquiv.apply_symm_apply, hn.2.1 t 0 t, hn.1 t]
    rwa [he, ← hInverse]
  · intro v hv p hp
    obtain ⟨u, hu, hError⟩ := hF v hv p hp
    refine ⟨u, hu, ?_⟩
    filter_upwards [hV, hError] with n he hn
    rwa [he]

end QG.Scalar.Dynamics.Einstein
