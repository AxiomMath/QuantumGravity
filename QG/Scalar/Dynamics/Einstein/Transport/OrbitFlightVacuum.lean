import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticleChanges
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock

/-! The leading cut column gives the laboratory vacuum approximation for a signed wait. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open private energyMap_wait from QG.Scalar.Fields.Returns.Closing.RareReturnWord

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {f : Factors x}

private theorem particleFlight_lab (hF : x.F = S.fock c.hbar)
    (l t : ℝ) (q p : Amp) (u : x.H.E) :
    pulseLabFrame x S l (l • toAmp c p) (particleFlight f S l t q p u) =
      pulseRadialWait f (l * t) (pulseLabFrame x S l (l • toAmp c q) u) := by
  have hScale : x.F.scaling l = S.scaling l := by rw [hF]; rfl
  have hClock : particleFlight f S l t q p u =
      (pulseLabFrame x S l (l • toAmp c p)).symm
        (pulseRadialWait f (l * t) (pulseLabFrame x S l (l • toAmp c q) u)) := by
    simp only [particleFlight, fittedFrame, fittedDisplacement_eq_soft S one_ne_zero,
      pulseLabFrame, hScale, pulseRadialWait_apply, LinearIsometryEquiv.symm_trans,
      LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.trans_apply, energyMap_wait,
      LinearIsometryEquiv.apply_symm_apply]
  rw [hClock, LinearIsometryEquiv.apply_symm_apply]

/-- The exact signed radial flight of the incident vacuum is asymptotic in
laboratory norm to the exit frame applied to a normalized joint column. -/
theorem orbit_flight_vacuum {L t : ℕ → ℝ} {q p : ℕ → Amp} {W : ℕ → Tangent}
    (hF : x.F = S.fock c.hbar) (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (hFlight : CutExpansion S c.hbar L (fun n => particleFlight f S (L n) (t n) (q n) (p n)) W) :
    ∃ v : ℕ → x.H.E, (∀ n, ‖v n‖ = 1) ∧ JointColumn (S.jointEnergy c.hbar 1) L v ∧
      Tendsto (fun n => ‖pulseRadialWait f (L n * t n)
        (pulseLabFrame x S (L n) (L n • toAmp c (q n)) S.vac) -
        pulseLabFrame x S (L n) (L n • toAmp c (p n)) (v n)‖) atTop (𝓝 0) := by
  obtain ⟨V, _, hForward, _, hExpand⟩ := hFlight
  have hVac := JointColumn.vacuum S c.hbar hL
  refine ⟨fun n => V n S.vac, fun n => ((V n).norm_map S.vac).trans S.vac_norm,
    hForward _ hVac, ?_⟩
  obtain ⟨r, hr, hErr⟩ := hExpand (fun _ => S.vac) hVac 1 zero_lt_one
  have hUpper := ((tendsto_rpow_neg_atTop zero_lt_one).comp hL).add (hr.sublinear hL hl)
  rw [zero_add] at hUpper
  have hCut : Tendsto (fun n => ‖particleFlight f S (L n) (t n) (q n) (p n) S.vac - V n S.vac‖)
      atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hUpper
    filter_upwards [hErr] with n hn
    refine (norm_sub_le_norm_sub_add_norm_sub _ (V n S.vac - (L n : ℂ)⁻¹ • r n) _).trans
      (add_le_add hn ?_)
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (hl n).le, div_eq_inv_mul]
  refine hCut.congr fun n => ?_
  rw [← (pulseLabFrame x S (L n) (L n • toAmp c (p n))).norm_map
    (particleFlight f S (L n) (t n) (q n) (p n) S.vac - V n S.vac),
    map_sub, particleFlight_lab hF]

end QG.Scalar.Dynamics.Einstein
