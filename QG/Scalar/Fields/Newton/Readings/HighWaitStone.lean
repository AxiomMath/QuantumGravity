import QG.Boson.Characteristics
import QG.Scalar.Fields.Transfers.MovingOrderedWaitGraph
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock

/-! The Stone graph of the signed radial wait. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

/-- Conjugating the free generator by the radial unitary and scaling the
Stone parameter by a real number gives the corresponding radial wait. -/
theorem high_wait_stone {c : Constants} {x : Realized c} (F : Factors x) (l : ℝ) :
    ∃ G : Spectrum x.H, Stone G (fun s => pulseRadialWait F (-(l*s)*c.hbar)) ∧
      ∀ {v u : x.H.E}, Graph x.F.energy.operator (F.radial v) (F.radial u) →
        Graph G.operator v (l • u) := by
  let W := movingOrderedFreeGroup x.F.energy
  let U (s : ℝ) : Unitary x.H x.H :=
    (F.radial.trans (W.U (l*s))).trans F.radial.symm
  have hApply (s : ℝ) (v : x.H.E) : U s v = F.radial.symm (W.U (l*s) (F.radial v)) := rfl
  have hGroup (s t : ℝ) (v : x.H.E) : U s (U t v) = U (s+t) v := by
    simp only [hApply, LinearIsometryEquiv.apply_symm_apply, W.add, mul_add]
  have hCont (v : x.H.E) : Continuous fun s => U s v :=
    F.radial.symm.continuous.comp ((W.continuous (F.radial v)).comp (continuous_const.mul continuous_id))
  have hWait : U = fun s => pulseRadialWait F (-(l*s)*c.hbar) := by
    funext s
    ext v
    rw [hApply, pulseRadialWait_apply, movingOrderedFreeGroup_physical c.quantum]
  obtain ⟨G, hG⟩ := stone_exists U hGroup hCont
  refine ⟨G, hWait ▸ hG, ?_⟩
  intro v u hu
  have hFree : Stone x.F.energy W.U := movingOrderedFreeGroup_stone x.F.energy
  have hDeriv : HasDerivAt (fun r => W.U r (F.radial v)) (Complex.I • F.radial u) (l * 0) := by
    rw [mul_zero]
    exact (hFree.2 _ _).mpr hu
  have hTime : HasDerivAt (fun s : ℝ => l*s) l 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul l
  have hScaled := hDeriv.scomp 0 hTime
  have hPulled := ((unitaryOp F.radial.symm).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hScaled
  change HasDerivAt (fun s => U s v) (F.radial.symm (l • (Complex.I • F.radial u))) 0 at hPulled
  apply (hG.2 v (l • u)).mp
  simpa only [← Complex.coe_smul l, map_smul, LinearIsometryEquiv.symm_apply_apply,
    smul_comm (l : ℂ) Complex.I] using hPulled

end QG.Scalar.Fields
