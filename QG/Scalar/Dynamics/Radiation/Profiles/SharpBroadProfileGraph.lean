import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadScaleCore

/-! Transport of the Newton profile power graphs through the Fock dilation. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Spectral

set_option autoImplicit false

/-- The transported unitary cancels the dilation of a conjugated insertion. -/
theorem broad_profile_apply_scale (c : Constants) {R : ℝ} (hR : 1 ≤ R)
    (U : Unitary completedHilbert completedHilbert)
    (K : Module.End ℂ (movingEnergyCore (completedSectors.fock c.hbar).energy))
    (v : movingEnergyCore (completedSectors.fock c.hbar).energy) :
    let e := broadCoreScale c hR
    let C := e.conjAlgEquiv ℂ
    let V := (completedSectors.scaling R).symm.trans U
    V (C K (e v)).1 = U (K v).1 := by
  intro e C V
  have hConj : C K (e v) = e (K v) := by
    change e (K (e.symm (e v))) = e (K v)
    rw [e.symm_apply_apply]
  rw [hConj]
  change U ((completedSectors.scaling R).symm (e (K v)).1) = U (K v).1
  rw [broadCoreScale_apply c hR, LinearIsometryEquiv.symm_apply_apply]

/-- Conjugation transports all multiplier power graphs to the scaled core. -/
theorem broad_profile_power_scale (c : Constants) {R : ℝ} (hR : 1 ≤ R)
    (U : Unitary completedHilbert completedHilbert) (A : Spectral completedHilbert ℝ)
    (x : ℝ) (K : Module.End ℂ (movingEnergyCore (completedSectors.fock c.hbar).energy))
    (h : ∀ (i : ℕ) (v : movingEnergyCore (completedSectors.fock c.hbar).energy),
      Graph (A.mult ((fun q : ℝ => ((q - x : ℝ) : ℂ))^i)) (U v.1) (U ((K^i) v).1)) :
    let e := broadCoreScale c hR
    let C := e.conjAlgEquiv ℂ
    let V := (completedSectors.scaling R).symm.trans U
    ∀ (i : ℕ) (v : movingEnergyCore (completedSectors.fock c.hbar).energy),
      Graph (A.mult ((fun q : ℝ => ((q - x : ℝ) : ℂ))^i)) (V v.1) (V (((C K)^i) v).1) := by
  intro e C V i v
  have hV (w : movingEnergyCore (completedSectors.fock c.hbar).energy) :
      V w.1 = U (e.symm w).1 := rfl
  have hConj : C (K^i) v = e ((K^i) (e.symm v)) := rfl
  rw [← map_pow C K i, hConj, hV, hV, e.symm_apply_apply]
  exact h i (e.symm v)

end QG.Scalar.Dynamics.Radiation
