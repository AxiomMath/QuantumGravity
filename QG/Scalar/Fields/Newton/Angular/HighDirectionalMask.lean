import QG.Scalar.Fields.Newton.Angular.HighDirectionalQuadratic
import QG.Scalar.Fields.Newton.Angular.HighDirectionalTuple
import QG.Scalar.Fields.Newton.Readings.HighPhaseLegs

/-! The soft scalar and average profiles have a fixed jet price on a
bounded normalized shell. The zeroth reading is the separate strong
cutoff and does not enter these six prices. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private softLambda softGamma softAngle from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private newtonGuardDenominator newtonGuardDenominator_lower
  from QG.Scalar.Fields.Newton.Activation.NewtonGuardSmooth

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- The part of the squared soft activation common to the ordinary
symbol and the small angular correction. -/
def highSoftMask (a : ℝ) (p : Fin 6 → ℝ) : ℝ :=
  softLambda a (p 0) ^ 2 * Real.sin (softAngle (p 2 / newtonGuardDenominator a (p 1))) ^ 2

theorem high_soft_mask_smooth {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (highSoftMask a) := by
  have hT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hDen : ContDiff ℝ ∞ (newtonGuardDenominator a) := by
    unfold newtonGuardDenominator
    have hCut : ContDiff ℝ ∞ (fun v : ℝ => Real.smoothTransition (64 * v / a + 2)) :=
      hT.comp (by fun_prop)
    have hFloor : ContDiff ℝ ∞ (fun v : ℝ => Real.smoothTransition (16 * v / a - 1)) :=
      hT.comp (by fun_prop)
    exact (contDiff_id.mul hCut).add (contDiff_const.mul (contDiff_const.sub hFloor))
  have hLambda : ContDiff ℝ ∞ (fun p : Fin 6 → ℝ => softLambda a (p 0)) := by
    unfold softLambda
    exact hT.comp (by fun_prop)
  have hAngle : ContDiff ℝ ∞ softAngle := by
    unfold softAngle
    exact contDiff_const.mul (hT.comp (by fun_prop))
  have hRatio : ContDiff ℝ ∞ (fun p : Fin 6 → ℝ => p 2 / newtonGuardDenominator a (p 1)) :=
    (contDiff_apply ℝ ℝ (2 : Fin 6)).div (hDen.comp (contDiff_apply ℝ ℝ (1 : Fin 6)))
      (fun p => ((by positivity : 0 < a / 32).trans_le (newtonGuardDenominator_lower ha (p 1))).ne')
  exact (hLambda.pow 2).mul ((hAngle.comp hRatio).sin.pow 2)

theorem high_soft_mask_guard (a ε : ℝ) (p : Fin 7 → ℝ) :
    newtonGuardSymbol a ε p ^ 2 =
      movingOrderedWait_strongProfile (p 0 / a) ^ 2 * highSoftMask a (fun q => p q.succ) *
        softGamma ((p 2 ^ 2 - (p 4 ^ 2 + p 5 ^ 2 + p 6 ^ 2)) / ε) ^ 2 := by
  have h₀ : (0 : Fin 6).succ = (1 : Fin 7) := rfl
  have h₁ : (1 : Fin 6).succ = (2 : Fin 7) := rfl
  have h₂ : (2 : Fin 6).succ = (3 : Fin 7) := rfl
  simp only [newtonGuardSymbol,highSoftMask,h₀,h₁,h₂]
  ring

private theorem mask_leg_bound {c : Constants} {M : UpperMesh}
    (d : Design c M) (F : Profiles) (i : ℕ) (t : Fin 6) (k : Space3) :
    |highExteriorReadLeg d F i t.succ.succ k| ≤ 1 / c.mass * (c.hbar * ‖k‖) := by
  let j := d.windows.stage (scale i)
  have h := abs_newtonActivationLeg_le c F j (scale i) (zeta := fun _ => 0)
    (Z := 1) le_rfl (by simp) t.succ k
  fin_cases t <;> exact h

/-- In the weak norm every soft coordinate has cost proportional to
the shell energy. The product of the two smooth masks is uniform in
the stage and both independent scales. -/
theorem high_directional_mask (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (c : Constants) {a B : ℝ} (ha : 0 < a) (hB : 0 < B) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ {M : UpperMesh} (d : Design c M) (F : Profiles) (i : ℕ)
      {L : ℝ} (hL : 0 < L) (T : P →L[ℝ] E) {D : ℝ},
      (∀ z, ‖z‖ ≤ 12 → weakNorm (T z) ≤ D) → L / scale i * D^2 ≤ B →
      ∀ u, ‖u‖ ≤ 1 → HighDirectionalJets k u T D
        (fun z => highSoftMask a (fun q => highPhaseActivation d F i hL q.succ z)) C := by
  have hm : 0 < c.mass := planck_pos c
  obtain ⟨K,hK,hPrice⟩ := high_directional_reading P k
  obtain ⟨C,hC,hComp⟩ := high_directional_compact k (K * (B / c.mass))
    (by positivity) (high_soft_mask_smooth ha)
  refine ⟨C,hC,?_⟩
  intro M d F i L hL T D hT hD u hu
  apply hComp
  intro q
  have hr : 0 < scale i := by unfold scale; positivity
  have h := hPrice hL hr (show 0 ≤ 1/c.mass by positivity)
    ((high_exterior_read_legs d F i).1 q.succ.succ) (mask_leg_bound d F i q) T hT u hu
  refine h.mono (mul_le_mul_of_nonneg_left ?_ hK.le)
  rw [show L / scale i * (1 / c.mass) * D^2 = (L / scale i * D^2) / c.mass by ring]
  exact div_le_div_of_nonneg_right hD hm.le

end QG.Scalar.Fields
