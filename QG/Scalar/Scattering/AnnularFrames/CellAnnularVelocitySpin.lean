import QG.Scalar.Scattering.AnnularFrames.CellAnnularRestAction
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupation

/-! The inverse spin transports in the weighted total-velocity coordinates. -/

noncomputable section
open Filter MeasureTheory Function
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.LogMass

variable {n : ℕ}

/-- The rest-to-lab spin map, evaluated at the unit-rest momenta. -/
def velocitySpinToLab (z : OccupationVelocitySpace n) (f : FixedTotalSpin n) :
    FixedTotalSpin n :=
  WithLp.toLp 2 (transport (rotationlessBoost z.2.1).L z.2.2 f.ofLp)

/-- The lab-to-rest spin map, evaluated at the reconstructed packet momenta. -/
def velocitySpinToRest (ϑ : Cutoff) (z : OccupationVelocitySpace n) (f : FixedTotalSpin n) :
    FixedTotalSpin n :=
  WithLp.toLp 2 (transport (rotationlessBoost z.2.1).L.symm
    (occupationVelocityShell ϑ z) f.ofLp)

private theorem momentumMap_inverse_velocityShell (ϑ : Cutoff)
    (z : OccupationVelocitySpace n) :
    momentumMap (inverseBoost (rotationlessBoost z.2.1)) ∘ occupationVelocityShell ϑ z =
      massAt ϑ z.1 • z.2.2 := by
  rw [occupationVelocityShell_eq_momentumMap]
  funext i
  exact momentum_inverse _ _

theorem velocitySpinToLab_screen (ϑ : Cutoff) (z : OccupationVelocitySpace n)
    (hq : ∀ i, z.2.2 i ≠ 0) {f : FixedTotalSpin n} (hf : SpinScreened z.2.2 f.ofLp) :
    SpinScreened (occupationVelocityShell ϑ z) (velocitySpinToLab z f).ofLp := by
  rw [occupationVelocityShell_eq_momentumMap]
  let B := rotationlessBoost z.2.1
  have hm := massAt_pos ϑ z.1
  have hs : SpinScreened (massAt ϑ z.1 • z.2.2) f.ofLp :=
    (spinScreened_smul_momenta_iff hm.ne').mpr hf
  have hl := transport_lorentz_screen B (fun i => smul_ne_zero hm.ne' (hq i)) hs
  change SpinScreened _ (transport B.L (massAt ϑ z.1 • z.2.2) f.ofLp) at hl
  rw [transport_lorentz_smul_momenta B hm] at hl
  exact hl

theorem velocitySpinToRest_screen (ϑ : Cutoff) (z : OccupationVelocitySpace n)
    (hp : ∀ i, occupationVelocityShell ϑ z i ≠ 0) {f : FixedTotalSpin n}
    (hf : SpinScreened (occupationVelocityShell ϑ z) f.ofLp) :
    SpinScreened z.2.2 (velocitySpinToRest ϑ z f).ofLp := by
  let B := inverseBoost (rotationlessBoost z.2.1)
  have hl := transport_lorentz_screen B hp hf
  change SpinScreened (momentumMap B ∘ occupationVelocityShell ϑ z)
    (velocitySpinToRest ϑ z f).ofLp at hl
  rw [momentumMap_inverse_velocityShell] at hl
  exact (spinScreened_smul_momenta_iff (massAt_pos ϑ z.1).ne').mp hl

theorem velocitySpinToRest_toLab (ϑ : Cutoff) (z : OccupationVelocitySpace n)
    (hq : ∀ i, z.2.2 i ≠ 0) {f : FixedTotalSpin n} (hf : SpinScreened z.2.2 f.ofLp) :
    velocitySpinToRest ϑ z (velocitySpinToLab z f) = f := by
  let B := rotationlessBoost z.2.1
  have hm := massAt_pos ϑ z.1
  have hs : SpinScreened (massAt ϑ z.1 • z.2.2) f.ofLp :=
    (spinScreened_smul_momenta_iff hm.ne').mpr hf
  apply (WithLp.ofLp_injective 2)
  change transport B.L.symm (occupationVelocityShell ϑ z) (transport B.L z.2.2 f.ofLp) = f.ofLp
  rw [occupationVelocityShell_eq_momentumMap, ← transport_lorentz_smul_momenta B hm]
  exact transport_lorentz_inverse B (fun i => smul_ne_zero hm.ne' (hq i)) hs

theorem velocitySpinToLab_toRest (ϑ : Cutoff) (z : OccupationVelocitySpace n)
    (hp : ∀ i, occupationVelocityShell ϑ z i ≠ 0) {f : FixedTotalSpin n}
    (hf : SpinScreened (occupationVelocityShell ϑ z) f.ofLp) :
    velocitySpinToLab z (velocitySpinToRest ϑ z f) = f := by
  let B := rotationlessBoost z.2.1
  let p := occupationVelocityShell ϑ z
  have hi := transport_lorentz_inverse (inverseBoost B) hp hf
  change transport B.L (momentumMap (inverseBoost B) ∘ p) (transport B.L.symm p f.ofLp) = f.ofLp at hi
  rw [momentumMap_inverse_velocityShell, transport_lorentz_smul_momenta B (massAt_pos ϑ z.1)] at hi
  exact (WithLp.ofLp_injective 2) hi

theorem norm_velocitySpinToLab (z : OccupationVelocitySpace n)
    (hq : ∀ i, z.2.2 i ≠ 0) {f : FixedTotalSpin n} (hf : SpinScreened z.2.2 f.ofLp) :
    ‖velocitySpinToLab z f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact transport_lorentz_norm_sq (rotationlessBoost z.2.1) hq hf

theorem norm_velocitySpinToRest (ϑ : Cutoff) (z : OccupationVelocitySpace n)
    (hp : ∀ i, occupationVelocityShell ϑ z i ≠ 0) {f : FixedTotalSpin n}
    (hf : SpinScreened (occupationVelocityShell ϑ z) f.ofLp) :
    ‖velocitySpinToRest ϑ z f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact transport_lorentz_norm_sq (inverseBoost (rotationlessBoost z.2.1)) hp hf

theorem measurable_velocitySpinToLab {f : OccupationVelocitySpace n → FixedTotalSpin n}
    (hf : Measurable f) : Measurable (fun z => velocitySpinToLab z (f z)) := by
  refine (WithLp.measurable_toLp 2 (Spins (2+n) → ℂ)).comp ?_
  refine Measurable.of_eval fun i => ?_
  change Measurable (fun z : OccupationVelocitySpace n =>
    transport (boostTo (Canonical.CellFrame.velocityFour z.2.1)) z.2.2 (f z).ofLp i)
  apply Finset.measurable_sum
  intro j _
  apply Measurable.mul _ ((PiLp.continuous_apply 2 (fun _ : Spins (2+n) => ℂ) j).measurable.comp hf)
  apply Finset.measurable_prod
  intro l _
  have hq : Measurable (fun z : OccupationVelocitySpace n => z.2.2 l) :=
    (measurable_pi_apply l).comp measurable_snd.snd
  cases i l <;> cases j l <;> simp only [componentTransport]
  · unfold screenTransport Canonical.CellFrame.velocityFour boostTo invariantMass minkowski nullVec
    fun_prop
  all_goals exact measurable_const

theorem measurable_velocitySpinToRest (ϑ : Cutoff)
    {f : OccupationVelocitySpace n → FixedTotalSpin n} (hf : Measurable f) :
    Measurable (fun z => velocitySpinToRest ϑ z (f z)) := by
  refine (WithLp.measurable_toLp 2 (Spins (2+n) → ℂ)).comp ?_
  refine Measurable.of_eval fun i => ?_
  change Measurable (fun z : OccupationVelocitySpace n =>
    transport (rest (Canonical.CellFrame.velocityFour z.2.1)) (occupationVelocityShell ϑ z) (f z).ofLp i)
  apply Finset.measurable_sum
  intro j _
  apply Measurable.mul _ ((PiLp.continuous_apply 2 (fun _ : Spins (2+n) => ℂ) j).measurable.comp hf)
  apply Finset.measurable_prod
  intro l _
  have hp := (measurable_pi_apply l).comp (measurable_occupationVelocityShell ϑ n)
  cases i l <;> cases j l <;> simp only [componentTransport]
  · unfold screenTransport rest Canonical.CellFrame.velocityFour boostTo invariantMass minkowski nullVec
    fun_prop
  all_goals exact measurable_const

end QG.Scalar.Scattering.AnnularFrame
