import QG.Scalar.Geometry.Radial.Evolution.RadialAffinePhaseRate
import QG.Scalar.Geometry.Dirichlet.Descent

/-! The same stationary affine ray depends only on its screened Fourier class. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Fourier a.e. identity of smooth directions gives a germ of equality
of the actual selected native Hamiltonian fields. -/
theorem radial_affine_generator_congr
    (A : Canonical.BH.Continuation g J) (t : ℝ) {w v : Amp}
    (hw : SmoothEnergy w) (hv : SmoothEnergy v) (he : w =ᵐ[volume] v) :
    radialAffineGenerator A t w =ᶠ[𝓝 0] radialAffineGenerator A t v := by
  obtain ⟨I,_,_,hI,_,_,_,r,hr,_,_,_,_,_,hSolver,_⟩ := A.moves {t} isCompact_singleton
  have ht : t ∈ I := hI (by simp)
  have hnear {f : Amp} (hf : SmoothEnergy f) :
      ∀ᶠ z : ℝ in 𝓝 0, admissible (A.y t) r (A.y t + z • f) := by
    have h : Continuous (fun z : ℝ => |z| * xNorm 6 f) := continuous_abs.mul continuous_const
    filter_upwards [h.continuousAt.eventually_lt continuousAt_const
      (show |(0 : ℝ)| * xNorm 6 f < r by simpa using hr)] with z hz
    refine ⟨fun m => x_add ((A.lift t).2.1 m) (x_smul z (hf m)),?_⟩
    rw [add_comm (A.y t),add_sub_cancel_right,xNorm_smul z (hf 6)]
    exact hz
  filter_upwards [hnear hw,hnear hv] with z hz hz'
  have he' : A.y t + z • w =ᵐ[volume] A.y t + z • v := by
    filter_upwards [he] with k hk
    change A.y t k + z • w k = A.y t k + z • v k
    rw [hk]
  change radialAffineGenerator A t w z = radialAffineGenerator A t v z
  have hA := hSolver t ht _ _ hz hz' he'
  have hData := QG.Scalar.Geometry.data_congr he'
  funext x
  simp only [radialAffineGenerator,hA,hData]

/-- The projected phase-rate relation respects Fourier a.e. equality of
the smooth input direction, including the physical metric-gradient rows. -/
theorem radial_affine_phase_rate_congr
    {A : Canonical.BH.Continuation g J} {t : ℝ} {w v : Amp} {F : Phase}
    (hw : SmoothEnergy w) (hv : SmoothEnergy v) (he : w =ᵐ[volume] v)
    (h : RadialAffinePhaseRate A t w F) : RadialAffinePhaseRate A t v F := by
  have hg := radial_affine_generator_congr A t hw hv he
  constructor
  · intro j N hN hD
    apply h.scalar j N hN
    intro x
    apply (hD x).congr_of_eventuallyEq
    exact hg.mono fun z hz => by cases j <;> simp only [radialAffineScalarRate,hz]
  · intro N hN hD
    apply h.momentum N hN
    intro p q x
    apply (hD p q x).congr_of_eventuallyEq
    exact hg.mono fun z hz => by simp only [hz]
  · intro j N hN hD
    apply h.gradient j N hN
    intro p q x
    apply (hD p q x).congr_of_eventuallyEq
    exact hg.mono fun z hz => by simp only [hz]

end QG.Scalar.Geometry.Dirichlet
