import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadRoundClock
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadDualGraph
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadRoundGraph

/-! Rapid deep-energy tails for the rounded radial wait. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition Boson Fields QG.Spectral
open private bbSub from QG.Spectral.Continuous
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

set_option autoImplicit false

/-- The inverse radial graph control turns the rounded phase error
into arbitrary inverse powers of the incident energy threshold. -/
theorem broad_round_cut {c : Constants} {x : Realized c} {pack : Packets x}
    {B : CollisionData} {F : Factors x} (R : Canonical.RadialProduct.Data pack B F)
    (hInv : ScalarModel.GraphControl x.F.energy F.radial.symm) (L : ℕ → ℝ) (t : ℝ) :
    ∀ p > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ n, ∀ A > (0:ℝ), ∀ z,
      x.F.energy.P (Ioi A) z = z →
      ‖broadRoundClock c R.M R.upper.fit.flat R.pulse.apply (L n*t) z - pulseRadialWait F (L n*t) z‖ ≤
        (1+A)^(-p) * (C*|L n|) * ‖z‖ := by
  intro p hp
  obtain ⟨q,hq,D,hD,hDual⟩ := broad_dual_graph x.F.energy F.radial hInv p hp.le
  obtain ⟨K,hK,hGraph⟩ := broad_round_graph x.F.energy (fockEnergy_nonnegative x.F) c R.M hq
  refine ⟨D*K*|t|,by positivity,?_⟩
  intro n A hA z hz
  let s := L n*t
  let f := forward c.hbar s - (forward c.hbar s ∘ Complex.re ∘ newtonCellEnergy c R.M)
  have hf : IsBoundedBorel f := bbSub (forwardBB c.hbar s)
    (bb_comp (forwardBB c.hbar s)
      (Complex.continuous_re.measurable.comp (measurable_newtonCellEnergy c R.M)))
  calc
    ‖broadRoundClock c R.M R.upper.fit.flat R.pulse.apply s z - pulseRadialWait F s z‖ =
        ‖x.F.energy.bounded f (F.radial z)‖ :=
      (norm_sub_rev _ _).trans (broad_round_clock R s z)
    _ ≤ (1+A)^(-p) * (D*(K*|s|)) * ‖z‖ :=
      hDual hf (mul_nonneg hK (abs_nonneg s)) (hGraph s) hA z hz
    _ = _ := by
      rw [show |s| = |L n| * |t| from abs_mul (L n) t]
      ring

end QG.Scalar.Dynamics.Radiation
