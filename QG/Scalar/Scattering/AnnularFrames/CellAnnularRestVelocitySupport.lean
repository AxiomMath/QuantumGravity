import QG.Scalar.Scattering.AnnularFrames.CellAnnularRestVelocityProduct
import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleSupport
import QG.Spectral.Calculus

/-! The actual annular section lies inside the matched rest ball on the
specified charge cone, uniformly in the profile widths and the mass. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame Canonical.LogMass QG.Recognition

open private velocityCartesianMomentum velocityCartesianMomentum_quasi
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularFockCarrier
open private transport_const_mul from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct

theorem annularWave_norm_lt_one (W : AnnularProfile) {i : ℕ} {u : Space3}
    (hu : W.wave i u ≠ 0) : ‖u‖ < 1 := by
  have hsmall : Real.exp (-(2 : ℝ)^i) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  exact ((W.support i u hu).2.trans (W.annular i).2.2).trans hsmall

theorem annularAtEnergy_outside_unit_ball (W : AnnularProfile) (E : ℝ) (u : Space3)
    (hu : 1 ≤ ‖u‖) : W.atEnergy E u = 0 := by
  have hwave (i : ℕ) : W.wave i u = 0 := by
    by_contra hi
    exact (not_lt_of_ge hu) (annularWave_norm_lt_one W hi)
  simp [AnnularProfile.atEnergy, hwave, ite_self]

theorem annularAtEnergy_toRest_norm_lt_two (W : AnnularProfile) (E : ℝ) (v u : Space3)
    (hv : ‖v‖ < (velocityFour v).1 / 10) (hu : W.atEnergy E u ≠ 0) :
    ‖velocityToRest v u‖ < 2 := by
  apply restVelocity_norm_lt_two _ _ _ hv
  exact lt_of_not_ge fun h => hu (annularAtEnergy_outside_unit_ball W E u h)

theorem annularAtEnergy_toRest_support (W : AnnularProfile) (E : ℝ) {n : ℕ}
    (ϑ : Cutoff) (p : ExtendedVelocitySpace n)
    (hcharge : ‖(massAt ϑ p.1.1 • velocityFour p.1.2.1).2‖ <
      (massAt ϑ p.1.1 • velocityFour p.1.2.1).1 / 10)
    (hrest : 2 ≤ ‖(extendedVelocityCoordinates n p).2‖) :
    W.atEnergy E p.2 = 0 := by
  have hm := massAt_pos ϑ p.1.1
  change ‖massAt ϑ p.1.1 • p.1.2.1‖ <
    (massAt ϑ p.1.1 * (velocityFour p.1.2.1).1) / 10 at hcharge
  rw [norm_smul, Real.norm_of_nonneg hm.le, mul_div_assoc] at hcharge
  have hv := (mul_lt_mul_iff_right₀ hm).mp hcharge
  by_contra hu
  exact (not_lt_of_ge hrest) (annularAtEnergy_toRest_norm_lt_two W E _ _ hv hu)

theorem ae_injection_chart_support {c : Constants} {x : Realized c} {massFloor : ℝ}
    (K : VelocityChart x massFloor) (high : ℝ) (W : AnnularProfile) (C : ℝ)
    (hC : ∀ E, |W.χ E| ≤ C) (starts : (2 : ℝ)^(W.firstLayer+1) ≤ high)
    (v : x.H.E) :
    ∀ᵐ u ∂velocityMeasure, 1 ≤ ‖u‖ → K.chart (injectionMap K high W C hC starts v) u = 0 := by
  filter_upwards [value_weighted K high W C hC starts v] with u hu hout
  change K.chart (injectionMap K high W C hC starts v) u = _ at hu
  rw [hu, show (fun e => (W.atEnergy (e / c.mass) u : ℂ)) = 0 from
    funext fun e => by rw [annularAtEnergy_outside_unit_ball W _ _ hout]; rfl]
  let w := sourceCut x massFloor high v
  exact QG.Spectral.graphUnique (QG.Spectral.graphBounded x.F.energy (bbConst 0) w)
    (by simpa only [zero_smul] using QG.Spectral.graphConst x.F.energy w 0)

/-- Bounded functions of the physical free energy act by multiplication
on every occupation rest carrier. -/
theorem fockVelocityRest_energy_bounded {c : Constants} (x : Realized c) (ϑ : Cutoff) (n : ℕ)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) (v : x.H.E) :
    ∀ᵐ z ∂occupationVelocityProduct ϑ n,
      (fockVelocityRest x ϑ n (x.F.energy.bounded f v)).val z =
        f (massAt ϑ z.1 • velocityFour z.2.1).1 • (fockVelocityRest x ϑ n v).val z := by
  filter_upwards [ae_fockVelocityRest x ϑ n (x.F.energy.bounded f v),
    ae_fockVelocityRest x ϑ n v,
    (velocityCartesianMomentum_quasi c ϑ n).ae (fock_energy_bounded_wave x.F hf (2+n) v),
    ae_occupationVelocityShell_charge c ϑ n] with z h₁ h₂ hw hc
  change freeTotal c.hbar (velocityCartesianMomentum c ϑ z) = _ at hc
  change x.F.wave (2+n) (x.F.energy.bounded f v) (velocityCartesianMomentum c ϑ z) =
    f (freeTotal c.hbar (velocityCartesianMomentum c ϑ z)).1 •
      x.F.wave (2+n) v (velocityCartesianMomentum c ϑ z) at hw
  rw [hc] at hw
  rw [h₁, h₂]
  let p := occupationVelocityShell ϑ z
  let A := (rotationlessBoost z.2.1).L.symm
  let a := invariant c (x.F.wave (2+n) v) p
  let d := f (massAt ϑ z.1 • velocityFour z.2.1).1
  have ha : invariant c (x.F.wave (2+n) (x.F.energy.bounded f v)) p =
      fun i => d * a i := by
    funext i
    change (jac c p : ℂ) * x.F.wave (2+n) (x.F.energy.bounded f v)
      (velocityCartesianMomentum c ϑ z) i = d *
      ((jac c p : ℂ) * x.F.wave (2+n) v (velocityCartesianMomentum c ϑ z) i)
    rw [hw]
    change (jac c p : ℂ) * (d * x.F.wave (2+n) v (velocityCartesianMomentum c ϑ z) i) = _
    ring
  apply WithLp.ofLp_injective 2
  funext i
  change transport A p (invariant c (x.F.wave (2+n) (x.F.energy.bounded f v)) p) i =
    d * transport A p a i
  rw [ha, transport_const_mul]

/-- The actual conditional annular injection is supported in the rest
ball on each occupation over the given charge cone. -/
theorem ae_injection_chart_rest_ball {c : Constants} {x : Realized c} {massFloor : ℝ}
    (K : VelocityChart x massFloor) (high : ℝ) (W : AnnularProfile) (C : ℝ)
    (hC : ∀ E, |W.χ E| ≤ C) (starts : (2 : ℝ)^(W.firstLayer+1) ≤ high)
    (ϑ : Cutoff) (n : ℕ) (v : x.H.E) :
    ∀ᵐ u ∂velocityMeasure, ∀ᵐ z ∂occupationVelocityProduct ϑ n,
      ‖(massAt ϑ z.1 • velocityFour z.2.1).2‖ <
        (massAt ϑ z.1 • velocityFour z.2.1).1 / 10 →
      2 ≤ ‖velocityToRest z.2.1 u‖ →
      (fockVelocityRest x ϑ n (K.chart (injectionMap K high W C hC starts v) u)).val z = 0 := by
  filter_upwards [value_weighted K high W C hC starts v] with u hu
  change K.chart (injectionMap K high W C hC starts v) u = _ at hu
  rw [hu]
  filter_upwards [fockVelocityRest_energy_bounded x ϑ n
    (weightBorel_of_bound W C hC c.mass u) (sourceCut x massFloor high v)]
    with z hz hP hrest
  rw [hz, annularAtEnergy_toRest_support W _ ϑ (z,u) hP hrest, Complex.ofReal_zero, zero_smul]

end QG.Scalar.Scattering.AnnularFrame
