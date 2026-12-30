import QG.Scalar.Scattering.Radial.FastRadialSupport
import QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
import QG.Scalar.Scattering.Radial.RadialEnergyCommute

/-! A nonzero fixed-width radial reading has an actual source on its rest fibre. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel hiding transform
open Boson Canonical.LogMass

open private fastTransport_zero from QG.Scalar.Scattering.Radial.FastRadialSupport
open private nullVec_smul_nonneg from QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates
open private kernel_fixed_width_eq_zero from QG.Scalar.Scattering.Radial.RadialEnergyCommute

/-- Two regular shells on the same spatial-total and rest-shape fibre,
separated by at most the prescribed log-mass width. -/
def SoftRadialReach {n : ℕ} (w : ℝ) (p q : Shell n) : Prop :=
  massShell p ∧ massShell q ∧ (total p).2 = (total q).2 ∧ restShape p = restShape q ∧
    |Real.log (invariantMass (total p) / invariantMass (total q))| ≤ w

private theorem softRadialReach_shellAt (ϑ : Cutoff) {n : ℕ} {p : Shell n} (hp : massShell p)
    {w x : ℝ} (hx : |logCoordinate ϑ (total p) - x| ≤ w) :
    SoftRadialReach w p (shellAt (restShape p) (massAt ϑ x) (momentumAt ϑ (total p).2 x)) := by
  let P := momentumAt ϑ (total p).2 x
  let q := shellAt (restShape p) (massAt ϑ x) P
  have hP : P ∈ futureCone := momentumAt_future ϑ (total p).2 x
  have hUnit := total_restShape p (future_total_of_massShell hp)
  have hTotal : total q = P := total_shellAt_momentumAt ϑ (restShape p) hUnit (total p).2 x
  have hMass : invariantMass P = massAt ϑ x := invariantMass_momentumAt ϑ (total p).2 x
  have hm := massAt_pos ϑ x
  have hq : massShell q := by
    refine ⟨?_, hTotal ▸ hMass.symm ▸ hm⟩
    intro b
    have hLeg : q b = momentumMap (pairBoost P hP) (massAt ϑ x • restShape p b) := by
      change (boostTo P (massAt ϑ x • nullVec (restShape p b))).2 =
        (boostTo P (nullVec (massAt ϑ x • restShape p b))).2
      rw [nullVec_smul_nonneg hm.le]
    exact hLeg ▸ momentum_ne_zero _ (smul_ne_zero hm.ne' (restShape_leg_ne_zero hp b))
  have hSpatial : (total p).2 = (total q).2 := by rw [hTotal]; rfl
  have hShape : restShape p = restShape q := by
    symm
    simpa only [hMass] using restShape_shellAt (restShape p) hUnit P hP
  have hLog : logCoordinate ϑ (total q) = x := by
    rw [hTotal]
    exact logCoordinate_momentumAt ϑ (total p).2 x
  refine ⟨hp, hq, hSpatial, hShape, ?_⟩
  rw [← hLog] at hx
  unfold logCoordinate at hx
  rw [Real.log_div hp.2.ne' ϑ.massUnit_pos.ne', Real.log_div hq.2.ne' ϑ.massUnit_pos.ne',
    sub_sub_sub_cancel_right] at hx
  rwa [Real.log_div hp.2.ne' hq.2.ne']

/-- A nonzero radial transform value comes from a nonzero input with the
same scalar slots, on the same fibre and within the fixed width. -/
theorem softRadialSource (ϑ : Cutoff) {w : ℝ} (hw : 0 < w) {n : ℕ} {u : Sector n}
    {p : Shell n} {i : Spins n} (hne : transform ϑ (some w) u p i ≠ 0) :
    ∃ q j, u q j ≠ 0 ∧ (∀ b, j b = sc ↔ i b = sc) ∧ SoftRadialReach w p q := by
  classical
  by_contra hSource
  have hp : 2 ≤ n ∧ massShell p := by
    by_contra hguard
    exact hne (by simp only [transform, ite_eq_right hguard])
  -- The forbidden input columns are exactly those sharing the output species.
  let allowed (j : Spins n) := ¬ ∀ b, j b = sc ↔ i b = sc
  have hSpecies {j k : Spins n} (hjk : ∀ b, j b = sc ↔ k b = sc)
      (hj : allowed j) : allowed k :=
    fun hk => hj (fun b => (hjk b).trans (hk b))
  have hi : ¬ allowed i := fun h => h (fun _ => Iff.rfl)
  have hIntegrand (j : Spins n) (hj : ¬ allowed j) (x : ℝ) :
      radialIntegrand ϑ (some w) u p j x = 0 := by
    by_cases hx : w ≤ |logCoordinate ϑ (total p) - x|
    · simp only [radialIntegrand, kernel_fixed_width_eq_zero ϑ hw hx, Complex.ofReal_zero, zero_mul]
    · let P := momentumAt ϑ (total p).2 x
      let q := shellAt (restShape p) (massAt ϑ x) P
      have hReach : SoftRadialReach w p q := softRadialReach_shellAt ϑ hp.2 (le_of_not_ge hx)
      have hInput (k : Spins n) (hk : ¬ allowed k) : u q k = 0 := by
        by_contra hu
        exact hSource ⟨q, k, hu, not_not.mp hk, hReach⟩
      have hTransport := fastTransport_zero (rest P) q allowed hSpecies (u q) hInput hj
      change (kernel ϑ (some w) (logCoordinate ϑ (total p)) x : ℂ) *
        ((halfDensity n (massAt ϑ x) P.1 : ℂ) * transport (rest P) q (u q) j) = 0
      rw [hTransport, mul_zero, mul_zero]
  have hTruncated (ε : ℝ) : truncated ϑ (some w) ε u p i = 0 := by
    simp only [truncated, ite_eq_left hp]
    rw [fastTransport_zero (boostTo (total p)) (restShape p) allowed hSpecies
      _ (fun j hj => by simp only [hIntegrand j hj, integral_zero]) hi, zero_div]
  apply hne
  simp only [transform, ite_eq_left hp, hTruncated]
  exact tendsto_const_nhds.limUnder_eq

end QG.Scalar.Scattering
