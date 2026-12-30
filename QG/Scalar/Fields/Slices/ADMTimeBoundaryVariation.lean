import QG.Scalar.Fields.Slices.ADMFrameBoundary
import QG.Scalar.Geometry.Spacetime.ADMLoweredForce
import QG.Scalar.Fields.Reconstruction.LocalizedWaveEnergy
import QG.Scalar.Fields.Peierls.WaitParameterDerivative
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Parameter derivatives and compact spatial integration for the ADM time
boundary potential. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Geometry.Hamiltonian Matrix
open QG.Geometry (MatVariation dot3_comm)
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

open private integral_partialD_compact from QG.Scalar.Fields.Reconstruction.LocalizedWaveEnergy

/-- Coordinate divergence of a vector density. -/
def sliceDensityDivergence (J : Axis → Function4) (p : Four) : ℝ :=
  ∑ i, d4 (J i) i.succ p

/-- The canonical expression of the time potential including trace and shift terms. -/
def canonicalTimeBoundaryDensity (γ : ℝ) (P b : Mat3) (π ψ E : ℝ)
    (J : Axis → Function4) (p : Four) : ℝ :=
  dot3 P b + π * ψ + 2 / γ * E + (sliceDensityDivergence J p) / γ

theorem hasDerivAt_canonicalTimeBoundaryDensity {γ : ℝ} {p : Four}
    {P b : ℝ → Mat3} {π ψ E : ℝ → ℝ} {J : ℝ → Axis → Function4}
    {dP db : Mat3} {dπ dψ dE : ℝ} {dJ : Axis → Function4}
    (hP : MatVariation P dP) (hb : MatVariation b db)
    (hπ : HasDerivAt π dπ 0) (hψ : HasDerivAt ψ dψ 0) (hE : HasDerivAt E dE 0)
    (hJ : ∀ i : Axis, HasDerivAt (fun s => d4 (J s i) i.succ p) (d4 (dJ i) i.succ p) 0) :
    HasDerivAt (fun s => canonicalTimeBoundaryDensity γ (P s) (b s)
      (π s) (ψ s) (E s) (J s) p)
      (dot3 dP (b 0) + dot3 (P 0) db + (dπ * ψ 0 + π 0 * dψ) +
        2 / γ * dE + (sliceDensityDivergence dJ p) / γ) 0 := by
  have h := ((hP.dot hb).add (hπ.mul hψ)).add (hE.const_mul (2 / γ))
  exact h.add ((HasDerivAt.fun_sum fun i _ => hJ i).div_const γ)

/-- Along Y differentiate the potential applied to X, and subtract its derivative
with X and Y exchanged. The common mixed rates of the configurations and trace
cancel. -/
theorem canonicalTimeBoundary_antisym {γ : ℝ} {p : Four}
    {PX PY bX bY : ℝ → Mat3} {πX πY ψX ψY EX EY : ℝ → ℝ}
    {JX JY : ℝ → Axis → Function4} (X Y : Direction) {P₀ : Mat3} {π : ℝ}
    {db : Mat3} {dψ dE : ℝ} {dJX dJY : Axis → Function4}
    (hPX : MatVariation PX X.momentum) (hPY : MatVariation PY Y.momentum)
    (hbX : MatVariation bX db) (hbY : MatVariation bY db)
    (hπX : HasDerivAt πX X.pi 0) (hπY : HasDerivAt πY Y.pi 0)
    (hψX : HasDerivAt ψX dψ 0) (hψY : HasDerivAt ψY dψ 0)
    (hEX : HasDerivAt EX dE 0) (hEY : HasDerivAt EY dE 0)
    (hJX : ∀ i : Axis, HasDerivAt
      (fun s => d4 (JX s i) i.succ p) (d4 (dJX i) i.succ p) 0)
    (hJY : ∀ i : Axis, HasDerivAt
      (fun s => d4 (JY s i) i.succ p) (d4 (dJY i) i.succ p) 0)
    (hPX0 : PX 0 = P₀) (hPY0 : PY 0 = P₀) (hπX0 : πX 0 = π) (hπY0 : πY 0 = π)
    (hbX0 : bX 0 = X.metric) (hbY0 : bY 0 = Y.metric)
    (hψX0 : ψX 0 = X.phi) (hψY0 : ψY 0 = Y.phi) :
    HasDerivAt (fun s =>
      canonicalTimeBoundaryDensity γ (PY s) (bX s) (πY s) (ψX s) (EX s) (JX s) p -
      canonicalTimeBoundaryDensity γ (PX s) (bY s) (πX s) (ψY s) (EY s) (JY s) p)
      (pairing X Y + (sliceDensityDivergence dJX p - sliceDensityDivergence dJY p) / γ)
      0 := by
  have h := (hasDerivAt_canonicalTimeBoundaryDensity (γ := γ) hPY hbX hπY hψX hEX hJX).sub
    (hasDerivAt_canonicalTimeBoundaryDensity (γ := γ) hPX hbY hπX hψY hEY hJY)
  convert h using 1
  rw [hPX0, hPY0, hπX0, hπY0, hbX0, hbY0, hψX0, hψY0, pairing,
    dot3_comm X.metric Y.momentum]
  ring

/-- Vanishing of the divergence remainder for a compactly supported vector
density on the spatial slice, with ordinary Lebesgue measure. -/
theorem integral_timeBoundaryDensity_of_compactDivergence
    {A B : Function3} {J : Axis → Function3} (hB : Integrable B)
    (hJ : ∀ i, ContDiff ℝ 1 (J i)) (hJc : ∀ i, HasCompactSupport (J i))
    (hAB : ∀ x, A x = B x + ∑ i, partialD (J i) i x) :
    (∫ x, A x) = ∫ x, B x := by
  have hpartial (i : Axis) : Integrable (partialD (J i) i) := by
    have hc : Continuous (partialD (J i) i) :=
      (((hJ i).fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
    exact hc.integrable_of_hasCompactSupport ((hJc i).fderiv_apply ℝ (axis i))
  have hs : Integrable (fun x => ∑ i, partialD (J i) i x) :=
    integrable_finsetSum Finset.univ fun i _ => hpartial i
  simp only [hAB, integral_add hB hs, integral_finsetSum _ (fun i _ => hpartial i),
    integral_partialD_compact (hJ _) (hJc _), Finset.sum_const_zero, add_zero]

end QG.Scalar.Geometry.ADM
