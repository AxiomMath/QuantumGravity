import QG.Scalar.Measurements.Stations.Pulses.StationMomentClosed
import QG.Scalar.Measurements.Stations.Pulses.StationPulseCounts

/-! Transport all tested number coordinates through one joint correction. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness QG.Canonical.StationFlags
open scoped Classical InnerProductSpace Matrix Matrix.Norms.L2Operator

set_option autoImplicit false

theorem StationCountAxes.correct {ι κ τ : Type} [Fintype ι] {H K Y Z : Hilbert}
    {T : Columns H ((κ → ℕ) × τ)} {J : Split H K Y} {I : Finset κ}
    {E : Submodule ℂ Z.E} {R : AxisIndex ι → Module.End ℂ Z.E}
    {V : Unitary Z Y} {P : Matrix (AxisIndex ι) (AxisIndex ↥I) ℝ}
    (h : StationCountAxes T J I E R V P)
    (U : Unitary Z Z) (G : Matrix (AxisIndex ι) (AxisIndex ι) ℝ)
    (hU : ∀ (p : AxisIndex ι → ℝ) (x y : Z.E),
        (∀ u ∈ E, ⟪x,u⟫_ℂ = ⟪y,stationMomentAxis R (G *ᵥ p) u⟫_ℂ) →
        ∀ u ∈ E, ⟪x,U u⟫_ℂ = ⟪y,U (stationMomentAxis R p u)⟫_ℂ)
    (Q : Matrix (AxisIndex ι) (AxisIndex ↥I) ℝ) (hQ : G * Q = P) :
    StationCountAxes T J I E R (U.trans V) Q := by
  intro u hu j s n y a b i f
  let z := stationMomentStep s (n i) true • f (changeNumber n i (n i+1)) +
    stationMomentStep s (n i) false • f (changeNumber n i (n i-1))
  have hV (x : Y.E) (v : Z.E) : ⟪V.symm x,v⟫_ℂ = ⟪x,V v⟫_ℂ := by
    rw [← V.inner_map_map,V.apply_symm_apply]
  change ⟪z,V (U u)⟫_ℂ = ⟪f n,V (U (stationMomentAxis R (Q.col (j,s)) u))⟫_ℂ
  rw [← hV, ← hV]
  apply hU (Q.col (j,s)) _ _ _ u hu
  intro v hv
  have he : G *ᵥ Q.col (j,s) = P.col (j,s) := by rw [← hQ]; rfl
  rw [hV,hV,he]
  exact h v hv j s n y a b

end QG.Scalar.Measurements.Stations
