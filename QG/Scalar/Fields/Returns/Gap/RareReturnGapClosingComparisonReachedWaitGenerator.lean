import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitTransport
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonFactorSource
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs

/-! Transfer an installed-generator remainder on the original incident orbit. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- Supply the installed generator only on the registered free orbit of
this input. The proposed generator column is integrated with the exact
remaining wait and the error is tested after the same endpoint map. No
operator identification off this orbit is required. -/
theorem rareReturn_closing_wait_installed_source (L t p : ℝ)
    {v v' : x.H.E} (hv : Graph x.F.energy.operator v v')
    (Q : Op x.H) {M : ℝ} (hM : 0 ≤ M) (trial : ℝ → x.H.E) :
    let U := x.J.trans x.energyMap
    let D := (x.F.scaling L).symm
    let carry (σ : ℝ) (u : x.H.E) := D (x.F.free (t-t*σ) (x.energyMap u))
    let source (σ : ℝ) := carry σ (trial σ)
    Continuous source →
    (∀ σ ∈ Icc (0 : ℝ) 1, ∃ e,
      Graph x.D.energy.operator (x.J (x.F.free (t*σ) v))
        (x.J (x.F.free (t*σ) v') + trial σ + e) ∧
      x.F.energy.graphBound p (Q (carry σ e)) M) →
    x.F.energy.graphBound p
      (Q (D (x.F.free t (U v) - U (x.F.free t v)) -
        ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • source σ)))
      (|t| / c.hbar * M) := by
  intro U D carry source hSource hLocal
  let primitive (a : ℝ) := ∫ σ in (0 : ℝ)..a, (-t/c.hbar) • (Complex.I • source σ)
  have hPrim (σ : ℝ) (_hσ : σ ∈ Icc (0 : ℝ) 1) :
      HasDerivAt primitive ((-t/c.hbar) • (Complex.I • source σ)) σ :=
    rareReturn_closing_source_primitive t source hSource σ
  have hL (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) : ∃ a,
      Graph x.F.energy.operator (U (x.F.free (t*σ) v)) a ∧
      x.F.energy.graphBound p
        (Q (D (x.F.free (t-t*σ) (a - U (x.F.free (t*σ) v'))) - source σ)) M := by
    obtain ⟨e, he, hErr⟩ := hLocal σ hσ
    let a := x.energyMap (x.J (x.F.free (t*σ) v') + trial σ + e)
    refine ⟨a, (transportGraph (sharpReturn_energy_transport x) freqMeas _ _).mp he, ?_⟩
    have hEq : D (x.F.free (t-t*σ) (a - U (x.F.free (t*σ) v'))) - source σ = carry σ e := by
      simp only [a, U, carry, source, LinearIsometryEquiv.trans_apply, map_add, map_sub]
      abel
    rwa [hEq]
  have hResult := rareReturn_closing_wait_transport_source L t p hv Q hM source primitive hPrim hL
  simpa only [primitive, intervalIntegral.integral_same, sub_zero] using hResult

end QG.Scalar.Fields
