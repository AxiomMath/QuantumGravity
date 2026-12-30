import QG.Scalar.Measurements.Area.Synthesis.WhiteCoherent

/-! Far-tail estimate with concrete ordinary white monomials as input. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Boson QG.Recognition
open QG.Scalar.Fields QG.Scalar.Laboratory QG.Scalar.Laboratory.Enlargement QG.Scalar.Measurements.Area.Physical
open QG.Scalar.Geometry.NativeCoherentAnalytic
open scoped ENNReal

namespace QG.Scalar.Measurements.Area.Synthesis

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H H' : Harmonics} {I I' : Band}

/-- The physical far tail uses the actual ordinary white monomials of
the projected one-body label. The enclosure and one-body approximations
are retained, and no occupation readback hypothesis is required. -/
theorem interval_farTail_of_concrete_white_monomials (w : Field x) (B : FlatInverse e H I)
    (B' : FlatInverse e H' I') (t : ℝ) (a : Shear c) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary (sectors x.F) b)
    {factors : Factors x} (hAssigned : Assigned x factors)
    (species : Set Species) {Y : Profile} (hY : chosen species Y) (hAdmit : B.Admitted Y)
    {D : ℝ} (hD : 1 ≤ D) {m : ℝ} (hm : 1 < m)
    (fT : ℝ → Amp) (hfT : ∀ T, Amplitude (fT T)) {M : ℝ} (hM : 0 ≤ M)
    (hNorm : ∀ T ≥ 1, normAmp (fT T) ≤ M)
    (hApprox : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      normAmp (B.test Y - fT T) ≤ C * T ^ (-(k : ℤ)))
    {U₀ : ℝ} (hMono : ∀ L ≥ 1, ∀ U ≥ max U₀ (1 + Real.log L), ∀ T ≥ 2, T ≤ U →
      ∀ k : ℕ, (k : ℝ) ≤ T → ∃ A : Op x.H,
        A ∈ commutant (pullOp (intervalTransport x L) '' intervalAlgebra w B species L) ∧
        ‖((sectors x.F).gaussian b).symm (sqRep Gaussian.law
          (fun y => whiteMonomialCoordinate b (fT T) (hfT T) (max 1 M) y ^ k)) - A x.F.o‖ ≤
          Real.exp (-U^2) ∧ Real.log (1 + ‖A‖) ≤ U ^ D) :
    ∃ T₀ ≥ (2 : ℝ), ∃ C > (0 : ℝ), ∃ E > (0 : ℝ), ∀ L ≥ 1,
      ∀ Λ ≥ max T₀ (1 + Real.log L),
      let R := max 1 (L * shearRadius a)
      let N := pullOp (intervalTransport x L) '' intervalAlgebra w B species L
      (∀ Z, chosen species Z → smoothList Z I.range →
        unitaryOp (x.F.D (B.test Z)) ∈
          generated (screenWeylGenerators x.F (screenInterval B' t ⊔ screenWhiteBand R))) →
      let p := 4 * Λ ^ (2*D+2+2)
      let v := column w B L Y
      (∫⁻ u in Ioo (0 : ℝ) (Real.exp (-p)), ENNReal.ofReal
        (u⁻¹ * areaPrimalColumn N u⁻¹ v v x.F.o)) ≤
        2 * (ENNReal.ofReal ((C * 4 ^ m) * (p ^ (1-m) / (m-1)) +
          2 * ‖v‖ ^ 2 * Real.exp (-(p / 2))) + ENNReal.ofReal (E * (1 + Real.log L)^5 / L)) := by
  let S := sectors x.F
  let r := max 1 M
  let q (T : ℝ) := whiteCovariance (whiteReal (fT T) (hfT T)) (whiteImag (fT T) (hfT T)) r
  let g (T : ℝ) := whiteMonomialCoordinate b (fT T) (hfT T) r
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left 1 M)
  have hq (T : ℝ) (hT : 2 ≤ T) : ‖q T‖ ≤ 1 :=
    whiteCovariance_bound (hfT T) hr.le
      ((hNorm T (by linarith)).trans (le_max_right _ _))
  refine interval_farTail_of_white_monomials w B B' t a S b hBoundary hAssigned species hY hAdmit
    hD hm fT hfT hM hNorm hApprox hr.le q hq g ?_ hMono
  intro T _ n _
  exact occupation_white_readback x.F S (fun {_} hf => fock_expVec_eq x.F hf) b (hfT T) hr n

end QG.Scalar.Measurements.Area.Synthesis
