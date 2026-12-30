import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterSpeedJets
import QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarReducedGauge

/-! The common smooth coefficient in the monopole and dipole potentials. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleD monopoleG monopoleK monopoleMu from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarK from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarReducedGauge

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private def seedMaster_lowBasePotential (P : SeedDiamondRawInputs e z τ b)
    (k₂ d₂ : QuotientPoint → ℝ) (p : QuotientPoint) : ℝ :=
  let F := radialSliceDeriv P.fields.φ
  (-(k₂ p - d₂ p)) + c.gamma / 2 *
    (2 * angularSliceDeriv P.fields.φ p - (1 + p.2^2 * d₂ p) * F p) *
    (p.2 * radialSliceDeriv F p + F p)

private theorem seedMaster_lowBasePotential_smooth (P : SeedDiamondRawInputs e z τ b)
    {k₂ d₂ : QuotientPoint → ℝ}
    (hk₂ : ContDiffOn ℝ ∞ k₂ (P.U ×ˢ P.S)) (hd₂ : ContDiffOn ℝ ∞ d₂ (P.U ×ˢ P.S)) :
    ContDiffOn ℝ ∞ (seedMaster_lowBasePotential P k₂ d₂) (P.U ×ˢ P.S) := by
  have hOpen := P.open_u.prod P.open_s
  obtain ⟨hA,hF⟩ := seedUpper_sliceSmooth hOpen P.fields.smooth.2.2
  have hFr := (seedUpper_sliceSmooth hOpen hF).2
  have hD : ContDiffOn ℝ ∞ (fun p : QuotientPoint => 1 + p.2^2 * d₂ p) (P.U ×ˢ P.S) :=
    contDiffOn_const.add ((contDiffOn_snd.pow 2).mul hd₂)
  exact ((hk₂.sub hd₂).neg).add
    (((contDiffOn_const (c := c.gamma / 2)).mul
      (((contDiffOn_const (c := (2 : ℝ))).mul hA).sub (hD.mul hF))).mul
      ((contDiffOn_snd.mul hFr).add hF))

private theorem seedMaster_lowBasePotential_eq (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {k₂ d₂ : QuotientPoint → ℝ}
    {p : QuotientPoint} (hp : p ∈ P.U ×ˢ P.S) (hr : 0 < p.2)
    (hk : P.fields.k p = 1 + p.2^2 * k₂ p) (hV : P.fields.V p = p.2 + p.2^3 * d₂ p) :
    monopoleD P p = 1 + p.2^2 * d₂ p ∧
      monopoleK P p = seedMaster_lowBasePotential P k₂ d₂ p := by
  have hD : monopoleD P p = 1 + p.2^2 * d₂ p := by
    change P.fields.V p / p.2 = _
    rw [hV]
    field_simp [hr.ne']
  have hDr := (P.highPolar_coefficient_derivatives hχ hz hp hr).1.deriv
  change radialSliceDeriv (monopoleD P) p = (P.fields.k p - monopoleD P p) / p.2 at hDr
  refine ⟨hD,?_⟩
  unfold monopoleK monopoleG monopoleMu seedMaster_lowBasePotential
  dsimp only
  rw [hDr,hk,hD,hV]
  field_simp [hr.ne']
  ring

/-- The dipole entry of the unreconstructed polar coefficient has the
same smooth remainder as the monopole base coefficient. -/
theorem SeedDiamondRawInputs.seedMaster_dipoleBasePotentialRemainder
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    ∃ R : QuotientPoint → ℝ, ContDiffOn ℝ ∞ R (P.U ×ˢ P.S) ∧
      ∀ p ∈ (P.realize hχ hz).patch,
        seedHighPolarK P 2 p 1 1 + 2 * P.fields.k p / p.2^2 = R p := by
  obtain ⟨k₂,d₂,_,hk₂,hd₂,_,hEq⟩ := P.seedMaster_speedJets hχ hz
  refine ⟨seedMaster_lowBasePotential P k₂ d₂,seedMaster_lowBasePotential_smooth P hk₂ hd₂,?_⟩
  intro p hp
  have hp₀ : p ∈ P.U ×ˢ P.S := ⟨hp.1,hp.2.1⟩
  obtain ⟨hk,hV,_⟩ := hEq p hp₀
  rw [← (seedMaster_lowBasePotential_eq P hχ hz hp₀ hp.2.2 hk hV).2]
  simp only [seedHighPolarK,Matrix.of_apply,Matrix.cons_val_one,Matrix.cons_val_zero,monopoleK,monopoleMu]
  ring

end QG.Scalar.Laboratory
