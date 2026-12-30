import QG.Scalar.Fields.Flight.Ward.FlightFrameWardLocal

/-! Evaluation of the momentum columns at an arbitrary positive sphere. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory

open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarB seedHighPolarM seedHighPolarX seedHighPolarY seedHighPolarW
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private polarEntries polarColumns from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private SeedDiamondRawInputs.seedMaster_localGaugeBackgroundJets
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLocalGaugeMomentum

set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

theorem flight_frame_ward_columns
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {p : QuotientPoint} (hp : p ∈ (P.realize hχ hz).patch)
    (a y α yu αu : ℝ) :
    let r := p.2
    let k := P.fields.k
    let m := fun q : QuotientPoint => k q/q.2^2
    let d := fun q : QuotientPoint => P.fields.V q/q.2
    let β₀ := a*r*y/2
    let βr := a/2*(y+r*m p*α)
    let βu := a*r*yu/2
    let U := -yu + m p*(d p*α+β₀)
    let Ur := -(fderiv ℝ m p (1,0)*α+m p*αu) +
      fderiv ℝ m p (0,1)*(d p*α+β₀) + m p*(fderiv ℝ d p (0,1)*α+βr)
    let ℓ := αu+βr+(fderiv ℝ k p (1,0)*α+fderiv ℝ k p (0,1)*β₀)/k p
    let w := r*(fderiv ℝ d p (1,0)*α+fderiv ℝ d p (0,1)*β₀ +
      d p*αu+2*βu-d p*βr)
    let q : Duo := ![y,α]
    flightFrameWardMomentum P a p (seedHighPolarB P a p *ᵥ q) U Ur ℓ w =
      seedHighPolarM P a p *ᵥ q := by
  intro r k m d β₀ βr βu U Ur ℓ w q
  have hp' : p ∈ P.U ×ˢ P.S := ⟨hp.1, hp.2.1⟩
  have hr : 0 < r := hp.2.2
  have hr₀ : p.2 ≠ 0 := hr.ne'
  have hk : P.fields.k p ≠ 0 := (P.fields.k_pos p hp').ne'
  have hγ := (QG.Geometry.gamma_pos c).ne'
  let f := radialSliceDeriv P.fields.φ p
  let g := monopoleG P p
  let V := P.fields.V p
  let ku := fderiv ℝ k p (1,0)
  let kr := c.gamma/4*r*k p*f^2
  let Vu := ku/k p*V+c.gamma/2*g*(g-V*f)
  obtain ⟨hkr, hmr, hmu, hdr, hdu⟩ :=
    SeedDiamondRawInputs.seedMaster_localGaugeBackgroundJets P hχ hz hp' hr
  change fderiv ℝ k p (0,1) = kr at hkr
  change fderiv ℝ m p (0,1) = kr/r^2-2*k p/r^3 at hmr
  change fderiv ℝ m p (1,0) = ku/r^2 at hmu
  change fderiv ℝ d p (0,1) = (k p-d p)/r at hdr
  change fderiv ℝ d p (1,0) = Vu/r at hdu
  dsimp only [Ur, ℓ, w]
  rw [hkr, hmr, hmu, hdr, hdu]
  apply funext
  rw [Fin.forall_fin_two]
  constructor <;>
    norm_num [flightFrameWardMomentum, seedHighPolarB, seedHighPolarM, seedHighPolarX,
      seedHighPolarY, seedHighPolarW, polarEntries, polarColumns, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, q, U, β₀, βr, βu, r, k, V, d, m, f, g, Vu, kr, ku, monopoleG] <;>
    field_simp [hk, hr₀, hγ] <;> ring

end QG.Scalar.Fields
