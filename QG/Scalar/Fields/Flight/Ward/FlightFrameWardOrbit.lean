import QG.Scalar.Fields.Flight.Ward.FlightFrameWardProject
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardResidual
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardColumns

/-! The two remaining cut coordinates account for the entire
difference between the moved and locally corrected momenta. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open QG.Canonical.Null (tangentMix tangentBlock)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarB seedHighPolarM from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedHighPolarX seedHighPolarY from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private polarColumns from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedMasterEven_angular_ge from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven
open private lowRim_polarA_zero from QG.Scalar.Measurements.NullFaces.Flux.SeedLowRimLocal

private theorem ward_momentum_add (P : SeedDiamondRawInputs e z τ b) (a : ℝ) (p : QuotientPoint)
    {X X₀ X₁ : Duo} {u v l w u₀ v₀ l₀ w₀ u₁ v₁ l₁ w₁ : ℝ}
    (hX : X = X₀ + X₁) (hl : l = l₀ + l₁) (hw : w = w₀ + w₁)
    (h : a ≠ 0 → u = u₀ + u₁ ∧ v = v₀ + v₁) :
    flightFrameWardMomentum P a p X u v l w =
      flightFrameWardMomentum P a p X₀ u₀ v₀ l₀ w₀ +
      flightFrameWardMomentum P a p X₁ u₁ v₁ l₁ w₁ := by
  rw [hX,hl,hw]
  apply funext
  rw [Fin.forall_fin_two]
  by_cases ha : a = 0
  · constructor <;> simp [flightFrameWardMomentum,ha] <;> ring
  obtain ⟨hu,hv⟩ := h ha
  rw [hu,hv]
  constructor <;> simp [flightFrameWardMomentum] <;> ring

theorem flight_frame_ward_orbit
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {J R A : Source}
    (hR : Green c (P.realize hχ hz).g (P.realize hχ hz).field (P.realize hχ hz).slab J R true)
    (hA : Green c (P.realize hχ hz).g (P.realize hχ hz).field (P.realize hχ hz).slab J A false)
    (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics) (j : ModeIndex)
    {p : QuotientPoint} (hp : p ∈ (P.realize hχ hz).patch) :
    let D := P.realize hχ hz
    let W := SeedMasterAmplitude.project D H j (movePoints D.g D.field (A-R) V.ξ)
    let Y := flightFrameWardLocal P hχ hz H j (A-R) p
    let X := P.polarLieCoordinate V.ξ
    let q : Duo := ![seedPolarLieY H j X p,seedPolarLieAlpha H j X p]
    seedMasterReducedH c (angular j) W.shear W.scalar p =
      Y.1 + seedHighPolarB P (angular j) p *ᵥ q ∧
    seedMasterReducedMomentum P (angular j) W.shear W.scalar W.shift W.lapse W.clock p =
      Y.2 + seedHighPolarM P (angular j) p *ᵥ q := by
  intro D W Y X q
  let a := angular j
  let α := seedPolarLieAlpha H j X
  let y := seedPolarLieY H j X
  let yu := fderiv ℝ y p (1,0)
  let αu := fderiv ℝ α p (1,0)
  let L : Source := (ScalarModel.Null.lie D.g V.ξ, fun q => fderiv ℝ D.field q (V.ξ q))
  let Z := SeedMasterAmplitude.project D H j L
  let F := SeedMasterAmplitude.project D H j (A-R)
  let ρ := flightFrameWardRadial D H j (A-R).1 p
  let B := flightFrameWardMixed D H j (A-R).1
  let T := flightFrameWardTrace D H j (A-R).1
  let r := p.2
  let k := P.fields.k
  let m := fun q : QuotientPoint => k q/q.2^2
  let d := fun q : QuotientPoint => P.fields.V q/q.2
  let β₀ := a*r*y p/2
  let βr := a/2*(y p+r*m p*α p)
  let βu := a*r*yu/2
  let U := -yu + m p*(d p*α p+β₀)
  let Ur := -(fderiv ℝ m p (1,0)*α p+m p*αu) +
    fderiv ℝ m p (0,1)*(d p*α p+β₀) + m p*(fderiv ℝ d p (0,1)*α p+βr)
  let ℓ := αu+βr+(fderiv ℝ k p (1,0)*α p+fderiv ℝ k p (0,1)*β₀)/k p
  let w := r*(fderiv ℝ d p (1,0)*α p+fderiv ℝ d p (0,1)*β₀ +
    d p*αu+2*βu-d p*βr)
  let t := fderiv ℝ T p (0,1) + a*r*B p/2
  let δU := m p*T p
  let δUr := -fderiv ℝ B p (1,0) + fderiv ℝ m p (0,1)*T p + m p*(d p*ρ+t)
  let δℓ := t + fderiv ℝ k p (0,1)*T p/k p + d p*ρ
  let δw := r*(fderiv ℝ d p (0,1)*T p + 2*fderiv ℝ T p (1,0) - d p*t - (d p)^2*ρ)
  obtain ⟨hs,hψ,hu,hur,hl,hw⟩ := flight_frame_ward_project P hχ hz hR hA V H j hp
  change W.shear p = F.shear p + Z.shear p at hs
  change W.scalar p = F.scalar p + Z.scalar p at hψ
  change W.shift p = F.shift p + Z.shift p at hu
  change radialSliceDeriv W.shift p = radialSliceDeriv F.shift p + radialSliceDeriv Z.shift p at hur
  change W.lapse p = F.lapse p + Z.lapse p at hl
  change W.clock p = F.clock p + Z.clock p at hw
  obtain ⟨hS,hY,hL,hW,hU⟩ := flight_frame_ward_residual P hχ hz V H j hp
  change Z.scalar p = angularSliceDeriv P.fields.φ p * α p +
    radialSliceDeriv P.fields.φ p * β₀ - radialSliceDeriv P.fields.φ p * T p at hS
  change 2 < a → Z.shear p = y p at hY
  change Z.lapse p = ℓ - δℓ at hL
  change Z.clock p = w - δw at hW
  change a ≠ 0 → Z.shift p = U - δU ∧ radialSliceDeriv Z.shift p = Ur - δUr at hU
  have hH : seedMasterReducedH c a W.shear W.scalar p =
      Y.1 + seedHighPolarB P a p *ᵥ q := by
    apply funext
    rw [Fin.forall_fin_two]
    constructor
    · change polarA c a * (r * W.shear p) = polarA c a * (r * F.shear p) + _
      rw [hs]
      simp [seedHighPolarB,seedHighPolarX,polarColumns,q,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
      by_cases hdeg : 2 ≤ j.degree
      · have ha : 2 < a := lt_of_lt_of_le (by norm_num : (2:ℝ) < 6)
          (seedMasterEven_angular_ge hdeg)
        rw [hY ha]
        dsimp only [r,y]
        ring
      · have hzero : polarA c a = 0 := lowRim_polarA_zero j (Nat.lt_of_not_ge hdeg)
        simp [hzero]
    · change r * W.scalar p = r * (F.scalar p - radialSliceDeriv P.fields.φ p * T p) + _
      rw [hψ,hS]
      simp [seedHighPolarB,seedHighPolarY,polarColumns,q,monopoleG,Matrix.mulVec,dotProduct,
        Fin.sum_univ_two,β₀,r,α,y]
      ring
  refine ⟨hH,?_⟩
  have hM : flightFrameWardMomentum P a p (seedHighPolarB P a p *ᵥ q) U Ur ℓ w =
      seedHighPolarM P a p *ᵥ q := flight_frame_ward_columns P hχ hz hp a (y p) (α p) yu αu
  change flightFrameWardMomentum P a p (seedMasterReducedH c a W.shear W.scalar p)
      (W.shift p) (radialSliceDeriv W.shift p) (W.lapse p) (W.clock p) =
    flightFrameWardMomentum P a p Y.1 (F.shift p - δU) (radialSliceDeriv F.shift p - δUr)
      (F.lapse p - δℓ) (F.clock p - δw) + seedHighPolarM P a p *ᵥ q
  rw [← hM]
  apply ward_momentum_add P a p hH
  · rw [hl,hL]
    ring
  · rw [hw,hW]
    ring
  · intro ha
    rw [hu,hur,(hU ha).1,(hU ha).2]
    constructor <;> ring

end QG.Scalar.Fields
