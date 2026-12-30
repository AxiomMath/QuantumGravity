import QG.Scalar.Integration.Experiments.RegisteredLateAt
import QG.Scalar.Scattering.Theorem5
import QG.Scalar.Measurements.Laboratory.MarkedLaboratory

noncomputable section

open Set

namespace QG.Scalar.Integration.Marked

open ScalarModel Boson Witness Canonical Fields Scattering Scattering.ParticleCalibration
open RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3500000

set_option backward.isDefEq.respectTransparency false in
/-- The measured collision yields the selected radial assignment and both
scattering formulations on the registered slab, with its two radial ends
and principal rotation. -/
theorem laboratory_scattering {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {A : CollisionData} {ρ : ℝ}
    (collision : SmoothMixedCollision c A ρ)
    (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
    (h₀ : A.adjust = 0)
    (prices : ∀ {x : Realized c} (p : Packets x), LateOrdinaryRows p (adjusted A collision.adjustment))
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (hU : U.fit = S.fit) (action : FittedFieldAction S.fit)
    {n j₀ : ℕ} {η : ℝ} {cube : WickVertexCubeFamily n}
    (Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows)
    (Q V binding clock occupied emission : FactorMap (elementaryBoundary c))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)
    (tail : RadialRegistration.FieldTail Q V binding clock occupied emission) {e : ℝ} (he : 0 < e)
    (fixes : ∀ Y ∈ [emission.map, occupied.map, clock.map.symm, binding.map, V.map, Q.map],
      ∀ v, boundedEnergy (RadialRegistration.base c) e v → Y v = v) :
    let P := calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V
    let F := P.extend binding clock occupied emission
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    let r := QG.Scalar.Measurements.Laboratory.registered D F p o
    Canonical.RadialAssignment.Selected r.field r.factors ∧
      Canonical.Scattering r.field r.factors ∧ Canonical.ScatteringWith true r.field r.factors ∧
      Canonical.RadialGroup.RadialEnds r.factors ∧ Canonical.ExtraRotation.Principal r.factors := by
  intro P F p o r
  let X := finalCut F p o
  let f := registeredFactors F p o
  obtain ⟨reg, hCal, _, pole, pair, R, _, _, _, _, bands, _, prescription,
    _, _, _, _, vacuum, order, columns, annular, _⟩ :=
    S.registeredLate collision h₀ cal hU action Z tail prices m k o
      (operating S F ps G .stopped) e he fixes
  obtain ⟨_, _, _, _, _, _, _, selected, book⟩ :=
    hCal.scatteringReadings (Q := Q.map) collision reg.1.2.2 R bands prescription S.gain
      (prices _) rfl order whiteBasis rfl vacuum columns Z.scheduled Z.start Z.rotation rfl he
      fixes pole annular pair
  have principal : ExtraRotation.Principal f := by
    apply principalOfPlacement X f reg.1.2.2
    intro v
    apply tail.place
    unfold finiteCount
    norm_num only [Nat.cast_ofNat]
    let P₂ := X.F.number.P (Iic 2)
    change (P₂ * P₂) v = P₂ v
    unfold P₂
    rw [← X.F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  obtain ⟨hSelected, hArticle, hEnds, hPrincipal⟩ :=
    D.selectedScattering F p o selected hCal.ends principal
  refine ⟨hSelected, hArticle, ?_, hEnds, hPrincipal⟩
  obtain ⟨recoil, pole, cluster, A', packets, z, ends, generator, ceilings, separation,
    deflection, escape, subleading, complete, waves, hard, five, both, soft, pair⟩ := book
  let packets' := ChartRestriction.packets X D.positive D.chart packets
  let z' : Residues packets' r.factors r.field := { z with }
  let ends' : Ends z' := { ends with }
  exact ⟨recoil, pole, ChartRestriction.cluster X D.positive D.chart cluster, A', packets', z',
    ends', generator, ceilings, separation, deflection, escape, subleading, complete, waves,
    hard, five, both, soft, pair⟩

end QG.Scalar.Integration.Marked
