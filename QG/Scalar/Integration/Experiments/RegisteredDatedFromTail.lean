import QG.Scalar.Integration.Experiments.RegisteredDatedOnMarked

/-! The dated measurements and their smaller-chart restrictions from
the field tail and the low-energy identities of the marked family. -/

noncomputable section

namespace QG.Scalar.Integration.Marked

open ScalarModel Witness Boson Canonical QG.Approximation Fields
open Scattering Scattering.ParticleCalibration Scattering.RadialRegistration
open QG.Scalar.Geometry (CalibrationFit)
open RegisteredEnergyOrigin (Probe Grants)

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- The same six low-energy identities give the two dated probabilities.
The placement identity in the field tail supplies the principal rotation
on every smaller registered chart of the same family. -/
theorem dated_of_tail {c : Constants} {A : CollisionData} {ρ : ℝ}
    (D : SmoothMixedCollision c A ρ) (S : Selection c (adjusted A D.adjustment))
    (h₀ : A.adjust = 0) {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (he : U.fit = S.fit) (hfit : FittedFieldAction S.fit)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V : FactorMap (elementaryBoundary c))
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table W N} {O : RegisteredReserveInputs (.marked T)}
    (L : Marked.Opening O) (H : L.Bounds) (m k : ℕ → ℕ)
    (ps : CalibrationFit → List Probe) (G : Grants) :
    let P := calibratedPrincipal S cal (S.bounds U he) (Z.regular Q) V
    let F := L.family H P
    let p := (registeredPlans F m k).1
    let q := (registeredPlans F m k).2
    let o := RegisteredEnergyOrigin.operating S F ps G
    let X := finalCut F p (o .final)
    let f := registeredFactors F p (o .final)
    ∀ (_tail : RadialRegistration.FieldTail Q V
        (QG.Scalar.Binding.PrivateBinding.bind T) (L.rotation H P) O.occupied (L.emission H))
      (e : ℝ), 0 < e →
      (∀ Y ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q.map],
        ∀ v, boundedEnergy X e v → Y v = v) →
      DatedAt D S F p q ps G := by
  intro P F p q o X f tail e he₀ fix
  unfold DatedAt
  intro _ _ _ _ packets w
  obtain ⟨reg, hcal, hw, hpole, hpair, z, M, T', hD, hvac, hT, hm, hfield, hwaves,
    marks, hf, both, huse⟩ :=
    S.registeredFive D h₀ cal he hfit Z tail m k (o .final) (o .stopped) e he₀ fix
  have principal : ExtraRotation.Principal f := by
    apply principalOfPlacement X f reg.1.2.2
    intro v
    have hc : finiteCount X 2 (X.F.number.P (Set.Iic 2) v) := by
      unfold finiteCount
      norm_num only [Nat.cast_ofNat]
      let P₂ := X.F.number.P (Set.Iic 2)
      change (P₂ * P₂) v = P₂ v
      unfold P₂
      rw [← X.F.number.inter _ _ measurableSet_Iic measurableSet_Iic, Set.inter_self]
    exact tail.place _ hc
  refine ⟨reg, hcal, hw, hpole, hpair, z, M, T', hD, hvac, hT, hm, hfield, hwaves,
    marks, hf, both, ?_⟩
  intro dated soft
  obtain ⟨original, selected, full⟩ := huse dated (hcal.soft_of_dated D soft)
  exact ⟨original, selected, full, fun R =>
    R.selectedScattering F p (o .final) selected hcal.ends principal⟩

end QG.Scalar.Integration.Marked
