import QG.Scalar.Scattering.Trees.Expansion.FastTreeHard
import QG.Scalar.Scattering.RegisteredMeasurements

/-! Both physical five-leg readings on the registered fitted selection.
The comparison uses the original marks at the two different dates.
Only the general late and one-soft tests remain on these ends. -/

noncomputable section

namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Witness Boson Canonical QG.Approximation ParticleCalibration Fields
open Recognition QG.Scalar.Integration.RegisteredSplitting DatedFlightColumns

variable {c : Constants} {A : CollisionData}

section
variable {x : Realized c} {p : Packets x}
    {f : Factors x} {w : Field x} {z : Residues p f w} {M : Ends z} {S : Sectors x.H}
    {T : Op x.H} {W : RadialDelay.Windows} {start : ℝ}
    {N : ℕ} {windows : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {j₀ : ℕ} {Z Q : Unitary x.H x.H}

/-- At total weight three the outer identities are needed only
through six particles. The two spectral resolutions and both finite
families of ordered columns are obtained here. -/
theorem Calibrated.markedDated (h : Calibrated p A f W start)
    (ha : Assigned x f) (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (gain : LowerGainOrdinaryRows p A) (hF : x.F = S.fock c.hbar)
    (hs : Scheduled W j₀ windows) (hd : 25 ≤ windows.d)
    (hZ : windows.Rotation C (ramp c) (profile c) S Z)
    (hT : OrderedVertex S (lateShear c) T) (white : WhiteBasis)
    (hx : x.θ.boundary = (lateShear c).boundary S white)
    (hvac : z.vacuum = fun j g => x.J (cutMark (lateShear c) S white j g))
    (hm : OrderedColumns S T M) (hreg : f.regular = Z.trans Q) {e : ℝ} (he : 0 < e)
    (hfix : ∀ Y ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x e v → finiteCount x 6 v → Y v = v) :
    MarkedDatedFive M := by
  obtain ⟨Γ,hΓ,hW⟩ := SplittingWindows.Rotation.dated
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 hF hd hZ
  choose clock hU hl using hW
  let D := fun i : Fin 2 → MarkKind => Classical.choice (datedFlight_columns z S T hF i)
  let B := fun i : Fin 3 → MarkKind => Classical.choice (datedFlight_columns z S T hF i)
  apply MarkedDatedFive.of_expansion D B hm hT white hF hΓ R ha h hreg he hfix
  exact DatedFiveLimit.of_cubic h ha R hp gain hF M hd hs hU hl hΓ hT white hx hvac D B
    (DatedThirdLimit.physical D B hT white hF hs hd hΓ hU hl)

end

namespace Selection

variable {τ : ℝ} (D : SmoothMixedCollision c A τ)
    (S : Selection c (adjusted A D.adjustment))
local notation "V₀" => physicalReserveData S.core.fullSignedRealization S.blocks
  (trialPhysicalLogCutoff c) S.reserve

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000

/-- The common low interval from the registered installation suffices for both normalized
probabilities. The output retains the same field, ordered ends and witness for the Theorems
5 and 16 applications. -/
theorem registeredFive (h₀ : A.adjust = 0)
    {σ : ℝ} {T : Table c}
    (C : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower T)
    {U : UpperClock.Data S.design V₀} (he : U.fit = S.fit) (hfit : FittedFieldAction S.fit)
    {N j₀ : ℕ} {cube : WickVertexCubeFamily N} {ε : ℝ}
    (Z : Choice c cube 25 ε j₀ S.design.windows)
    {Q V B K O E : FactorMap (elementaryBoundary c)} (tail : FieldTail Q V B K O E)
    (m k : ℕ → ℕ) (o s : OperatingData completedHilbert) :
    let F := family C.particle (factor S.core (S.bounds U he)) (Z.regular Q) V B K O E
    let plans := QG.Scalar.Integration.registeredPlans F m k
    let ops := operating S.core o
    let X := QG.Scalar.Integration.finalCut F plans.1 ops
    let p := atCut F plans.1 ops S.core.fullSignedPackets
    let f := QG.Scalar.Integration.registeredFactors F plans.1 ops
    let w := Fields.field F.finalLaws plans.1 ops
    ∀ e > (0 : ℝ), (∀ Y ∈
      [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q.map],
      ∀ v, boundedEnergy X e v → Y v = v) →
    QG.Scalar.Integration.RegisteredPair F plans.1 plans.2 ops s ∧
    Calibrated p (adjusted A D.adjustment) f S.design.windows S.fit.region.carrierStart ∧
    CompleteWaves p f ∧ PoleCorrelation w ∧ BookPair c (adjusted A D.adjustment) ∧
    ∃ (z : Residues p f w) (M : Ends z) (T : Op X.H),
      z.D = markOperator w ∧
      z.vacuum = (fun j g => X.J (cutMark (lateShear c) completedSectors whiteBasis j g)) ∧
      OrderedVertex completedSectors (lateShear c) T ∧ OrderedColumns completedSectors T M ∧
      AnnularFieldLimits M ∧ FieldWaves M ∧ MarkedDatedFive M ∧
      Canonical.FiveLegs M ∧ BothProbabilities M ∧
      ((∀ d ≥ 4, ∃ b P : ℝ, 0 < P ∧ UniformDatedEnergyPairings M d b P) →
        SoftColumns M → Canonical.Scattering w f ∧ RadialAssignment.Selected w f ∧
          ScatteringWith true w f) := by
  intro F plans ops X p f w e he₀ hfix
  obtain ⟨reg,hcal,hw,hpole,hpair,z,M,T',hD,hvac,hT,hm,hfield,hwaves,_,huse⟩ :=
    S.registeredMeasurements D h₀ C he hfit Z tail m k o s
  obtain ⟨_,_,R,_,_,_,_,hp,_⟩ :=
    S.registeredPrescription C (S.bounds U he) (Z.regular Q) V B K O E m k o s
  have hmarks : MarkedDatedFive M :=
    hcal.markedDated reg.1.2.2 R hp S.gain rfl Z.scheduled Z.start Z.rotation
      hT whiteBasis rfl hvac hm (Q := Q.map) rfl he₀ (fun Y hY v hv _ => hfix Y hY v hv)
  exact ⟨reg,hcal,hw,hpole,hpair,z,M,T',hD,hvac,hT,hm,hfield,hwaves,hmarks,huse hmarks⟩

end Selection

end QG.Scalar.Scattering.RadialRegistration
