import QG.Scalar.Scattering.LateTime.Angles.LatePairings
import QG.Scalar.Scattering.RegisteredSoft

/-! On the installed physical columns, isolate the remaining short
products and the change of measured marks. Retain the radial assignment. -/

noncomputable section
namespace QG.Scalar.Scattering.RadialRegistration.Selection
open ScalarModel Witness Boson Canonical QG.Approximation ParticleCalibration Fields
open QG.Scalar.Integration.RegisteredSplitting

variable {c : Constants} {A : CollisionData} {τ : ℝ} (D : SmoothMixedCollision c A τ)
    (S : Selection c (adjusted A D.adjustment))
local notation "V₀" => physicalReserveData S.core.fullSignedRealization S.blocks
  (trialPhysicalLogCutoff c) S.reserve

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000

theorem registeredLate (h₀ : A.adjust = 0)
    {σ : ℝ} {T : Table c}
    (C : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower T)
    {U : UpperClock.Data S.design V₀} (he : U.fit = S.fit) (hfit : FittedFieldAction S.fit)
    {N j₀ : ℕ} {cube : WickVertexCubeFamily N} {ε : ℝ}
    (Z : Choice c cube 25 ε j₀ S.design.windows)
    {Q V B K O E : FactorMap (elementaryBoundary c)} (tail : FieldTail Q V B K O E)
    (hprice : ∀ {x : Realized c} (p : Packets x), LateOrdinaryRows p (adjusted A D.adjustment))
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
    ∃ R : RadialProduct.Data p (adjusted A D.adjustment) f,
      R.M = S.mesh ∧ R.low.apply = S.low.apply ∧ R.upper.fit.map = U.fit.map ∧
      R.ϑ = trialPhysicalLogCutoff c ∧ R.bands = canonicalActiveBands ∧
      (∀ out, R.EndGraphBounds out) ∧ LowerClockPrescription R.low ∧
    ∃ (z : Residues p f w) (M : Ends z) (T : Op X.H),
      z.D = markOperator w ∧
      z.vacuum = (fun j g => X.J (cutMark (lateShear c) completedSectors whiteBasis j g)) ∧
      OrderedVertex completedSectors (lateShear c) T ∧ OrderedColumns completedSectors T M ∧
      AnnularFieldLimits M ∧ FieldWaves M ∧ MarkedDatedFive M ∧
      Canonical.FiveLegs M ∧ BothProbabilities M ∧ SoftDatedColumns M ∧ SoftColumns M ∧
      (∀ d ≤ 5, ∃ b : ℕ, ∃ H > (0 : ℝ), ∀ r s, 2 ≤ r → 2 ≤ s → r+s = d →
        LateIdentity M r s b H) ∧
      ((∀ r s, 3 ≤ r → 3 ≤ s → ∃ b H,
          LateShortProducts p (adjusted A D.adjustment) R.ϑ R.bands r s b H) →
        (∀ r s, 2 ≤ r → 2 ≤ s → ∃ b H, LateMarkedChange M r s b H) →
        Canonical.Scattering w f ∧ RadialAssignment.Selected w f ∧
        ScatteringWith true w f) := by
  intro F plans ops X p f w e he₀ hfix
  obtain ⟨reg,hcal,hw,hpole,hpair,_,_,_,_,_,_,z,M,T',hD,hvac,hT,hm,
    hfield,hwaves,marks,five,both,hd,hs,huse⟩ :=
    S.registeredSoft D h₀ C he hfit Z tail m k o s e he₀ hfix
  let b := S.bounds U he
  have hf : F.radial.map = RadialProduct.comparison S.low U := rfl
  let R₀ := RadialProduct.assemble S.low U b.mass b.above b.outside b.shift
    (f := factors F ops) hf
  let R : RadialProduct.Data p (adjusted A D.adjustment) f := product F plans.1 ops R₀
  have hG := (b.register (factors F ops) hf).1
  have h := b.prescription
  obtain ⟨G⟩ := h.gated
  let G' : LowerClockGatedOperator p (adjusted A D.adjustment) R.ϑ R.bands (c.mass * R.M.B) :=
    ⟨G.op,G.skew,G.energy,G.entry⟩
  have hp : LowerClockPrescription R.low := ⟨h.ordinary,h.rows,⟨G'⟩,h.half,h.shifts⟩
  refine ⟨reg,hcal,hw,hpole,hpair,R,rfl,rfl,rfl,rfl,rfl,
    fun out => product_graphs F plans.1 ops R₀ out (hG out),hp,z,M,T',hD,hvac,hT,hm,
    hfield,hwaves,marks,five,both,hd,hs,
    hcal.late_identity_low M R hp reg.1.2.2.1 S.gain (hprice p),?_⟩
  intro hshort hmarks
  exact huse fun d _ => hcal.late_pairings M R hp reg.1.2.2.1 S.gain (hprice p) d
    (fun r s hr hs _ => hshort r s hr hs) (fun r s hr hs _ => hmarks r s hr hs)

end QG.Scalar.Scattering.RadialRegistration.Selection
