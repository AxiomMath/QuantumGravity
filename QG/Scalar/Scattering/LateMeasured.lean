import QG.Scalar.Scattering.LateSite
import QG.Scalar.Scattering.RegisteredLate
import QG.Scalar.Integration.Operations.RegisteredWavePair
import QG.Scalar.Laboratory.CalibrationData
import QG.Scalar.Laboratory.NewtonEscapeSensor

/-! Choose the physical site and the two measured columns before the
late hard tests. The stationary estimate, the two fast experiments and
the soft experiments then hold at arbitrary physical constants. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering.RadialRegistration

open ScalarModel Witness Boson Canonical QG.Approximation ParticleCalibration Fields QG.Scalar.Integration
open Recognition QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Integration.RegisteredEnergyOrigin (Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open private momentum_shift_zero from QG.Scalar.Laboratory.NewtonEscapeSensor

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 5200000

/-- The same calibrated site supplies all the measured clauses. Retain
the exact rotation, common low interval, ordered data and radial product
for evaluating the two remaining late estimates. -/
theorem exists_measured (c : Constants) :
    ∃ (x : Realized c) (w : Field x) (f : Factors x),
      ScalarContinuum x ∧ Assigned x f ∧ Canonical.FactorBounds f ∧
      Recoil c ∧ PoleCorrelation w ∧ Cluster x ∧ RadialGroup.RadialEnds f ∧
    ∃ (A : CollisionData) (τ : ℝ) (D : SmoothMixedCollision c A τ),
      A.adjust = 0 ∧
    let K := adjusted A D.adjustment
    ∃ (p : Packets x) (z : Residues p f w) (M : Ends z) (R : RadialProduct.Data p K f),
      GeneratorLaw p K true ∧ Ceilings p K ∧ WindowSeparation K c ∧ DeflectionLaw p K ∧
      MixedEscape p ∧ Subleading p K ∧ CompleteWaves p f ∧ FieldWaves M ∧
      Canonical.FiveLegs M ∧ BothProbabilities M ∧ SoftColumns M ∧ BookPair c K ∧
      (∀ d ≥ 4, ∃ b : ℝ, ∀ r s, 2 ≤ r → 2 ≤ s → r+s = d →
        ∀ P : Set (Shell r), ∀ Q : Set (Shell s), Hard P Q →
        ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported P u → supported Q v →
          Integrable (contraction (treeEntry c) (symmetrize u) (symmetrize v)) (p.measure r s) ∧
          hardError M none none u v a none ≤ B * a^d * (1+|Real.log a|)^b *
            normSector (cartesian c u) * normSector (cartesian c v)) ∧
      (∀ d ≤ 5, ∃ b : ℕ, ∃ H > (0 : ℝ), ∀ r s, 2 ≤ r → 2 ≤ s → r+s = d →
        LateIdentity M r s b H) ∧
      R.ϑ = trialPhysicalLogCutoff c ∧ R.bands = canonicalActiveBands ∧
      (∀ out, R.EndGraphBounds out) ∧ LowerClockPrescription R.low ∧
      LowerGainOrdinaryRows p K ∧ LateOrdinaryRows p K ∧
      z.D = markOperator w ∧ AnnularFieldLimits M ∧ MarkedDatedFive M ∧ SoftDatedColumns M ∧
      (∃ (W : RadialDelay.Windows) (start : ℝ) (S : Sectors x.H) (T : Op x.H)
          (Z Q : Unitary x.H x.H) (n j₀ : ℕ) (cube : WickVertexCubeFamily n)
          (windows : SplittingWindows n c),
        Calibrated p K f W start ∧ x.F = S.fock c.hbar ∧
        x.θ.boundary = (lateShear c).boundary S whiteBasis ∧
        z.vacuum = (fun j g => x.J (cutMark (lateShear c) S whiteBasis j g)) ∧
        OrderedVertex S (lateShear c) T ∧ OrderedColumns S T M ∧
        Scheduled W j₀ windows ∧ 25 ≤ windows.d ∧
        windows.Rotation cube (ramp c) (profile c) S Z ∧ f.regular = Z.trans Q ∧
        ∃ e > (0 : ℝ), ∀ Y ∈ [f.emission, f.occupied, f.clockRotation.symm,
          f.binding, f.placement, Q], ∀ v, boundedEnergy x e v → Y v = v) ∧
      ((∀ r s, 3 ≤ r → 3 ≤ s → ∃ b H, LateShortProducts p K R.ϑ R.bands r s b H) →
        (∀ r s, 2 ≤ r → 2 ≤ s → ∃ b H, LateMarkedChange M r s b H) →
        HardEstimates M ∧ RadialAssignment.Selected w f ∧ Canonical.Scattering w f ∧
        ScatteringWith true w f) := by
  obtain ⟨A,τ,D,h₀,hprice,S,hfit,σ,table,⟨cal⟩,U,he,
    n,j₀,cube,ε,Z,Q,V,B,clock,O,E,tail,e,he₀,hfix⟩ := exists_late_site c
  let F := family cal.particle (factor S.core (S.bounds U he)) (Z.regular Q) V B clock O E
  let pulse (p : Test) : Probe := fun _ => ⟨momentumPulse p, momentum_shift_zero p⟩
  let ps : CalibrationFit → List Probe := fun _ => [pulse QG.Scalar.Laboratory.calibrationInner, pulse QG.Scalar.Laboratory.calibrationOuter]
  let requests : Grants := fun _ _ _ => False
  let o := RegisteredEnergyOrigin.operating S F ps requests
  let plan := (registeredPlans F Nat.succ (fun j => j+2)).1
  let x := finalCut F plan (o .final)
  let w := Fields.field F.finalLaws plan (o .final)
  let f := registeredFactors F plan (o .final)
  let p := atCut F plan (o .final) S.core.fullSignedPackets
  obtain ⟨reg,hcal,hw,hpole,hpair,R,_,_,_,hϑ,hbands,hgraph,hp,z,M,T,hD,hvac,hT,hm,
    hfield,hwaves,marks,five,both,hd,hs,hlow,huse⟩ :=
    S.registeredLate D h₀ cal he hfit Z tail hprice Nat.succ (fun j => j+2)
      (o .final) (o .stopped) e he₀ hfix
  have cl := cluster_collision completedSectors rfl hcal.core hcal.generator hp.ordinary hp.rows
  have stat := hcal.core.hardError_undated_installed hcal.generator hp.ordinary
    D.solution.chargePrice M
  refine ⟨x,w,f,reg.1.1,reg.1.2.2,reg.2.1,recoil_canonical_polynomial c,hpole,cl,hcal.ends,
    A,τ,D,h₀,p,z,M,R,hcal.generator,hcal.ceilings,hcal.separation,hcal.deflection,
    D.mixedEscape hcal.generator,D.subleading hcal.core hcal.generator,hw,hwaves,five,both,hs,
    hpair,stat,hlow,hϑ,hbands,hgraph,hp,S.gain,hprice p,hD,hfield,marks,hd,?_,?_⟩
  · exact ⟨_,_,completedSectors,T,Z.inner.map,Q.map,n,j₀,cube,Z.window,hcal,rfl,rfl,hvac,
      hT,hm,Z.scheduled,Z.start,Z.rotation,rfl,e,he₀,hfix⟩
  intro short marked
  obtain ⟨_,selected,book⟩ := huse short marked
  refine ⟨?_,selected,selected.original,book⟩
  apply hcal.core.hardEstimates_of_installedPairings hcal.generator hp.ordinary D.solution.chargePrice
  exact fun d _ => hcal.late_pairings M R hp reg.1.2.2.1 S.gain (hprice p) d
    (fun r s hr hs _ => short r s hr hs) (fun r s hr hs _ => marked r s hr hs)

end QG.Scalar.Scattering.RadialRegistration
