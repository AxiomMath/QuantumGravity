import QG.Scalar.Scattering.LateAngularPair
import QG.Scalar.Scattering.LateMeasuredAngular

/-! The hard, marked and one-soft measurements on the same ordered ends.
The angular estimate is uniform over the actual adjusted dyadic bands.
All energy and count cutoffs belong to the specified radial product. -/

noncomputable section
namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Boson Canonical Fields Recognition QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2800000

section Measurements

variable {c : Constants} {x : Realized c} {A : CollisionData} {τ : ℝ}
    (D : SmoothMixedCollision c A τ) {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {M : Ends z}
    {W : RadialDelay.Windows} {start : ℝ}
    (hcal : Calibrated p (adjusted A D.adjustment) f W start) (ha : Assigned x f)
    (R : RadialProduct.Data p (adjusted A D.adjustment) f)
    (hbands : R.bands = canonicalActiveBands) (hp : LowerClockPrescription R.low)
    (hgain : LowerGainOrdinaryRows p (adjusted A D.adjustment))
    (hprice : LateOrdinaryRows p (adjusted A D.adjustment))
    {S : Sectors x.H} {T : Op x.H} (hF : x.F = S.fock c.hbar)
    (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis)
    (hx : x.θ.boundary = (lateShear c).boundary S B)
    (hvac : z.vacuum = fun j g => x.J (cutMark (lateShear c) S B j g))
    (hm : OrderedColumns S T M)
    {N j₀ : ℕ} {windows : SplittingWindows N c} {cube : WickVertexCubeFamily N}
    {Z Q : Unitary x.H x.H} (hs : Scheduled W j₀ windows) (hd : 25 ≤ windows.d)
    (hZ : windows.Rotation cube (ramp c) (profile c) S Z) (hreg : f.regular = Z.trans Q)
    {E : ℝ} (hE : 0 < E)
    (hfix : ∀ V ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x E v → V v = v)

include hcal ha hbands hp hgain hprice hF hT hx hvac hm hs hd hZ hreg hE hfix

/-- The two powers depend on the total degree. They precede the split,
the hard supports, the ordered packet families and the two dates. -/
theorem Calibrated.fullDatedPairings :
    ∀ d ≥ 4, ∃ b P : ℝ, 0 < P ∧ UniformDatedEnergyPairings M d b P := by
  have changes := hcal.late_marked_change_of_angular D ha R hbands hp hgain hprice hF hT B
    hx hvac hm hs hd hZ hreg hE hfix (D.late_angular_all p)
  intro d _
  exact hcal.late_pairings M R hp ha.1 hgain hprice d
    (fun r s hr ht _ => D.late_short_products R hbands hcal.core hp r s (by omega) (by omega))
    (fun r s hr ht _ => changes r s hr ht)

variable (hpole : PoleCorrelation w) (hfield : AnnularFieldLimits M)
    (hpair : BookPair c (adjusted A D.adjustment))

include hpole hfield hpair

/-- All measured conclusions on the given physical field, retaining
the selected radial witness for the dynamics clause. -/
theorem Calibrated.scatteringReadings :
    (∀ d ≥ 4, ∃ b P : ℝ, 0 < P ∧ UniformDatedEnergyPairings M d b P) ∧
    HardEstimates M ∧ MarkedDatedFive M ∧ Canonical.FiveLegs M ∧ BothProbabilities M ∧
    SoftDatedColumns M ∧ SoftColumns M ∧ RadialAssignment.Selected w f ∧
    ScatteringWith true w f := by
  have dated := hcal.fullDatedPairings D ha R hbands hp hgain hprice hF hT B hx hvac
    hm hs hd hZ hreg hE hfix
  have marks := hcal.markedDated ha R hp hgain hF hs hd hZ hT B hx hvac hm hreg hE
    (fun Y hY v hv _ => hfix Y hY v hv)
  obtain ⟨five,both⟩ := hcal.markedFive ha R hp hgain hT hF hm marks
  obtain ⟨fast,soft⟩ := hcal.soft_columns D ha R hp hgain hF hs hd hZ hT B hm hreg hE
    (fun Y hY v hv _ => hfix Y hY v hv)
  have hard := hcal.core.hardEstimates_of_installedPairings hcal.generator hp.ordinary
    D.solution.chargePrice M dated
  exact ⟨dated,hard,marks,five,both,fast,soft,
    hcal.selected D hpole hT hF hm hfield dated five soft hpair⟩

/-- Theorem 5 in the article convention at these physical arguments. -/
theorem theoremFive : Canonical.Scattering w f := by
  obtain ⟨_,_,_,_,_,_,_,selected,_⟩ := hcal.scatteringReadings D ha R hbands hp hgain hprice
    hF hT B hx hvac hm hs hd hZ hreg hE hfix hpole hfield hpair
  exact selected.original

end Measurements

/-- At every choice of positive physical constants the construction
supplies the premises, including the independent scalar-pair fit.
Both probability orientations use the same ordered ends. -/
theorem exists_theoremFive (c : Constants) :
    ∃ (x : Realized c) (w : Field x) (f : Factors x),
      ScalarContinuum x ∧ Assigned x f ∧ Canonical.FactorBounds f ∧
      RadialAssignment.Selected w f ∧ Canonical.Scattering w f ∧ ScatteringWith true w f ∧
    ∃ (A : CollisionData) (τ : ℝ) (D : SmoothMixedCollision c A τ),
      A.adjust = 0 ∧
      let K := adjusted A D.adjustment
      ∃ (p : Packets x) (z : Residues p f w) (M : Ends z) (R : RadialProduct.Data p K f),
        R.ϑ = trialPhysicalLogCutoff c ∧ R.bands = canonicalActiveBands ∧
        (∀ out, R.EndGraphBounds out) ∧ LowerClockPrescription R.low ∧
        GeneratorLaw p K true ∧ CompleteWaves p f ∧ FieldWaves M ∧ BookPair c K ∧
        (∀ d ≥ 4, ∃ b P : ℝ, 0 < P ∧ UniformDatedEnergyPairings M d b P) ∧
        HardEstimates M ∧ MarkedDatedFive M ∧ Canonical.FiveLegs M ∧
        BothProbabilities M ∧ SoftDatedColumns M ∧ SoftColumns M := by
  obtain ⟨x,w,f,base,ha,bounds,_,hpole,_,_,A,τ,D,h₀,p,z,M,R,gen,_,_,_,_,_,
    complete,waves,_,_,_,pair,_,_,cut,bands,graphs,hp,gain,price,_,field,_,_,site,_⟩ :=
      exists_measured c
  obtain ⟨W,start,S,T,Z,Q,N,j₀,cube,windows,hcal,hF,hx,hvac,hT,hm,hs,hd,hZ,hreg,E,hE,hfix⟩ := site
  obtain ⟨dated,hard,marks,five,both,fast,soft,selected,book⟩ :=
    hcal.scatteringReadings D ha R bands hp gain price hF hT whiteBasis hx hvac hm
      hs hd hZ hreg hE hfix hpole field pair
  exact ⟨x,w,f,base,ha,bounds,selected,selected.original,book,A,τ,D,h₀,p,z,M,R,cut,bands,
    graphs,hp,gen,complete,waves,pair,dated,hard,marks,five,both,fast,soft⟩

end QG.Scalar.Scattering.RadialRegistration

namespace QG.Scalar.Scattering
open ScalarModel

/-- Theorem 5 at arbitrary positive physical constants. -/
theorem theorem5 (c : Constants) :
    ∃ (x : Realized c) (w : Field x) (f : Factors x), Canonical.Scattering w f := by
  obtain ⟨x,w,f,_,_,_,_,article,_⟩ := RadialRegistration.exists_theoremFive c
  exact ⟨x,w,f,article⟩

end QG.Scalar.Scattering
