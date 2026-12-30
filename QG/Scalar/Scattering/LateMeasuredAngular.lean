import QG.Scalar.Scattering.LateMeasured
import QG.Scalar.Scattering.Shifts.LateSpatialPrices
import QG.Scalar.Scattering.LateTime.Angles.LatePhysicalIdentity
import QG.Scalar.Scattering.LateTime.Waves.LatePacketFlight
import QG.Scalar.Scattering.LateTime.Waves.LateSplitLetters
import QG.Scalar.Scattering.LateTime.Waves.LateArmApplication
import QG.Scalar.Scattering.LateTime.Groups.LateGroupInsertion

/-! The last angular estimate is applied at the actual collision,
after choosing one calibration, one prescription and both columns. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Scattering.RadialRegistration
open ScalarModel Boson Canonical Fields Recognition QG.Scalar.Integration.RegisteredSplitting

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2800000

/-- On the actual two-colour prescription, the propagation estimate
on single conserving rows gives all three changes of marks. The
same six low identities work at every occupation and both dates. -/
theorem Calibrated.late_marked_change_of_angular
    {c : Constants} {x : Realized c} {A : CollisionData} {τ : ℝ}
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
    (hang : ∀ m l n, LateAngularPass p (adjusted A D.adjustment) canonicalActiveBands m l n) :
    ∀ r s, 2 ≤ r → 2 ≤ s → ∃ b H, LateMarkedChange M r s b H := by
  have hshift := late_shift_gated x R.ϑ R.low.shifts.small.1 hp.half
  have hins := late_group_insertion p _ R.ϑ R.bands hcal.core.ratio_eq hcal.core.mark_radius
    hp.rows (by rw [hbands]; exact hang)
  have hsplit (n : ℕ) (hn : 2 ≤ n) (d : ℕ) : LateArmControl M n d true :=
    (hm.late_packet_flight R hcal ha hT B hx hvac hs hd hZ hreg hE hfix
      (by omega : 1 ≤ n) (8*d)).arm hm hF hn hp hcal.core hcal.generator hgain hprice hshift hins
  have hchange := (D.late_arms M R hbands hcal hp ha.1 hgain hprice).2
  exact fun r s hr ht => ⟨0,hchange r s hr ht (hsplit _ hr _) (hsplit _ ht _)⟩

theorem exists_measured_angular (c : Constants) :
    ∃ (x : Realized c) (w : Field x) (f : Factors x),
      ScalarContinuum x ∧ Assigned x f ∧ Canonical.FactorBounds f ∧
    ∃ (A : CollisionData) (τ : ℝ) (D : SmoothMixedCollision c A τ),
      A.adjust = 0 ∧
      let K := adjusted A D.adjustment
      ∃ (p : Packets x) (z : Residues p f w) (M : Ends z) (R : RadialProduct.Data p K f),
        LowerClockPrescription R.low ∧ R.ϑ = trialPhysicalLogCutoff c ∧
        R.bands = canonicalActiveBands ∧ (∀ out, R.EndGraphBounds out) ∧
        Canonical.FiveLegs M ∧ BothProbabilities M ∧ SoftColumns M ∧
        ((∀ m l n, LateAngularPass p K canonicalActiveBands m l n) →
          HardEstimates M ∧ RadialAssignment.Selected w f ∧ Canonical.Scattering w f ∧
          ScatteringWith true w f) := by
  obtain ⟨x,w,f,continuum,ha,bounds,_,_,_,_,A,τ,D,h₀,p,z,M,R,_,_,_,_,_,_,
    _,_,five,both,soft,_,_,_,hcut,hbands,hgraph,hp,hgain,hprice,_,_,_,_,site,useLate⟩ :=
      exists_measured c
  obtain ⟨W,start,S,T,Z,Q,N,j₀,cube,windows,hcal,hF,hx,hvac,hT,hm,hs,hd,hZ,hreg,E,hE,hfix⟩ := site
  refine ⟨x,w,f,continuum,ha,bounds,A,τ,D,h₀,p,z,M,R,hp,hcut,hbands,hgraph,five,both,soft,?_⟩
  intro hang
  apply useLate (fun r s hr ht =>
    D.late_short_products R hbands hcal.core hp r s (by omega) (by omega))
  exact hcal.late_marked_change_of_angular D ha R hbands hp hgain hprice hF hT
    whiteBasis hx hvac hm hs hd hZ hreg hE hfix hang

end QG.Scalar.Scattering.RadialRegistration
