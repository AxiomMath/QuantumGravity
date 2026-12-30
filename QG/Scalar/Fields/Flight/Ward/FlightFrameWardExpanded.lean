import QG.Scalar.Fields.Flight.Ward.FlightFrameWardGrid
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardAllRows
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardJoint
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardPivot
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardRatio
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardEven
import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointBounds

/-! Factorization of the literal first derivatives and both
inverse determinants, simultaneously on the prescribed prior.
At degree one the pivot is R^5 W. At higher degrees only the
second power of the radius is needed in the determinant. -/

noncomputable section

open Filter Set MeasureTheory Metric
open scoped ContDiff Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {τ b : ℝ} {χ : Test} {θ : Param} {hχ : Completion χ} {a : ℝ} {center : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ center}
  {H : Amp → FaceAffineL2 (B.D θ).B} {u v : QuotientPoint → ℝ}
  {T d : ℝ} {ψ : QuotientPoint → ℝ}


open Barriers (modes)
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open Canonical.TangentBuffer (SmoothFamily)
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

variable {K : Set Param} {U : Set QuotientPoint}

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarB seedHighPolarM from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum

open private seedMaster_dipolePivot_det from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDipolePivot

theorem flight_frame_ward_expanded (D : StationLowDomain e χ τ a) (ha : 0 < a)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ ρ in 𝓝[>] (0:ℝ),
      let p : Param := (Real.pi*c.G*η^2,a)
      ∀ B : SeedBox e hχ b τ p, B.r = ρ → ∀ R : StationRankBox D B,
      ∀ {U : Set QuotientPoint} (hU : ∀ q ∈ U, 0 ≤ q.1 ∧ q.1+q.2 ≤ b ∧ 0 ≤ q.2)
        {H : ∀ θ ∈ closedBall p B.r, Amp → FaceAffineL2 (B.D θ).B}
        (C : ∀ θ hθ, StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) (H θ hθ)),
        FlightFrameWardExpansion (flightFrameWardGrid R hU E hLift hRadius)
          (fun i j w q => flightFrameWardRead (C i.val i.property)
            (faceWardVariation (B.D i.val) w) j q) := by
  obtain ⟨L⟩ := D.jointFamily ha
  obtain ⟨Ω,ho,h₀,hΩ,A,hA,pivot⟩ := flight_frame_ward_pivot L
  filter_upwards [flight_frame_ward_joint D ha ho h₀] with b hb
  filter_upwards [hb] with η hη
  filter_upwards [hη] with ρ hρ
  intro p B hB R U hU H C
  subst ρ
  let K := closedBall p B.r
  let y := rimStrengthToAmplitude c
  let J := fun θ => (y θ,D.K (y θ,b))
  let Q := fun (i : ↥K) => D.bondi i.val b
  let W := fun (i : ↥K) q => (J i.val,Q i q)
  let P := fun (i : ↥K) => (C i.val i.property).P
  let hz := fun (i : ↥K) => (C i.val i.property).hz
  obtain ⟨placed,joint⟩ := hρ hU (fun θ hθ => (R.covered θ hθ).1)
  have mem (i : ↥K) (q) (hq : q ∈ U) : W i q ∈ Ω := (placed i.val i.property).2 q hq
  have patch (i : ↥K) (q) (hq : q ∈ U) (hr : 0 < q.2) :
      Q i q ∈ ((P i).realize hχ (hz i)).patch :=
    ((C i.val i.property).chart.nullRates (hU q hq).1 (hU q hq).2.1 hr).2.1
  have read (i : ↥K) (q) (hq : q ∈ U) (hr : 0 < q.2) :=
    L.read (P i) hχ (hz i) (B.label i.val (B.covers i.property))
      (placed i.val i.property).1.ne' (C i.val i.property).raw (Q i q) (patch i q hq hr)
      (hΩ (mem i q hq))
  have bnd (f : StationJointPoint → ℝ)
      (hf : ∀ w ∈ Ω, w.1.1.1 ≠ 0 → ContDiffAt ℝ ∞ f w) :
      FlightFrameWardSymbol (↥K) U (fun i _ q => f (W i q)) :=
    joint (fun p => f p.2) (fun t _ w hw ne => (hf w hw ne).comp (t,w) contDiffAt_snd)
      (fun _ => 0) (fun _ => ⟨le_rfl,by norm_num⟩)
  have hreg {f : StationJointPoint → ℝ} (hf : ContDiffOn ℝ ∞ f L.Ω) (w) (hw : w ∈ Ω) :=
    hf.contDiffAt (L.opened.mem_nhds (hΩ hw))
  have hK := bnd L.k (fun w hw _ => hreg L.metric w hw)
  have hU₀ := bnd L.U (fun w hw _ => hreg L.clock w hw)
  have hk := bnd (fun w => (L.k w)⁻¹) (fun w hw _ =>
    (hreg L.metric w hw).inv (L.units w (hΩ hw)).1)
  have hF := bnd L.F (fun w hw _ => hreg L.radial w hw)
  have hUnit := bnd (fun w => (L.U w)⁻¹) (fun w hw ne =>
    (hreg L.clock w hw).inv ((L.units w (hΩ hw)).2 ne).1)
  have hW := bnd (fun w => (L.W w)⁻¹) (fun w hw ne =>
    (hreg L.pivot w hw).inv ((L.units w (hΩ hw)).2 ne).2)
  have hV := bnd (fun w => w.2.2 + w.2.2^3*L.d₂ w) (fun w hw _ =>
    contDiffAt_snd.snd.add ((contDiffAt_snd.snd.pow 3).mul (hreg L.speed w hw)))
  have hdk := bnd (fun w => fderiv ℝ L.k w (0,0,1)) (fun w hw _ =>
    ((hreg L.metric w hw).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
  have hd := bnd (fun w => 2*w.2.2*L.d₂ w+w.2.2^2*fderiv ℝ L.d₂ w (0,0,1))
    (fun w hw _ => ((contDiffAt_const.mul contDiffAt_snd.snd).mul (hreg L.speed w hw)).add
      ((contDiffAt_snd.snd.pow 2).mul
        (((hreg L.speed w hw).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)))
  have jet (i : ↥K) (q) (hq : q ∈ U) (hr : 0 < q.2) :=
    flight_frame_ward_ratio (y := J i.val) (p := Q i q) (patch i q hq hr).2.2
      (hreg L.metric _ (mem i q hq)) (hreg L.speed _ (mem i q hq))
      (K := (P i).fields.k) (V := (P i).fields.V)
      ((read i q hq hr).mono fun _ h => h.1)
      ((read i q hq hr).mono fun _ h => h.2.2.2.2.1)
  have chart := flight_frame_ward_chart R hU E hLift hRadius C
  have rad : FlightFrameWardSymbol (↥K) U (fun i _ q => (Q i q).2) := chart.radius
  have inv : FlightFrameWardSymbol (↥K) U (fun i _ q => (Q i q).2⁻¹) := chart.inverse
  have hm := (hdk.mul (inv.pow 2)).sub (((FlightFrameWardSymbol.const 2).mul hK).mul (inv.pow 3))
  suffices factors : FlightFrameWardFactors U P Q from
    FlightFrameWardFactors.read (hz := hz) chart factors
  refine ⟨hK.congr (fun i _ q hq hr => (read i q hq hr).self_of_nhds.1),
    hk.congr (fun i _ q hq hr => congrArg Inv.inv (read i q hq hr).self_of_nhds.1),
    hdk.congr (fun i _ q hq hr => (jet i q hq hr).1),
    hm.congr (fun i _ q hq hr => (jet i q hq hr).2.1),
    hV.congr (fun i _ q hq hr => (read i q hq hr).self_of_nhds.2.2.2.2.1),
    hd.congr (fun i _ q hq hr => (jet i q hq hr).2.2),
    hF.congr (fun i _ q hq hr => (read i q hq hr).self_of_nhds.2.1),?_,?_,?_⟩
  · refine (rad.mul hU₀).congr ?_
    intro i _ q hq hr
    exact congrArg ((Q i q).2 * ·) (read i q hq hr).self_of_nhds.2.2.1
  · refine (hUnit.mul inv).congr ?_
    intro i _ q hq hr
    rw [monopoleG,mul_inv_rev]
    exact congrArg (fun u => u⁻¹ * (Q i q).2⁻¹) (read i q hq hr).self_of_nhds.2.2.1
  obtain ⟨_,_,_,_,ha',_,six⟩ := flight_frame_ward_modes c (ι := ↥K) (U := U)
  let mode := fun j : ModeIndex => if 2 ≤ j.degree then (angular j)⁻¹ else 0
  have range (j) : mode j ∈ Icc (0:ℝ) (1/6) := by
    dsimp only [mode]
    split
    · next hj =>
      have h := six j hj
      have hp : 0 < angular j := by linarith
      exact ⟨inv_nonneg.mpr hp.le,by rw [one_div]; exact (inv_le_inv₀ hp (by norm_num)).mpr h⟩
    · norm_num
  have hHigh := joint (fun p => (A p)⁻¹) (fun t ht w hw _ =>
    (hA t ht w hw).1.inv (hA t ht w hw).2) mode range
  have high := (hHigh.mul (inv.pow 2)).mul (ha'.pow 4)
  have low := ((hW.mul (inv.pow 5)).pow 2)
  refine (FlightFrameWardSymbol.choose (fun j => 2 ≤ j.degree) high
    (.choose (fun j => j.degree = 1) low (.const 0))).congr ?_
  intro i j q hq hr
  by_cases hj : 2 ≤ j.degree
  · have eq := pivot (P i) hχ (hz i) _ (six j hj) (J i.val) (Q i q)
      (patch i q hq hr) (mem i q hq) (by
        filter_upwards [read i q hq hr] with t ht
        obtain ⟨h₁,h₂,h₃,_,h₄,_⟩ := ht
        refine ⟨h₁,h₂,h₃,h₄.trans ?_⟩
        change t.2+t.2^3*L.d₂ (J i.val,t) = t.2*(1+t.2^2*L.d₂ (J i.val,t))
        ring)
    rw [eq]
    simp only [hj,↓reduceIte,mode,mul_inv_rev,inv_pow]
    rw [← mul_assoc]
  by_cases h : j.degree = 1
  · have hj' : angular j = 2 := by norm_num [angular,h]
    have hL : seedMasterDipolePivot (P i) (Q i q) = (Q i q).2^5 * L.W (W i q) :=
      (read i q hq hr).self_of_nhds.2.2.2.2.2.2
    rw [ite_eq_right hj,ite_eq_left h,hj',seedMaster_dipolePivot_det,hL,← inv_pow,mul_inv_rev,← inv_pow]
  · have hz' : angular j = 0 := by simp [angular,show j.degree = 0 by omega]
    rw [hz',flight_frame_ward_zero_det]
    simp only [hj,h,↓reduceIte,inv_zero]

end QG.Scalar.Fields
