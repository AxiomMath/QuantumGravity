import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarReadDefs
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimLapseClock
import QG.Scalar.Measurements.NullFaces.Charts.SeedArealTemporalEinstein

/-! Unit-sphere projections of the two coefficients of the Komar cut. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap polarFrame Harmonics ModeIndex
  movePoints angular readScalar sphereGradient)
open QG.Canonical.Null (Diamond Bondi completeIn polarGauge φr φu)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private continuousAt_finsetSum from QG.Scalar.Fields.Reconstruction.StressVariation
open private flatFaceSphereDiv_smoothOn from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciHarmonic
open private flatRicci_readScalar_linear from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciLiteralRows
open private seedPolarLie_weightedRead from QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimLapseClock
open private seedPolarLie_quotientLinear seedPolarLie_sectionDeriv
  from QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimRaw

set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedFluxKomarRead_clock_projection (D : Diamond e b z) (v : Source)
    {r : ℝ} (hr : r ≠ 0) (hk : D.k (0,r) ≠ 0)
    (H : Harmonics) (j : ModeIndex)
    (hL : ∀ n : Angle, ContinuousAt (fun n => seedRicciLapse D v.1 ((0,r),n)) n.val)
    (hW : ∀ n : Angle, ContinuousAt (fun n => seedRicciClock D v.1 ((0,r),n)) n.val) :
    readScalar H j (fun n => seedRicciClock D v.1 ((0,r),n)) =
      seedProjectedClock D H j v.1 r := by
  let a : QuotientPoint := (0,r)
  let k := D.k a
  let V := D.V a
  let L (n : Space3) := seedRicciLapse D v.1 (a,n)
  let W (n : Space3) := seedRicciClock D v.1 (a,n)
  let C (n : Space3) := metricPair (v.1 (radialMap D.q a n))
    (polarFrame D.q a n (1,0) 0) (polarFrame D.q a n (1,0) 0)
  have hClock : W = fun n => (-r/k)*C n + (-V)*L n := by
    funext n
    simp only [W,seedRicciClock,C,L,V,k,a]
    ring
  have hRaw : C = fun n => (W n + V*L n)/(-r/k) := by
    funext n
    rw [hClock]
    dsimp only
    field_simp [hr,hk,k,a]
    ring
  have hC (n : Angle) : ContinuousAt C n.val := by
    rw [hRaw]
    exact ((hW n).add ((hL n).const_mul V)).div_const _
  rw [show (fun n => seedRicciClock D v.1 ((0,r),n)) = W from rfl,hClock,
    flatRicci_readScalar_linear H j hC hL]
  change (-r/k)*readScalar H j C + (-V)*readScalar H j L =
    -r*readScalar H j C/k - V*readScalar H j L
  ring

private theorem seedFluxKomarRead_div_projection (D : Diamond e b z) (v : Source)
    {U : Set Space3} (hU : IsOpen U) (hSphere : sphere (0 : Space3) 1 ⊆ U)
    {r : ℝ} (hr : r ≠ 0) (H : Harmonics) (j : ModeIndex)
    (hm : ∀ i, ContDiffOn ℝ 1 (fun n => seedSphereShift D v.1 i ((0,r),n)) U) :
    readScalar H j (flatFaceSphereDiv (fun i n => seedSphereShift D v.1 i ((0,r),n))) =
      -(r^2*angular j) * seedProjectedShift D H j v.1 r := by
  rw [seedSphere_div_read hU hSphere H j hm]
  by_cases hj : angular j = 0
  · have hdegree : j.degree = 0 := by
      rcases mul_eq_zero.mp (show (j.degree : ℝ) * (j.degree + 1) = 0 from hj) with h | h
      · exact_mod_cast h
      · linarith [Nat.cast_nonneg (α := ℝ) j.degree]
    simp [seedSphere_zero_gradient H j hdegree,hj]
  · rw [seedProjectedShift_eq]
    unfold seedSphereShiftRead
    field_simp [hr,hj]

private theorem seedFluxKomarRead_Q_projection (D : Diamond e b z)
    (X : FlatFaceRayPoint → FlatFaceRayPoint)
    (hX : ∀ n : Angle, ContDiffAt ℝ 2 X ((0,D.rim),n.val)) :
    let r := D.rim
    let a : QuotientPoint := (0,r)
    let m (q : QuotientPoint) := D.k q/q.2^2
    let d (q : QuotientPoint) := D.V q/q.2
    (∀ n : Angle, ContinuousAt (seedFluxKomarQ D X) n.val) ∧
    ∀ (H : Harmonics) (j : ModeIndex),
      let α := seedPolarLieAlpha H j X
      let β := seedPolarLieBeta H j X
      readScalar H j (seedFluxKomarQ D X) =
        r^4/D.k a *
          (fderiv ℝ m a (0,1)*(d a*α a+β a) +
            m a*(fderiv ℝ d a (0,1)*α a+fderiv ℝ β a (0,1)) -
            fderiv ℝ m a (1,0)*α a - m a*fderiv ℝ α a (1,0)) := by
  intro r a m d
  let k := D.k a
  let mr := fderiv ℝ m a (0,1)
  let mu := fderiv ℝ m a (1,0)
  let dr := fderiv ℝ d a (0,1)
  let A (n : Space3) := (X (a,n)).1.1
  let B (n : Space3) := (X (a,n)).1.2
  let Br (n : Space3) := (fderiv ℝ X (a,n) ((0,1),0)).1.2
  let Au (n : Space3) := (fderiv ℝ X (a,n) ((1,0),0)).1.1
  let F : Fin 4 → Function3 := ![A,B,Br,Au]
  let s : Fin 4 → ℝ :=
    ![r^4/k*(mr*d a+m a*dr-mu),r^4/k*mr,r^4/k*m a,-(r^4/k*m a)]
  have hLine (n : Space3) : ContinuousAt (fun y : Space3 => (a,y)) n :=
    continuousAt_const.prodMk continuousAt_id
  have hCJ (j : QuotientPoint) (n : Angle) :
      ContinuousAt (fun y : Space3 => fderiv ℝ X (a,y) (j,0)) n.val :=
    (((hX n).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).continuousAt.comp (hLine n.val)
  have hF (i : Fin 4) (n : Angle) : ContinuousAt (F i) n.val := by
    fin_cases i
    · exact ((hX n).continuousAt.comp (hLine n.val)).fst.fst
    · exact ((hX n).continuousAt.comp (hLine n.val)).fst.snd
    · exact (hCJ (0,1) n).fst.snd
    · exact (hCJ (1,0) n).fst.fst
  have hQ : seedFluxKomarQ D X = fun n => ∑ i, s i * F i n := by
    funext n
    simp [seedFluxKomarQ,r,a,m,d,k,mr,mu,dr,F,s,A,B,Br,Au,Fin.sum_univ_four]
    ring
  rw [hQ]
  refine ⟨fun n => continuousAt_finsetSum _ (fun i _ => (hF i n).const_mul (s i)),?_⟩
  intro H j α β
  have hX₁ (n : Angle) : ContDiffAt ℝ 1 X (a,n.val) := (hX n).of_le (by norm_num)
  have hBr : readScalar H j Br = fderiv ℝ β a (0,1) := (seedPolarLie_scalarJets H j hX₁ (0,1)).2.symm
  have hAu : readScalar H j Au = fderiv ℝ α a (1,0) := (seedPolarLie_scalarJets H j hX₁ (1,0)).1.symm
  rw [seedPolarLie_weightedRead H j s F hF]
  have hA : readScalar H j A = α a := rfl
  have hB : readScalar H j B = β a := rfl
  simp [F,s,Fin.sum_univ_four,hA,hB,hBr,hAu]
  change (r^4/k*(mr*d a+m a*dr-mu))*α a + (r^4/k*mr)*β a +
      (r^4/k*m a)*fderiv ℝ β a (0,1) + -(r^4/k*m a*fderiv ℝ α a (1,0)) =
    r^4/k*(mr*(d a*α a+β a)+m a*(dr*α a+fderiv ℝ β a (0,1))-mu*α a-m a*fderiv ℝ α a (1,0))
  ring

/-- The two coefficients are continuous at the sphere, and their
projections use the same scalar, clock and shift modes as the residual equations. -/
theorem SeedDiamondRawInputs.signedGreen_komarRead_projections
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v →
      let X := P.polarLieCoordinate ξ
      let r := D.rim
      let a : QuotientPoint := (0,r)
      let m (q : QuotientPoint) := D.k q/q.2^2
      let d (q : QuotientPoint) := D.V q/q.2
      (∀ n : Angle, ContinuousAt (seedFluxKomarReadA D v) n.val ∧
        ContinuousAt (seedFluxKomarReadB D v X) n.val) ∧
      ∀ (H : Harmonics) (j : ModeIndex),
        let α := seedPolarLieAlpha H j X
        let β := seedPolarLieBeta H j X
        let ψ := φu D r*α a + φr D r*β a
        let L := seedProjectedLapse D H j v.1 r
        let w := seedProjectedClock D H j v.1 r
        let S := seedProjectedShift D H j v.1 r
        let Q := r^4/D.k a *
          (fderiv ℝ m a (0,1)*(d a*α a+β a) +
            m a*(fderiv ℝ d a (0,1)*α a+fderiv ℝ β a (0,1)) -
            fderiv ℝ m a (1,0)*α a - m a*fderiv ℝ α a (1,0))
        readScalar H j (seedFluxKomarReadA D v) =
          2*D.V a*L - 2*w + c.gamma*r^2*(φu D r-d a*φr D r)*ψ - 2*r^2*angular j*S ∧
        readScalar H j (seedFluxKomarReadB D v X) =
          2*r*L - c.gamma*r^2*φr D r*ψ + 2*Q/r := by
  intro D J R A hJ hR hA ξ v hGauge X r a m d
  let ℓ (n : Space3) := seedRicciLapse D v.1 (a,n)
  let w (n : Space3) := seedRicciClock D v.1 (a,n)
  let ψ (n : Space3) := v.2 (radialMap D.q a n)
  let S (i : Axis) (n : Space3) := seedSphereShift D v.1 i (a,n)
  let q := seedFluxKomarQ D X
  have hRim := (P.signedGreen_rimLie hχ hz hJ hR hA ξ).self_of_nhds
  have ha : a ∈ D.patch := hRim.1
  have hr : r ≠ 0 := P.rim_pos.ne'
  have hk : D.k a ≠ 0 := (D.chart.2.2.2 a ha).1.ne'
  have hUnit (n : Angle) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hX (n : Angle) : ContDiffAt ℝ 2 X (a,n.val) :=
    P.polarLieCoordinate_smooth_cut hχ hz ha 2
      (fun n => hGauge.1 a ha n.val (hUnit n) 2) n
  have hReg (n : Angle) := P.seedSphere_signed_regular hχ hz hR hA hGauge a ha n.val (hUnit n) 1
  have hFields (n : Angle) := seedSphere_fields_contDiffAt D v.1 (p := (a,n.val)) ha
    (hReg n).1 (P.seedSphere_V_contDiffAt hχ hz a ha 1)
  have hLine (n : Space3) : ContDiffAt ℝ 1 (fun y : Space3 => (a,y)) n :=
    contDiffAt_const.prodMk contDiffAt_id
  have hℓ (n : Angle) : ContinuousAt ℓ n.val :=
    ((hFields n).1.comp n.val (hLine n.val)).continuousAt
  have hw (n : Angle) : ContinuousAt w n.val :=
    ((hFields n).2.1.comp n.val (hLine n.val)).continuousAt
  have hRay : Continuous (fun n : Space3 => radialMap D.q a n) := by
    unfold radialMap
    fun_prop
  have hψ (n : Angle) : ContinuousAt ψ n.val :=
    (hReg n).2.1.continuousAt.comp hRay.continuousAt
  let U := ⋂ i : Axis, {y : Space3 | ContDiffAt ℝ 1 (S i) y}
  have hU : IsOpen U :=
    isOpen_iInter_of_finite fun i => isOpen_iff_mem_nhds.mpr fun y hy =>
      (show ContDiffAt ℝ 1 (S i) y from hy).eventually (by simp)
  have hSphere : sphere (0 : Space3) 1 ⊆ U := fun y hy =>
    mem_iInter.mpr fun i => ((hFields ⟨y,hy⟩).2.2 i).comp y (hLine y)
  have hS (i : Axis) : ContDiffOn ℝ 1 (S i) U := fun y hy =>
    (show ContDiffAt ℝ 1 (S i) y from mem_iInter.mp hy i).contDiffWithinAt
  have hDiv (n : Angle) : ContinuousAt (flatFaceSphereDiv S) n.val :=
    ((flatFaceSphereDiv_smoothOn hU (k := 0) hS).contDiffAt
      (hU.mem_nhds (hSphere n.property))).continuousAt
  obtain ⟨hQ,hQRead⟩ := seedFluxKomarRead_Q_projection D X hX
  let fA : Fin 4 → Function3 := ![ℓ,w,ψ,flatFaceSphereDiv S]
  let sA : Fin 4 → ℝ := ![2*D.V a,-2,c.gamma*r^2*(φu D r-d a*φr D r),2]
  let fB : Fin 3 → Function3 := ![ℓ,ψ,q]
  let sB : Fin 3 → ℝ := ![2*r,-(c.gamma*r^2*φr D r),2/r]
  have hfA (i : Fin 4) (n : Angle) : ContinuousAt (fA i) n.val := by
    fin_cases i <;> first | exact hℓ n | exact hw n | exact hψ n | exact hDiv n
  have hfB (i : Fin 3) (n : Angle) : ContinuousAt (fB i) n.val := by
    fin_cases i <;> first | exact hℓ n | exact hψ n | exact hQ n
  have hA : seedFluxKomarReadA D v = fun n => ∑ i, sA i*fA i n := by
    funext n
    simp [seedFluxKomarReadA,ℓ,w,ψ,S,r,a,d,sA,fA,Fin.sum_univ_four]
    ring
  have hB : seedFluxKomarReadB D v X = fun n => ∑ i, sB i*fB i n := by
    funext n
    simp [seedFluxKomarReadB,ℓ,ψ,q,r,a,sB,fB,Fin.sum_univ_three]
    ring
  rw [hA,hB]
  refine ⟨fun n => ⟨continuousAt_finsetSum _ (fun i _ => (hfA i n).const_mul (sA i)),
    continuousAt_finsetSum _ (fun i _ => (hfB i n).const_mul (sB i))⟩,?_⟩
  intro H j α β Ψ L W Shift Q
  have hFieldPhi := ((D.chart.2.2.1 1).2.2.contDiffAt (D.chart.1.mem_nhds ha)).differentiableAt_one
  have hFieldPhir : fderiv ℝ D.φ a (0,1) = φr D r := (seedPolarLie_sectionDeriv hFieldPhi).2
  have hFieldPhiu : fderiv ℝ D.φ a (1,0) = φu D r := (seedPolarLie_sectionDeriv hFieldPhi).1
  let A₀ (n : Space3) := (X (a,n)).1.1
  let B₀ (n : Space3) := (X (a,n)).1.2
  have hPoint (n : Angle) : ψ n.val = φu D r*A₀ n.val + φr D r*B₀ n.val := by
    rw [show ψ n.val = _ from (hRim.2 n).2,
      P.polarLieScalar_variation hχ hz (p := (a,n.val)) ha (hUnit n) ξ]
    change fderiv ℝ D.φ a (X (a,n.val)).1 = _
    rw [seedPolarLie_quotientLinear,hFieldPhir,hFieldPhiu]
    ring
  have hA₀ (n : Angle) : ContinuousAt A₀ n.val :=
    ((hX n).continuousAt.comp (hLine n.val).continuousAt).fst.fst
  have hB₀ (n : Angle) : ContinuousAt B₀ n.val :=
    ((hX n).continuousAt.comp (hLine n.val).continuousAt).fst.snd
  have hScalar : readScalar H j ψ = Ψ := by
    refine Eq.trans ?_ (flatRicci_readScalar_linear H j hA₀ hB₀ (φu D r) (φr D r))
    unfold readScalar
    exact integral_congr_ae (.of_forall fun n => congrArg (· * H.atMode j n.val) (hPoint n))
  have hClock : readScalar H j w = W := seedFluxKomarRead_clock_projection D v hr hk H j hℓ hw
  have hDivRead : readScalar H j (flatFaceSphereDiv S) = -(r^2*angular j) * Shift :=
    seedFluxKomarRead_div_projection D v hU hSphere hr H j hS
  have hQRead' : readScalar H j q = Q := hQRead H j
  have hL : readScalar H j ℓ = L := rfl
  constructor
  · rw [seedPolarLie_weightedRead H j sA fA hfA]
    simp [fA,sA,Fin.sum_univ_four,hL,hClock,hScalar,hDivRead]
    ring
  · rw [seedPolarLie_weightedRead H j sB fB hfB]
    simp [fB,sB,Fin.sum_univ_three,hL,hScalar,hQRead']
    ring

end QG.Scalar.Laboratory
