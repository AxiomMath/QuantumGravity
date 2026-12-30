import QG.Scalar.Measurements.NullFaces.Flux.SeedLowRimLocal
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMove
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimMomentum

/-! The vacuum radial momentum identity and its consequences for the scalar Komar cut. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Harmonics ModeIndex angular polarA dot2 movePoints)
open QG.Canonical.Null (φr φu polarB polarC polarG polarM polarW rawEven completeIn)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatPolar_eq_of_deriv_eq flatVacuum_polarRhs from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarRead
open private lowRim_polarA_zero from QG.Scalar.Measurements.NullFaces.Flux.SeedLowRimLocal

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {τ b : ℝ} {χ : Test} {shape : ℝ}

/-- In vacuum, the normalized radial momentum and the first raw even read
satisfy a first integral through the marked rim. -/
theorem SeedDiamondRawInputs.signedGreen_flatKomarMomentum
    (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (U : SeedMasterMove P hχ hz (A-R)) (H : Harmonics) (j : ModeIndex),
        2 < angular j →
        let u := movePoints D.g D.field (A-R) U.ξ
        let N := seedProjectedMomentum D H j u
        ∀ r ∈ Ioc 0 D.rim,
          N r 0 / r - N r 1 = 2 * polarA c (angular j) * rawEven D H u j r 0 := by
  intro D J R A hR hA U H j hj u N
  let a := angular j
  let Y := seedTraceRawEven P U.K U.E H j
  let M := seedPolarMomentum D a Y
  let C := seedPolarFirstCore D a Y
  have hY r hr m := P.traceRawEven_smoothAt U.metricSmooth U.onCut H j (r := r) hr m
  have hG r hr := P.traceRawEven_agrees hχ hz u U.K U.E U.metric U.scalar H j (r := r) hr
  obtain ⟨hC,hM,_,_,hMd⟩ := P.physicalPolarMomentum hχ hz a Y hY
  have hEq (r : ℝ) (hr : r ∈ Ioc 0 D.rim) : N r = M r := by
    have hc := Ioc_subset_Icc_self hr
    exact (P.signedGreen_projectedMomentum_eq_primitive hχ hz hR hA U.gauge U.bondi
      H j hj hY hG hc).trans (seedPolarMomentum_eqOn D a
        (fun s hs => (hG s hs).deriv_eq.symm) hc)
  have hMC (s : ℝ) (hs : s ≠ 0) : M s 0 / s = s * C s := by
    change (s^2 * C s) / s = s * C s
    field_simp
  let F (s : ℝ) := s * C s - M s 1 - 2 * polarA c a * Y s 0
  have hF₀ : F 0 = 0 := by simp [F,M,seedPolarMomentum,Y,seedTraceRawEven]
  have hTip : (0 : ℝ) ∈ Icc 0 D.rim := ⟨le_rfl,P.rim_pos.le⟩
  have hF : ContinuousAt F 0 :=
    ((continuousAt_id.mul (hC 0 hTip 0).continuousAt).sub
      ((continuousAt_pi.mp (hM 0 hTip 0).continuousAt) 1)).sub
      (((continuousAt_pi.mp (hY 0 hTip 0).continuousAt) 0).const_mul _)
  have hDeriv (r : ℝ) (hr : r ∈ Ioc 0 D.rim) : HasDerivAt F 0 r := by
    have hVac := P.vacuum_face hχ hz
    have hk := (hVac.incoming r (hVac.rim ▸ Ioc_subset_Icc_self hr)).2.1
    obtain ⟨hφr,hφu⟩ := P.vacuum_bondiDerivatives hχ hz r hr
    have hRows := hMd r hr
    rw [flatVacuum_polarRhs hk hφr hφu] at hRows
    have hFirst : HasDerivAt (fun s => M s 0)
        (2 * polarA c a * (r * deriv Y r 0)) r := hasDerivAt_pi.mp hRows 0
    have hSecond : HasDerivAt (fun s => M s 1) (-M r 0 / r^2) r :=
      hasDerivAt_pi.mp hRows 1
    have hRead : HasDerivAt (fun s => Y s 0) (deriv Y r 0) r :=
      hasDerivAt_pi.mp (hY r (Ioc_subset_Icc_self hr) 1).differentiableAt_one.hasDerivAt 0
    have hQuot := hFirst.div (hasDerivAt_id' r) hr.1.ne'
    have hCore := hQuot.congr_of_eventuallyEq (show (fun s => s * C s) =ᶠ[𝓝 r]
        (fun s => M s 0 / s) from by
      filter_upwards [isOpen_ne.mem_nhds hr.1.ne'] with s hs using (hMC s hs).symm)
    refine ((hCore.sub hSecond).sub (hRead.const_mul (2 * polarA c a))).congr_deriv ?_
    field_simp [hr.1.ne']
    ring
  have hZero := flatPolar_eq_of_deriv_eq hF₀ hF.continuousWithinAt
    continuousAt_const.continuousWithinAt hDeriv (fun r _ => hasDerivAt_const r (0 : ℝ))
  intro r hr
  rw [hEq r hr,hMC r hr.1.ne',← (hG r hr).eq_of_nhds]
  exact sub_eq_zero.mp (hZero hr)

/-- The complete first source has zero transverse displacement projection in
each high mode at the marked vacuum rim. -/
theorem SeedDiamondRawInputs.signedGreen_flatKomarAlpha_zero
    (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (U : SeedMasterMove P hχ hz (A-R)) (H : Harmonics) (j : ModeIndex),
        2 < angular j → seedPolarLieAlpha H j (P.polarLieCoordinate U.ξ) (0,D.rim) = 0 := by
  intro D J R A hJ hR hA U H j hj
  let a := angular j
  let r := D.rim
  let p : QG.ScalarModel.Null.QuotientPoint := (0,r)
  let X := P.polarLieCoordinate U.ξ
  let y := seedPolarLieY H j X p
  let α := seedPolarLieAlpha H j X p
  have hr : r ∈ Ioc 0 D.rim := ⟨P.rim_pos,le_rfl⟩
  have hVac := P.vacuum_face hχ hz
  obtain ⟨hk,hV,_,_⟩ := (hVac.incoming r (hVac.rim ▸ Ioc_subset_Icc_self hr)).2
  obtain ⟨hφr,hφu⟩ := P.vacuum_bondiDerivatives hχ hz r hr
  change D.k (0,r) = 1 at hk
  change D.V (0,r) = r at hV
  change φr D r = 0 at hφr
  change φu D r = 0 at hφu
  have hPos : 0 < a * (a-2) / c.gamma :=
    div_pos (mul_pos (lt_trans (by norm_num) hj) (sub_pos.mpr hj)) (QG.Geometry.gamma_pos c)
  have hSq : (polarA c a)^2 = a * (a-2) / c.gamma := Real.sq_sqrt hPos.le
  have hWeight : polarW D a r = (polarA c a)^2 * r := by
    rw [hSq]
    simp [polarW,hk,hV,hφr]
    ring
  obtain ⟨hY,hN⟩ := P.signedGreen_rimOrbit_explicit hχ hz hJ hR hA U.gauge U.bondi H j hj
  have hI := P.signedGreen_flatKomarMomentum hχ hz hR hA U H j hj r hr
  rw [hY,hN] at hI
  change ((polarM D a r).mulVec ![y,α]) 0 / r - ((polarM D a r).mulVec ![y,α]) 1 =
    2 * polarA c a * ((polarB D a r).mulVec ![y,α]) 0 at hI
  have hProduct : (polarA c a)^2 * α = 0 := by
    simp [polarM,polarB,polarC,polarG,dot2,Matrix.mulVec,dotProduct,
      Fin.sum_univ_two,hφr,hφu,hWeight] at hI
    field_simp [hr.1.ne'] at hI
    linear_combination hI
  exact (mul_eq_zero.mp hProduct).resolve_left (ne_of_gt (hSq ▸ hPos))

/-- The vacuum momentum in degrees zero and one vanishes for any signed
Green pair carried by the selected smooth move. -/
theorem SeedDiamondRawInputs.signedGreen_flatKomarLowMomentum_zero
    (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics) (j : ModeIndex),
        j.degree < 2 →
        let v := movePoints D.g D.field (A-R) V.ξ
        EqOn (seedProjectedMomentum D H j v) 0 (Ioc 0 D.rim) := by
  intro D J R A hR hA V H j hj v
  let N := seedProjectedMomentum D H j v
  let Y := seedTraceRawEven P V.K V.E H j
  have hY : ContinuousAt Y 0 :=
    (P.traceRawEven_smoothAt V.metricSmooth V.onCut H j ⟨le_rfl,P.rim_pos.le⟩ 0).continuousAt
  have hG r hr := P.traceRawEven_agrees hχ hz v V.K V.E V.metric V.scalar H j (r := r) hr
  obtain ⟨hZero,hCont⟩ := P.projectedMomentum_vertex hχ hz V.gauge H j hY
    (fun r hr => (hG r hr).eq_of_nhds)
  have hVac := P.vacuum_face hχ hz
  have hDeriv (r : ℝ) (hr : r ∈ Ioc 0 D.rim) :
      HasDerivAt (fun s => N s 0) 0 r ∧
      HasDerivAt (fun s => N s 1) (-N r 0/r^2) r := by
    have hk := (hVac.incoming r (hVac.rim ▸ Ioc_subset_Icc_self hr)).2.1
    obtain ⟨hφr,hφu⟩ := P.vacuum_bondiDerivatives hχ hz r hr
    have h := P.signedGreen_lowProjectedMomentum hχ hz hR hA V.gauge V.bondi H j hj hr
    rw [flatVacuum_polarRhs hk hφr hφu,lowRim_polarA_zero (c := c) j hj] at h
    exact ⟨by simpa using hasDerivAt_pi.mp h 0,hasDerivAt_pi.mp h 1⟩
  have hRow (i : Fin 2) (h : ∀ r ∈ Ioc 0 D.rim, HasDerivAt (fun s => N s i) 0 r) :
      EqOn (fun s => N s i) (fun _ => 0) (Ioc 0 D.rim) :=
    flatPolar_eq_of_deriv_eq (congrFun hZero i) (continuousWithinAt_pi.mp hCont i)
      continuousAt_const.continuousWithinAt h (fun r _ => hasDerivAt_const r (0 : ℝ))
  have hFirst := hRow 0 (fun r hr => (hDeriv r hr).1)
  have hSecond := hRow 1 (fun r hr => by simpa [hFirst hr] using (hDeriv r hr).2)
  intro r hr
  funext i
  fin_cases i
  · exact hFirst hr
  · exact hSecond hr

end QG.Scalar.Laboratory
