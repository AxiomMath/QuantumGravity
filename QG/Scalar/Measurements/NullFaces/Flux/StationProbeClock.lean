import QG.Scalar.Measurements.NullFaces.Flux.StationProbeEven
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarSum
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatKomarScalar

/-! Scalar Parseval for the clock and the scalar term of the signed Komar probe. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex angular movePoints
  radialMap readScalar)
open QG.Canonical.Null (completeIn rawEven φr φu)
open QG.Scalar.Barriers (modes)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private continuousAt_finsetSum from QG.Scalar.Fields.Reconstruction.StressVariation
open private flatFace_integrableSphere_of_continuousAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private flatFaceSphereDiv_smoothOn from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciHarmonic
open private seedPolarLie_weightedRead from QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimLapseClock
open private seedFluxKomarRead_clock_projection seedFluxKomarRead_div_projection
  from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarReadProjection
open private seedFluxKomar_scalar_hasSum from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarSum

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem stationProbeClock_projection
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ V : SeedMasterMove P hχ hz (A-R),
        let v := movePoints D.g D.field (A-R) V.ξ
        let R := D.rim
        let T (n : Space3) := c.gamma * R^2 * φr D R * V.E ((0,R),n)
        (∀ n : Angle, ContinuousAt (seedFluxKomarReadA D v) n.val ∧ ContinuousAt T n.val) ∧
        ∀ (H : Harmonics) (j : ModeIndex),
          let Z := rawEven D H v j R
          let N := seedProjectedMomentum D H j v R
          readScalar H j (seedFluxKomarReadA D v) = c.gamma * (N 1 - R*φu D R*Z 1) ∧
          readScalar H j T = c.gamma * (R*φr D R*Z 1) := by
  intro D J R A hR hA V v r T
  let a : QuotientPoint := (0,r)
  have hr : r ∈ Ioc 0 D.rim := ⟨P.rim_pos,le_rfl⟩
  have ha : a ∈ D.patch := D.chart.2.1 hr
  have hk : D.k a ≠ 0 := (D.chart.2.2.2 a ha).1.ne'
  let L (n : Space3) := seedRicciLapse D v.1 (a,n)
  let W (n : Space3) := seedRicciClock D v.1 (a,n)
  let S (i : Axis) (n : Space3) := seedSphereShift D v.1 i (a,n)
  let ψ (n : Space3) := v.2 (radialMap D.q a n)
  let E (n : Space3) := V.E (a,n)
  have hUnit (n : Angle) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hReg (n : Angle) := P.seedSphere_signed_regular hχ hz hR hA V.gauge a ha n.val (hUnit n) 1
  have hFields (n : Angle) := seedSphere_fields_contDiffAt D v.1 (p := (a,n.val)) ha
    (hReg n).1 (P.seedSphere_V_contDiffAt hχ hz a ha 1)
  have hLine (n : Space3) : ContDiffAt ℝ 1 (fun y : Space3 => (a,y)) n :=
    contDiffAt_const.prodMk contDiffAt_id
  have hL (n : Angle) : ContinuousAt L n.val :=
    ((hFields n).1.comp n.val (hLine n.val)).continuousAt
  have hW (n : Angle) : ContinuousAt W n.val :=
    ((hFields n).2.1.comp n.val (hLine n.val)).continuousAt
  have hRay : Continuous (fun n : Space3 => radialMap D.q a n) := by
    unfold radialMap
    fun_prop
  have hψ (n : Angle) : ContinuousAt ψ n.val :=
    (hReg n).2.1.continuousAt.comp hRay.continuousAt
  have hE (n : Angle) : ContinuousAt E n.val :=
    ((V.onCut r (Ioc_subset_Icc_self hr) n 1).comp n.val (hLine n.val)).continuousAt
  let O := ⋂ i : Axis, {y : Space3 | ContDiffAt ℝ 1 (S i) y}
  have hO : IsOpen O :=
    isOpen_iInter_of_finite fun i => isOpen_iff_mem_nhds.mpr fun y hy =>
      (show ContDiffAt ℝ 1 (S i) y from hy).eventually (by simp)
  have hSphere : sphere (0 : Space3) 1 ⊆ O := fun y hy =>
    mem_iInter.mpr fun i => ((hFields ⟨y,hy⟩).2.2 i).comp y (hLine y)
  have hS (i : Axis) : ContDiffOn ℝ 1 (S i) O := fun y hy =>
    (show ContDiffAt ℝ 1 (S i) y from mem_iInter.mp hy i).contDiffWithinAt
  have hDiv (n : Angle) : ContinuousAt (flatFaceSphereDiv S) n.val :=
    ((flatFaceSphereDiv_smoothOn hO (k := 0) hS).contDiffAt
      (hO.mem_nhds (hSphere n.property))).continuousAt
  let f : Fin 4 → Space3 → ℝ := ![L,W,ψ,flatFaceSphereDiv S]
  let s : Fin 4 → ℝ := ![2*D.V a,-2,c.gamma*r^2*(φu D r-D.V a/r*φr D r),2]
  have hf (i : Fin 4) (n : Angle) : ContinuousAt (f i) n.val := by
    fin_cases i <;> first | exact hL n | exact hW n | exact hψ n | exact hDiv n
  have hEq : seedFluxKomarReadA D v = fun n => ∑ i, s i * f i n := by
    funext n
    simp [seedFluxKomarReadA,L,W,ψ,S,r,a,s,f,Fin.sum_univ_four]
    ring
  rw [hEq]
  refine ⟨fun n => ⟨continuousAt_finsetSum _ (fun i _ => (hf i n).const_mul (s i)),
    (hE n).const_mul _⟩,?_⟩
  intro H j Z N
  have hLRead : readScalar H j L = seedProjectedLapse D H j v.1 r := rfl
  have hWRead : readScalar H j W = seedProjectedClock D H j v.1 r :=
    seedFluxKomarRead_clock_projection D v hr.1.ne' hk H j hL hW
  have hDivRead : readScalar H j (flatFaceSphereDiv S) =
      -(r^2*angular j)*seedProjectedShift D H j v.1 r :=
    seedFluxKomarRead_div_projection D v hO hSphere hr.1.ne' H j hS
  have hZ : Z 1 = r * readScalar H j ψ := rfl
  constructor
  · rw [seedPolarLie_weightedRead H j s f hf]
    simp [s,f,Fin.sum_univ_four,hLRead,hWRead,hDivRead]
    change _ = c.gamma * (((2*r*φu D r-D.V a*φr D r) * Z 1 -
      2/c.gamma * (seedProjectedClock D H j v.1 r + angular j*r^2*seedProjectedShift D H j v.1 r -
        D.V a*seedProjectedLapse D H j v.1 r)) - r*φu D r*Z 1)
    rw [hZ]
    field_simp [hr.1.ne',(QG.Geometry.gamma_pos c).ne']
    ring
  · have hScalar : readScalar H j E = readScalar H j ψ := by
      unfold readScalar
      exact integral_congr_ae (.of_forall fun n =>
        congrArg (· * H.atMode j n.val) (V.scalar a ha n.val (hUnit n)))
    have hT : readScalar H j T = c.gamma * r^2 * φr D r * readScalar H j E := by
      simp only [readScalar,T,E,a,mul_assoc,integral_const_mul]
    rw [hT,hScalar,hZ]
    ring

/-- The signed scalar and clock contribution equals the solid-angle pairing on the marked cut. -/
theorem SeedDiamondRawInputs.stationProbeClock
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source}, completeIn D Ju →
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ (U : SeedMasterMove P hχ hz (Au-Ru)) (V : SeedMasterMove P hχ hz (Av-Rv)),
        let v := movePoints D.g D.field (Av-Rv) V.ξ
        let R := D.rim
        let X := P.polarLieCoordinate U.ξ
        let f (n : Space3) := (X ((0,R),n)).1.1 * seedFluxKomarReadA D v n -
          (X ((0,R),n)).1.2 * (c.gamma * R^2 * φr D R * V.E ((0,R),n))
        Integrable (fun n : Angle => f n.val) solid ∧
        HasSum (fun j : ModeIndex => if j.type = .scalar then
          let α := seedPolarLieAlpha modes j X (0,R)
          let β := seedPolarLieBeta modes j X (0,R)
          let Z := rawEven D modes v j R
          let N := seedProjectedMomentum D modes j v R
          α * (N 1 - R*φu D R*Z 1) - β * (R*φr D R*Z 1)
          else 0)
          ((∫ n : Angle, f n.val ∂solid) / c.gamma) := by
  intro D Ju Ru Au Jv Rv Av _hJu _hRu _hAu hRv hAv U V v R X f
  let a : QuotientPoint := (0,R)
  let α (n : Space3) := (X (a,n)).1.1
  let β (n : Space3) := (X (a,n)).1.2
  let A := seedFluxKomarReadA D v
  let B (n : Space3) := c.gamma * R^2 * φr D R * V.E (a,n)
  have hR : R ∈ Ioc 0 D.rim := ⟨P.rim_pos,le_rfl⟩
  have ha : a ∈ D.patch := D.chart.2.1 hR
  have hX (n : Angle) := P.polarLieCoordinate_smooth_cut hχ hz ha 1
    (fun n => U.gauge.1 a ha n.val (mem_sphere_zero_iff_norm.mp n.property) 1) n
  have hLine (n : Space3) : ContinuousAt (fun y : Space3 => (a,y)) n :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hα (n : Angle) : ContinuousAt α n.val :=
    (hX n).fst.fst.continuousAt.comp (hLine n.val)
  have hβ (n : Angle) : ContinuousAt β n.val :=
    (hX n).fst.snd.continuousAt.comp (hLine n.val)
  obtain ⟨hCont,hRead⟩ := stationProbeClock_projection P hχ hz hRv hAv V
  have hA (n : Angle) : ContinuousAt A n.val := (hCont n).1
  have hB (n : Angle) : ContinuousAt B n.val := (hCont n).2
  have hiA : Integrable (fun n : Angle => α n.val * A n.val) solid :=
    flatFace_integrableSphere_of_continuousAt fun n => (hα n).mul (hA n)
  have hiB : Integrable (fun n : Angle => β n.val * B n.val) solid :=
    flatFace_integrableSphere_of_continuousAt fun n => (hβ n).mul (hB n)
  have hSum := (seedFluxKomar_scalar_hasSum α A hα hA).sub
    (seedFluxKomar_scalar_hasSum β B hβ hB)
  rw [← integral_sub hiA hiB] at hSum
  refine ⟨hiA.sub hiB,(hSum.div_const c.gamma).congr_fun fun j => ?_⟩
  by_cases hj : j.type = .scalar
  · simp only [hj,ite_true]
    symm
    let Z := rawEven D modes v j R
    let N := seedProjectedMomentum D modes j v R
    let αj := seedPolarLieAlpha modes j X a
    let βj := seedPolarLieBeta modes j X a
    change (αj * readScalar modes j A - βj * readScalar modes j B) / c.gamma =
      αj * (N 1 - R*φu D R*Z 1) - βj * (R*φr D R*Z 1)
    have hAj : readScalar modes j A = c.gamma * (N 1 - R*φu D R*Z 1) := (hRead modes j).1
    have hBj : readScalar modes j B = c.gamma * (R*φr D R*Z 1) := (hRead modes j).2
    rw [hAj,hBj]
    field_simp [(QG.Geometry.gamma_pos c).ne']
  · simp [hj]

end QG.Scalar.Laboratory
