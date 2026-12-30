import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatKomarScalarMomentum
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarSum
import QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients

/-! The scalar part of the mixed Komar rim pairing on the marked vacuum diamond. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed QuotientPoint Harmonics ModeIndex angular movePoints readScalar)
open QG.Canonical.Null (completeIn φr φu)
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
open private highEnergy_a from QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {τ b : ℝ} {χ : Test} {shape : ℝ}

/-- The transverse Komar coefficient of a signed Green pair in vacuum
is continuous on the rim sphere, and each projection is γ times the
second radial momentum component. -/
theorem SeedDiamondRawInputs.signedGreen_flatKomarReadA
    (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ V : SeedMasterMove P hχ hz (A-R),
        let v := movePoints D.g D.field (A-R) V.ξ
        (∀ n : Angle, ContinuousAt (seedFluxKomarReadA D v) n.val) ∧
        ∀ (H : Harmonics) (j : ModeIndex),
          readScalar H j (seedFluxKomarReadA D v) = c.gamma * seedProjectedMomentum D H j v D.rim 1 := by
  intro D J R A hR hA V v
  let r := D.rim
  let a : QuotientPoint := (0,r)
  have hr : r ∈ Ioc 0 D.rim := ⟨P.rim_pos,le_rfl⟩
  have ha : a ∈ D.patch := D.chart.2.1 hr
  have hk : D.k a ≠ 0 := (D.chart.2.2.2 a ha).1.ne'
  obtain ⟨hφr,hφu⟩ := P.vacuum_bondiDerivatives hχ hz r hr
  change φr D r = 0 at hφr
  change φu D r = 0 at hφu
  let L (n : Space3) := seedRicciLapse D v.1 (a,n)
  let W (n : Space3) := seedRicciClock D v.1 (a,n)
  let S (i : Axis) (n : Space3) := seedSphereShift D v.1 i (a,n)
  have hFields (n : Angle) := seedSphere_fields_contDiffAt D v.1 (p := (a,n.val)) ha
    (P.seedSphere_signed_regular hχ hz hR hA V.gauge a ha n.val
      (mem_sphere_zero_iff_norm.mp n.property) 1).1
    (P.seedSphere_V_contDiffAt hχ hz a ha 1)
  have hCut (n : Space3) : ContDiffAt ℝ 1 (fun y : Space3 => (a,y)) n :=
    contDiffAt_const.prodMk contDiffAt_id
  have hL (n : Angle) : ContinuousAt L n.val :=
    ((hFields n).1.comp n.val (hCut n.val)).continuousAt
  have hW (n : Angle) : ContinuousAt W n.val :=
    ((hFields n).2.1.comp n.val (hCut n.val)).continuousAt
  let O := ⋂ i : Axis, {y : Space3 | ContDiffAt ℝ 1 (S i) y}
  have hO : IsOpen O :=
    isOpen_iInter_of_finite fun i => isOpen_iff_mem_nhds.mpr fun y hy =>
      (show ContDiffAt ℝ 1 (S i) y from hy).eventually (by simp)
  have hSphere : sphere (0 : Space3) 1 ⊆ O := fun y hy =>
    mem_iInter.mpr fun i => ((hFields ⟨y,hy⟩).2.2 i).comp y (hCut y)
  have hS (i : Axis) : ContDiffOn ℝ 1 (S i) O := fun y hy =>
    (show ContDiffAt ℝ 1 (S i) y from mem_iInter.mp hy i).contDiffWithinAt
  have hDiv (n : Angle) : ContinuousAt (flatFaceSphereDiv S) n.val :=
    ((flatFaceSphereDiv_smoothOn hO (k := 0) hS).contDiffAt
      (hO.mem_nhds (hSphere n.property))).continuousAt
  let f : Fin 3 → Space3 → ℝ := ![L,W,flatFaceSphereDiv S]
  let s : Fin 3 → ℝ := ![2*D.V a,-2,2]
  have hf (i : Fin 3) (n : Angle) : ContinuousAt (f i) n.val := by
    fin_cases i
    · exact hL n
    · exact hW n
    · exact hDiv n
  have hA : seedFluxKomarReadA D v = fun n => ∑ i, s i * f i n := by
    funext n
    change 2*D.V a*L n - 2*W n + c.gamma*r^2*(φu D r-D.V a/r*φr D r) *
      v.2 (QG.ScalarModel.Null.radialMap D.q a n) + 2*flatFaceSphereDiv S n = _
    simp [hφu,hφr,s,f,Fin.sum_univ_three]
    ring
  rw [hA]
  refine ⟨fun n => continuousAt_finsetSum _ (fun i _ => (hf i n).const_mul (s i)),?_⟩
  intro H j
  have hLRead : readScalar H j L = seedProjectedLapse D H j v.1 r := rfl
  have hWRead : readScalar H j W = seedProjectedClock D H j v.1 r :=
    seedFluxKomarRead_clock_projection D v hr.1.ne' hk H j hL hW
  have hDivRead : readScalar H j (flatFaceSphereDiv S) =
      -(r^2*angular j)*seedProjectedShift D H j v.1 r :=
    seedFluxKomarRead_div_projection D v hO hSphere hr.1.ne' H j hS
  rw [seedPolarLie_weightedRead H j s f hf]
  simp [s,f,Fin.sum_univ_three,hLRead,hWRead,hDivRead]
  change _ = c.gamma * ((2*r*φu D r-D.V a*φr D r) * QG.Canonical.Null.rawEven D H v j r 1 -
    2/c.gamma * (seedProjectedClock D H j v.1 r + angular j*r^2*seedProjectedShift D H j v.1 r -
      D.V a*seedProjectedLapse D H j v.1 r))
  rw [hφr,hφu]
  field_simp [(QG.Geometry.gamma_pos c).ne']
  ring

/-- The transverse displacement of the complete first source pairs to
zero against the second signed move's transverse Komar coefficient. -/
theorem SeedDiamondRawInputs.signedGreen_flatKomarScalar_zero
    (P : SeedDiamondRawInputs e 0 τ b) (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source}, completeIn D Ju →
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ (U : SeedMasterMove P hχ hz (Au-Ru)) (V : SeedMasterMove P hχ hz (Av-Rv)),
        let X := P.polarLieCoordinate U.ξ
        let v := movePoints D.g D.field (Av-Rv) V.ξ
        let a : QuotientPoint := (0,D.rim)
        Integrable (fun n : Angle => (X (a,n.val)).1.1 * seedFluxKomarReadA D v n.val) solid ∧
        (∫ n : Angle, (X (a,n.val)).1.1 * seedFluxKomarReadA D v n.val ∂solid) = 0 := by
  intro D Ju Ru Au Jv Rv Av hJu hRu hAu hRv hAv U V X v a
  let α (n : Space3) := (X (a,n)).1.1
  have hr : D.rim ∈ Ioc 0 D.rim := ⟨P.rim_pos,le_rfl⟩
  have ha : a ∈ D.patch := D.chart.2.1 hr
  have hX (n : Angle) := P.polarLieCoordinate_smooth_cut hχ hz ha 1
    (fun n => U.gauge.1 a ha n.val (mem_sphere_zero_iff_norm.mp n.property) 1) n
  have hCut (n : Space3) : ContinuousAt (fun y : Space3 => (a,y)) n :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hα (n : Angle) : ContinuousAt α n.val :=
    (hX n).fst.fst.continuousAt.comp (hCut n.val)
  obtain ⟨hA,hRead⟩ := P.signedGreen_flatKomarReadA hχ hz hRv hAv V
  refine ⟨flatFace_integrableSphere_of_continuousAt (fun n => (hα n).mul (hA n)),?_⟩
  have hSum := seedFluxKomar_scalar_hasSum α (seedFluxKomarReadA D v) hα hA
  apply hSum.unique
  refine hasSum_zero.congr_fun fun j => ?_
  by_cases hs : j.type = .scalar
  · simp only [hs,ite_true]
    by_cases hj : 2 ≤ j.degree
    · have hHigh : 2 < angular j := lt_of_lt_of_le (by norm_num) (highEnergy_a j hj)
      change seedPolarLieAlpha modes j X a * readScalar modes j (seedFluxKomarReadA D v) = 0
      rw [P.signedGreen_flatKomarAlpha_zero hχ hz hJu hRu hAu U modes j hHigh,zero_mul]
    · have hN := P.signedGreen_flatKomarLowMomentum_zero hχ hz hRv hAv V modes j
        (Nat.lt_of_not_ge hj) hr
      rw [hRead modes j,hN]
      simp
  · simp [hs]

end QG.Scalar.Laboratory
