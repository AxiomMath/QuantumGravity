import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceVacuumRicci
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceGaugeTip
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation

/-! The common Cartesian displacement on the literal vacuum patch. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed lie movePoints polarFrame radialMap)
open QG.Canonical.Null (Bondi polarGauge tangentBlock tangentMix)
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private vacuumTensor from QG.Scalar.Measurements.Area.VacuumArea
open private dadd from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem flatFaceMetricPair_scale (g : Tensor) (v w : Four) (x y z : ℝ) :
    metricPair (x • g) (y • v) (z • w) = (x*y*z) * metricPair g v w := by
  simp only [metricPair,Matrix.smul_apply,← coordinate_apply,map_smul,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem SeedDiamondRawInputs.vacuum_bondi_of_normalizedContractions
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) (h : Metric4)
    (K : FlatFaceRayPoint → Tensor) :
    let D := P.realize hχ hz
    (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
      let q := (((D.q (a.1,0)).1,a.2),n)
      let L := flatFaceRayNull n
      let S (i : Axis) := flatFaceRayScreen n (axis i)
      h (radialMap D.q a n) = a.2^2 • K q ∧
      metricPair (K q) L L = 0 ∧ (∀ i, metricPair (K q) L (S i) = 0) ∧
      ∑ i, metricPair (K q) (S i) (S i) = 0) → Bondi D h := by
  intro D hC a ha n hn
  let q := (((D.q (a.1,0)).1,a.2),n)
  let L := flatFaceRayNull n
  let S (i : Axis) := flatFaceRayScreen n (axis i)
  obtain ⟨hMetric,hNull,hMix,hTrace⟩ := hC a ha n hn
  have hL : polarFrame D.q a n (0,1) 0 = L := by
    rw [P.vacuum_patch_frame hχ hz a ha]
    simp [L,flatFaceRayNull]
  have hS (i : Axis) : polarFrame D.q a n 0 (axis i) = a.2 • S i := by
    rw [P.vacuum_patch_frame hχ hz a ha]
    simp [S,flatFaceRayScreen,flatFaceScreen,Prod.smul_mk]
  refine ⟨?_,fun i => ?_,?_⟩
  · rw [hMetric,hL,← one_smul ℝ L,flatFaceMetricPair_scale,hNull,mul_zero]
  · rw [tangentMix,hMetric,hL,hS]
    rw [← one_smul ℝ L,flatFaceMetricPair_scale,hMix,mul_zero]
  · simp only [tangentBlock,Matrix.trace,Matrix.diag_apply,Matrix.of_apply,
      hMetric,hS,flatFaceMetricPair_scale,← Finset.mul_sum]
    rw [show (∑ i, metricPair (K q) (S i) (S i)) = 0 from hTrace,mul_zero]

private theorem flatFaceLie_add {g : Metric4} {X Y : Four → Four} {p : Four}
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) :
    lie g (X + Y) p = lie g X p + lie g Y p := by
  have hCoordinate (k : Index) (q : Four) :
      at4 ((X+Y) q) k = at4 (X q) k + at4 (Y q) k := by
    simpa only [coordinate_apply,Pi.add_apply] using (coordinate k).map_add (X q) (Y q)
  have hD (k a : Index) :
      d4 (fun q => at4 (X q) k + at4 (Y q) k) a p =
        d4 (fun q => at4 (X q) k) a p + d4 (fun q => at4 (Y q) k) a p := by
    apply dadd
    · simpa only [Function.comp_def,coordinate_apply] using
        (coordinate k).differentiableAt.comp p hX
    · simpa only [Function.comp_def,coordinate_apply] using
        (coordinate k).differentiableAt.comp p hY
  ext i j
  simp only [lie,Matrix.of_apply,Matrix.add_apply,hCoordinate,hD,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The observer-axis move and the cubic correction give a single smooth
displacement on the original patch, independent of the choice of harmonic.
The moved metric satisfies Bondi gauge and the vacuum Ricci equation, with
a smooth signed coefficient after division by the squared radius. -/
theorem SeedDiamondRawInputs.vacuum_signedGreen_bondiMove
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∃ (ξ : Four → Four) (K : FlatFaceRayPoint → Tensor),
        (∀ m : ℕ, ContDiffOn ℝ m K (flatFaceRayRegion D.slab)) ∧
        polarGauge D.q D.patch ξ (movePoints D.g D.field (A-R) ξ) ∧
        Bondi D (movePoints D.g D.field (A-R) ξ).1 ∧
        ∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
          let p := radialMap D.q a n
          let q := (((D.q (a.1,0)).1,a.2),n)
          let v := movePoints D.g D.field (A-R) ξ
          (∀ m : ℕ, ContDiffAt ℝ m ξ p) ∧
          v.1 p = a.2^2 • K q ∧ ricciVariation D.g v.1 p = 0 := by
  intro D J R A hR hA
  have hv : SeedVacuumFaceGeometry D τ := P.vacuum_face hχ hz
  let X₀ := flatFaceVacuumAxisMove (A-R).1
  let w := movePoints D.g D.field (A-R) X₀
  obtain ⟨hX₀,H,hH,hFactor⟩ := P.vacuum_signedGreen_axisFactor hχ hz hR hA
  have hOpen := D.regular.1
  have hConvex : Convex ℝ D.slab := hv.slab.symm ▸ convex_Ioo _ _
  let Z := flatFaceBondiShiftCore H
  have hZ (m : ℕ) : ContDiffOn ℝ m Z (flatFaceRayRegion D.slab) :=
    flatFaceBondiShiftCore_smooth hOpen hConvex (hH (m+2))
  let X₁ := flatFaceCartesianCubic Z
  let ξ := X₀ + X₁
  let K (q : FlatFaceRayPoint) := H q + flatFaceCubicLieCore vacuumTensor Z q
  have hK (m : ℕ) : ContDiffOn ℝ m K (flatFaceRayRegion D.slab) :=
    (hH m).add (flatFaceCubicLieCore_smooth hOpen (hZ (m+1)) _)
  have hPhysical : ∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
      let p := radialMap D.q a n
      let q := (((D.q (a.1,0)).1,a.2),n)
      let v := movePoints D.g D.field (A-R) ξ
      (∀ m : ℕ, ContDiffAt ℝ m ξ p) ∧
      v.1 p = a.2^2 • K q ∧ ricciVariation D.g v.1 p = 0 := by
    intro a ha n hn p q v
    have hRad : D.q a = (q.1.1-a.2,a.2) ∧ ∀ s ∈ Icc 0 a.2, q.1.1-s ∈ D.slab :=
      P.vacuum_patch_ray_segment hχ hz a ha
    have hRadius := (D.chart.2.2.2 a ha).2.1
    have ht := hRad.2 0 ⟨le_rfl,hRadius.le⟩
    rw [sub_zero] at ht
    have htr := hRad.2 a.2 ⟨hRadius.le,le_rfl⟩
    have hq : q ∈ flatFaceRayRegion D.slab := ⟨ht,htr⟩
    have hP : p = (q.1.1-q.1.2,q.1.2 • n) := by
      change ((D.q a).1,(D.q a).2 • n) = (q.1.1-q.1.2,q.1.2 • n)
      rw [hRad.1]
    let S : Set Four := {y | y.2 ≠ 0} ∩ (Prod.fst ⁻¹' D.slab) ∩
      ((fun y : Four => y.1+‖y.2‖) ⁻¹' D.slab)
    have hS : IsOpen S :=
      ((isClosed_eq continuous_snd continuous_const).isOpen_compl.inter
        (hOpen.preimage continuous_fst)).inter (hOpen.preimage (continuous_fst.add continuous_snd.norm))
    have hNorm : ‖p.2‖ = a.2 := by
      rw [hP]
      simp [q,norm_smul,Real.norm_eq_abs,abs_of_pos hRadius,hn]
    have hp : p ∈ S := by
      refine ⟨⟨norm_ne_zero_iff.mp (hNorm.trans_ne hRadius.ne'),?_⟩,?_⟩
      · rw [hP]
        exact htr
      · change p.1 + ‖p.2‖ ∈ D.slab
        rw [hNorm,hP]
        simpa only [q,sub_add_cancel] using ht
    have hx₀ (m : ℕ) {y : Four} (hy : y ∈ S) : ContDiffAt ℝ m X₀ y :=
      (hX₀ m).contDiffAt ((hOpen.preimage continuous_fst).mem_nhds hy.1.2)
    have hx₁ (m : ℕ) {y : Four} (hy : y ∈ S) : ContDiffAt ℝ m X₁ y :=
      flatFaceCartesianCubic_smooth hy.1.1 ((hZ m).contDiffAt
        ((flatFaceRayRegion_isOpen hOpen).mem_nhds
          ⟨hy.2,by simpa only [flatFaceCartesianToRay,add_sub_cancel_right] using
            (show y.1 ∈ D.slab from hy.1.2)⟩))
    have hξ (m : ℕ) {y : Four} (hy : y ∈ S) : ContDiffAt ℝ m ξ y :=
      (hx₀ m hy).add (hx₁ m hy)
    have hF : w.1 p = a.2^2 • H q := by
      rw [hP]
      exact hFactor q hq
    have hVC : (movePoints D.g D.field w X₁).1 p = a.2^2 •
        (H q+flatFaceCubicLieCore (D.g p) Z q) :=
      (P.vacuum_cubic_normalizedBlock hχ hz w H Z a ha n hn
        (((hZ 1).contDiffAt ((flatFaceRayRegion_isOpen hOpen).mem_nhds hq)).differentiableAt one_ne_zero)
        hF).1
    have hLie := flatFaceLie_add (g := D.g) ((hx₀ 1 hp).differentiableAt one_ne_zero)
      ((hx₁ 1 hp).differentiableAt one_ne_zero)
    have hV : v.1 p = (movePoints D.g D.field w X₁).1 p := by
      change (A-R).1 p + lie D.g (X₀+X₁) p = (A-R).1 p + lie D.g X₀ p + lie D.g X₁ p
      rw [hLie,add_assoc]
    refine ⟨fun m => hξ m hp,?_,?_⟩
    · rw [hV,hVC,congrFun hv.metric p]
    · exact P.vacuum_signedGreen_move_ricci hχ hz hR hA hS hp hp.1.2
        (fun y hy => (hξ 3 hy).contDiffWithinAt)
  have hGauge : polarGauge D.q D.patch ξ (movePoints D.g D.field (A-R) ξ) :=
    P.vacuum_polarGauge_of_signedMove hχ hz hX₀ (fun m => (hA.1 m).2.sub (hR.1 m).2)
      hZ hK (fun a ha n hn => ⟨(hPhysical a ha n hn).1,(hPhysical a ha n hn).2.1⟩)
  have hBondi : Bondi D (movePoints D.g D.field (A-R) ξ).1 := by
    apply P.vacuum_bondi_of_normalizedContractions hχ hz _ K
    intro a ha n hn
    have hRadius := (D.chart.2.2.2 a ha).2.1
    have hSeg := (P.vacuum_patch_ray_segment hχ hz a ha).2
    have ht := hSeg 0 ⟨le_rfl,hRadius.le⟩
    rw [sub_zero] at ht
    have htr := hSeg a.2 ⟨hRadius.le,le_rfl⟩
    refine ⟨(hPhysical a ha n hn).2.1,?_⟩
    exact flatFaceBondiCancellation (K := H) (t := (D.q (a.1,0)).1) (r := a.2) (n := n)
      hOpen hConvex hH hRadius hn ⟨ht,htr⟩
  exact ⟨ξ,K,hK,hGauge,hBondi,hPhysical⟩

/-- The signed move with its Cartesian Ricci and regularity properties. -/
theorem SeedDiamondRawInputs.vacuum_signedGreen_commonMove
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∃ (ξ : Four → Four) (K : FlatFaceRayPoint → Tensor),
        (∀ m : ℕ, ContDiffOn ℝ m K (flatFaceRayRegion D.slab)) ∧
        polarGauge D.q D.patch ξ (movePoints D.g D.field (A-R) ξ) ∧
        ∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
          let p := radialMap D.q a n
          let q := (((D.q (a.1,0)).1,a.2),n)
          let v := movePoints D.g D.field (A-R) ξ
          (∀ m : ℕ, ContDiffAt ℝ m ξ p) ∧
          v.1 p = a.2^2 • K q ∧ ricciVariation D.g v.1 p = 0 := by
  intro D J R A hR hA
  obtain ⟨ξ,K,hK,hGauge,_,hPhysical⟩ := P.vacuum_signedGreen_bondiMove hχ hz hR hA
  exact ⟨ξ,K,hK,hGauge,hPhysical⟩

end QG.Scalar.Laboratory
