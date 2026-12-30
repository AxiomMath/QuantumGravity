import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedClockJets
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciIntrinsicRows

/-! Intrinsic unit-sphere form of the curved clock equation. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap movePoints)
open QG.Canonical.Null (Diamond Bondi polarGauge)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private basis_at_direction from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleAxial
open private stereo stereo_norm stereoTangent sphereFactor dneg
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_stereo_pole from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private flatRicci_cutDerivative_hasDerivAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciCutSetup
open private flatRicci_fixedBlock_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciPoleNormalization
open private flatRicci_sphereFactor_atPole from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciDoubleDivergence
open private flatRicci_tensorChart_symm from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciTensorChart
open private flatFaceSphereDiv_smoothOn from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciHarmonic
open private SeedDiamondRawInputs.seedRicciPhysicalPatch_open
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciGreen

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

theorem SeedDiamondRawInputs.seedSphere_V_contDiffAt
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ a ∈ D.patch, ∀ m : ℕ, ContDiffAt ℝ m D.V a := by
  intro D a ha m
  exact (contDiffOn_infty.mp P.fields.smooth.2.1 m).contDiffAt
    ((P.open_u.prod P.open_s).mem_nhds ⟨ha.1,ha.2.1⟩)

theorem SeedDiamondRawInputs.seedSphere_signed_regular
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v →
        ∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → ∀ k : ℕ,
          ContDiffAt ℝ k v.1 (radialMap D.q a n) ∧
            ContDiffAt ℝ k v.2 (radialMap D.q a n) ∧ (v.1 (radialMap D.q a n)).IsSymm := by
  intro D J R A hR hA ξ v hGauge a ha n hn k
  have hS := SeedDiamondRawInputs.seedRicciPhysicalPatch_open P hχ hz
  have hs := (P.seedRicciPhysicalPatch_geometry hχ hz _).mpr ⟨a,ha,n,hn,rfl⟩
  obtain ⟨_,_,_,hm,hψ,hSym,_⟩ := P.signedGreen_bondiEuler hχ hz hR hA hGauge
  exact ⟨contDiffAt_metric_iff.mpr fun i j => ((hm i j).of_le (by simp)).contDiffAt (hS.mem_nhds hs),
    (hψ.of_le (by simp)).contDiffAt (hS.mem_nhds hs), hSym _ hs⟩

theorem seedSphere_shiftJet_normal (D : Diamond e b z) (v : Metric4)
    (a : QuotientPoint) {n : Space3} (hn : ‖n‖ = 1)
    (hm : ∀ i, DifferentiableAt ℝ (seedSphereShift D v i) (a,n)) :
    (∑ i : Axis, n i * flatRicciCutDerivative (seedSphereShift D v i) (a,n)) = 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (flatRicci_cutDerivative_hasDerivAt (hm i)).const_mul (n i)
  exact h.unique ((hasDerivAt_const a.2 (0 : ℝ)).congr_of_eventuallyEq
    (.of_forall fun s => seedSphere_shift_normal D v (a.1,s) hn))

theorem SeedDiamondRawInputs.signedGreen_seedSphere_clock_at
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {u r : ℝ}, (u,r) ∈ D.patch →
        let a : QuotientPoint := (u,r)
        let ℓ (n : Space3) := seedRicciLapse D v.1 (a,n)
        let B (n : Space3) := seedSphereBlock D v.1 (a,n)
        let T := seedSphereClockFluxAt D v.1 a
        ∀ n : Space3, ‖n‖ = 1 →
          2*deriv (fun s => seedRicciClock D v.1 ((u,s),n)) r =
            2*D.k a*ℓ n - D.k a * flatFaceSphereDiv (fun i => flatFaceSpherePartial ℓ i) n +
              D.k a * flatFaceSphereDiv (flatFaceSphereTensorDiv B) n + flatFaceSphereDiv T n := by
  intro D J R A hR hA ξ v hGauge hBondi u r ha a ℓ B T n hn
  let p := facePastArealPole u r
  obtain ⟨E,hE⟩ := basis_at_direction n hn
  let F := EuclideanSpace.basisFun Axis ℝ
  let O := F.equiv E (Equiv.refl Axis)
  have hO : O (axis 0) = n := by
    have hF : F 0 = axis 0 := by simp [F,axis]
    rw [← hF,show O (F 0) = E 0 from OrthonormalBasis.equiv_apply_basis ..,hE]
  let y := O (stereo p)
  have hy : y = n := by
    change O (stereo p) = n
    rw [show stereo p = axis 0 from flatRicci_stereo_pole _ _, hO]
  have hUnit (q : Four) : ‖O (stereo q)‖ = 1 := by
    simpa only [LinearIsometryEquiv.norm_map] using stereo_norm q
  have hr : r ≠ 0 := (D.chart.2.2.2 a ha).2.1.ne'
  have hV (a : QuotientPoint) (ha : a ∈ D.patch) : ContDiffAt ℝ 2 D.V a :=
    P.seedSphere_V_contDiffAt hχ hz a ha 2
  have hReg := P.seedSphere_signed_regular hχ hz hR hA hGauge
  have hSmooth (a : QuotientPoint) (ha : a ∈ D.patch) (n : Space3) (hn : ‖n‖ = 1) :
      ContDiffAt ℝ 2 v.1 (radialMap D.q a n) := (hReg a ha n hn 2).1
  have hFields (n : Space3) (hn : ‖n‖ = 1) :=
    seedSphere_fields_contDiffAt D v.1 (p := (a,n)) ha (hSmooth a ha n hn) (hV a ha)
  have hLine (n : Space3) : ContDiffAt ℝ 2 (fun w : Space3 => (a,w)) n :=
    contDiffAt_const.prodMk contDiffAt_id
  have hL (n : Space3) (hn : ‖n‖ = 1) : ContDiffAt ℝ 2 ℓ n := (hFields n hn).1.comp n (hLine n)
  have hB (n : Space3) (hn : ‖n‖ = 1) (i j : Axis) : ContDiffAt ℝ 2 (fun w => B w i j) n :=
    (seedSphere_block_contDiffAt D v.1 ha (hSmooth a ha n hn) i j).comp n (hLine n)
  have hS (n : Space3) (hn : ‖n‖ = 1) : (B n)ᵀ = B n ∧ TTproject n (B n) = B n :=
    seedSphere_block_screen D v.1 ha hn (hReg a ha n hn 2).2.2 hBondi
  let C := flatRicciTensorChart O B
  let Y (q : Four) := ℓ (O (stereo q))
  let W (i : Index) (q : Four) := ∑ j : Axis, O (stereoTangent i q) j * T j (O (stereo q))
  have hJets := seedSphere_chartClockJets_at D v.1 O ha hV hSmooth
  have hTrace := P.signedGreen_seedRicci_clock hχ hz hR hA hGauge hBondi O ha
  dsimp only at hJets hTrace
  rw [hJets.1,
    hJets.2.1 2 (Or.inl rfl),hJets.2.1 3 (Or.inr rfl),
    hJets.2.2.1 2 2 2 2 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl),
    hJets.2.2.1 2 2 3 3 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl),
    hJets.2.2.1 2 3 2 3 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)] at hTrace
  have hj₂ := hJets.2.2.2 2 (Or.inl rfl)
  have hj₃ := hJets.2.2.2 3 (Or.inr rfl)
  have hTrace' : 2*deriv (fun s => seedRicciClock D v.1 ((u,s),n)) r =
      2*D.k a*Y p - D.k a * (d4 (d4 Y 2) 2 p+d4 (d4 Y 3) 3 p)/4 +
        D.k a * (d4 (d4 (C 2 2) 2) 2 p-d4 (d4 (C 2 2) 3) 3 p+
          2*d4 (d4 (C 2 3) 2) 3 p)/16 + (d4 (W 2) 2 p+d4 (W 3) 3 p)/4 := by
    rw [hO] at hTrace
    apply mul_left_cancel₀ (show (64 : ℝ) * r ≠ 0 by exact mul_ne_zero (by norm_num) hr)
    field_simp [hr] at hTrace hj₂ hj₃
    linear_combination hTrace - 16*hj₂ - 16*hj₃
  let Tvec (w : Space3) : Space3 := WithLp.toLp 2 (fun i : Axis => T i w)
  have hT (n : Space3) (hn : ‖n‖ = 1) (i : Axis) : ContDiffAt ℝ 1 (T i) n := by
    have hm := (hFields n hn).2.2 i
    have hm₁ : ContDiffAt ℝ 1 (flatRicciCutDerivative (seedSphereShift D v.1 i)) (a,n) :=
      (hm.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hm₀ : ContDiffAt ℝ 1 (fun w => seedSphereShift D v.1 i (a,w)) n :=
      (hm.of_le (by decide : (1:ℕ∞ω) ≤ 2)).comp n ((hLine n).of_le (by decide))
    exact (hm₁.comp n ((hLine n).of_le (by decide))).add
      ((contDiffAt_const.mul hm₀).div_const r)
  have hDiff : DifferentiableAt ℝ Tvec y := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.differentiableAt.comp y
    exact differentiableAt_pi.mpr fun i => (hT y (hUnit p) i).differentiableAt one_ne_zero
  have htf : (∑ i : Axis, y i * T i y) = 0 := by
    have h0 := seedSphere_shift_normal D v.1 a (hUnit p)
    have h1 := seedSphere_shiftJet_normal D v.1 a (hUnit p)
      (fun i => ((hFields y (hUnit p)).2.2 i).differentiableAt two_ne_zero)
    rw [show (∑ i : Axis, y i * T i y) =
        (∑ i : Axis, y i * flatRicciCutDerivative (seedSphereShift D v.1 i) (a,y)) +
        (2/r) * (∑ i : Axis, y i * seedSphereShift D v.1 i (a,y)) by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [T,seedSphereClockFluxAt]; ring,
      h0,h1,mul_zero,add_zero]
  have hF := (flatRicci_sphereFactor_atPole u r).1
  have hLap := flatRicci_laplacian_of_stereo p O (fun q => hL _ (hUnit q))
  change sphereFactor p*flatFaceSphereDiv (fun i => flatFaceSpherePartial ℓ i) y =
    d4 (d4 Y 2) 2 p+d4 (d4 Y 3) 3 p at hLap
  have hTO : ⟪y,Tvec y⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    simpa only [star_trivial,mul_comm] using htf
  have hShift := flatRicciSphereDiv_of_stereo p O hDiff hTO
  have hShift' : sphereFactor p * flatFaceSphereDiv T y = d4 (W 2) 2 p+d4 (W 3) 3 p := by
    have he (j : Index) : (fun q : Four => ⟪Tvec (O (stereo q)),O (stereoTangent j q)⟫_ℝ) = W j := by
      funext q
      rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
      simp only [star_trivial,W,Tvec]
    change sphereFactor p * flatFaceSphereDiv T y =
      d4 (fun q => ⟪Tvec (O (stereo q)),O (stereoTangent 2 q)⟫_ℝ) 2 p +
      d4 (fun q => ⟪Tvec (O (stereo q)),O (stereoTangent 3 q)⟫_ℝ) 3 p at hShift
    rwa [he,he] at hShift
  have hCD (i j : Index) : ContDiffAt ℝ 2 (C i j) p :=
    flatRicci_fixedBlock_contDiffAt O le_rfl (hB y (hUnit p)) i j
  have hBD (i : Axis) : DifferentiableAt ℝ (flatFaceSphereTensorDiv B i) y := by
    let U : Set Space3 := {y | ∀ k : Axis, ContDiffAt ℝ 2 (fun w => B w k i) y}
    have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun y hy =>
      Filter.eventually_all.mpr fun k => (hy k).eventually (by simp)
    have hyU : y ∈ U := fun k => hB y (hUnit p) k i
    exact ((flatFaceSphereDiv_smoothOn hU (k := 1) (fun k y hy => (hy k).contDiffWithinAt)).contDiffAt
      (hU.mem_nhds hyU)).differentiableAt one_ne_zero
  have hDD := flatRicci_doubleDiv_atPole u r O (fun w hw => (hS w hw).2) (fun w hw => (hS w hw).1) hB hBD hCD
  change 16 * flatFaceSphereDiv (flatFaceSphereTensorDiv B) y =
    d4 (d4 (C 2 2) 2) 2 p + d4 (d4 (C 3 2) 3) 2 p +
      (d4 (d4 (C 2 3) 2) 3 p + d4 (d4 (C 3 3) 3) 3 p) at hDD
  have hSym : C 3 2 = C 2 3 := funext fun q => flatRicci_tensorChart_symm q O ((hS _ (hUnit q)).1) 3 2
  have hTr : C 3 3 = fun q => -C 2 2 q := by
    funext q
    have h := flatRicci_tensorChart_trace q O (B := B) ((hS _ (hUnit q)).2)
    change C 2 2 q + C 3 3 q = 0 at h
    linarith only [h]
  rw [hSym,hTr,show d4 (fun q => -C 2 2 q) 3 = (fun q => -d4 (C 2 2) 3 q) from
    funext fun q => dneg (C 2 2) 3 q,dneg,QG.Scalar.Geometry.ADM.d4_comm_at (hCD 2 3) 3 2] at hDD
  rw [hF] at hLap hShift'
  change 2*deriv (fun s => seedRicciClock D v.1 ((u,s),n)) r =
      2*D.k a*ℓ n - D.k a * flatFaceSphereDiv (fun i => flatFaceSpherePartial ℓ i) n +
        D.k a * flatFaceSphereDiv (flatFaceSphereTensorDiv B) n + flatFaceSphereDiv T n
  rw [← hy]
  change 2*deriv (fun s => seedRicciClock D v.1 ((u,s),y)) r = 2*D.k a*Y p - _ + _ + _
  rw [← hy] at hTrace'
  linear_combination hTrace' + D.k a*hLap/4 - D.k a*hDD/16 - hShift'/4

theorem SeedDiamondRawInputs.signedGreen_seedSphere_clock
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ r : ℝ, (0,r) ∈ D.patch →
        let a : QuotientPoint := (0,r)
        let ℓ (n : Space3) := seedRicciLapse D v.1 (a,n)
        let B (n : Space3) := seedSphereBlock D v.1 (a,n)
        let T := seedSphereClockFlux D v.1 r
        ∀ n : Space3, ‖n‖ = 1 →
          2*deriv (fun s => seedRicciClock D v.1 ((0,s),n)) r =
            2*D.k a*ℓ n - D.k a * flatFaceSphereDiv (fun i => flatFaceSpherePartial ℓ i) n +
              D.k a * flatFaceSphereDiv (flatFaceSphereTensorDiv B) n + flatFaceSphereDiv T n := by
  intro D J R A hR hA ξ v hGauge hBondi r ha
  exact P.signedGreen_seedSphere_clock_at hχ hz hR hA hGauge hBondi ha

end QG.Scalar.Laboratory
