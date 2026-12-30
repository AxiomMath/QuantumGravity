import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedClockSphere
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciScalarDivergence

/-! The lapse and radial shift contributions in the off-diagonal angular equation. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap movePoints)
open QG.Canonical.Null (Bondi polarGauge)
open QG.Scalar.Geometry.Gauge (coordinate d4_mul pullMetric)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff d4_comm_at)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base stereo stereo_norm stereoTangent pole_coords dneg
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_stereo_pole from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private flatRicci_rotatedTangent_differentiable flatRicci_rotatedTangent_derivative
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciTensorDivergence
open private flatRicci_chartCut_contDiffAt flatRicci_chartCovector_contDiffAt flatRicci_d4_sum
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciChartJets
open private flatRicci_fixedCut flatRicci_fixedCut_contDiffAt flatRicci_fixedCovector_contDiffAt
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciPoleNormalization
open private flatRicci_d4_congr flatRicci_d4_congr_germ flatRicci_d4d4_cutScale
  from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadiusFactors
open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation

set_option autoImplicit false

/-- The sum of the two angular derivatives of a Cartesian covector. -/
def seedMasterSymmGradient (v : Vector3) (n : Space3) : Mat3 :=
  Matrix.of fun i j => flatFaceSpherePartial (v j) i n + flatFaceSpherePartial (v i) j n

private def seedMasterCutCovector (O : Space3 ≃ₗᵢ[ℝ] Space3) (w : Vector3)
    (j : Index) (q : Four) : ℝ :=
  ∑ i : Axis, O (stereoTangent j q) i * w i (O (stereo q))

private theorem seedMaster_cutCovector_cross (u r : ℝ) (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (w : Vector3) (i j : Index) (hij : i ≠ j)
    (hw : ∀ a, DifferentiableAt ℝ (w a) (O (stereo (facePastArealPole u r)))) :
    let p := facePastArealPole u r
    let n := O (stereo p)
    let t (a : Index) := O (stereoTangent a p)
    d4 (seedMasterCutCovector O w j) i p =
      ∑ a : Axis, ∑ b : Axis, t i a * flatFaceSpherePartial (w b) a n * t j b := by
  intro p n t
  have hZero : fderiv ℝ (fun q => O (stereoTangent j q)) p (unit4 i) = 0 := by
    rw [flatRicci_rotatedTangent_derivative]
    change O (fderiv ℝ (stereoTangent j) (facePastArealPole u r) (unit4 i)) = 0
    rw [flatRicci_stereoTangent_derivative_atPole]
    have h : ¬ ((i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3)) := by
      rintro (⟨hi,hj⟩ | ⟨hi,hj⟩) <;> exact hij (hi.trans hj.symm)
    simp [h]
  let A (b : Axis) (q : Four) := O (stereoTangent j q) b
  let F (b : Axis) (q : Four) := w b (O (stereo q))
  have hA (b : Axis) : DifferentiableAt ℝ (A b) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) b).differentiableAt.comp p
      (flatRicci_rotatedTangent_differentiable O j p)
  have hA₀ (b : Axis) : d4 (A b) i p = 0 := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) b).hasFDerivAt.comp p
      (flatRicci_rotatedTangent_differentiable O j p).hasFDerivAt).fderiv
    change fderiv ℝ (A b) p = _ at h
    rw [d4,h,ContinuousLinearMap.comp_apply,hZero,map_zero]
  have hF (b : Axis) : DifferentiableAt ℝ (F b) p :=
    (hw b).comp p ((flatRicci_chartCut_contDiffAt O p).snd.differentiableAt two_ne_zero)
  have hF₁ (b : Axis) : d4 (F b) i p = ∑ a : Axis, t i a * flatFaceSpherePartial (w b) a n :=
    (flatRicci_gradient_of_stereo p O (hw b) i).symm
  change d4 (fun q => ∑ b : Axis, A b q * F b q) i p = _
  rw [flatRicci_d4_sum (fun b => (hA b).fun_mul (hF b))]
  simp_rw [d4_mul (hA _) (hF _), hA₀, zero_mul, zero_add, hF₁, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change t j b * (t i a * flatFaceSpherePartial (w b) a n) = _
  ring

private theorem seedMaster_symmGradient_atPole (u r : ℝ) (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (w : Vector3)
    (hw : ∀ a, DifferentiableAt ℝ (w a) (O (stereo (facePastArealPole u r)))) :
    let p := facePastArealPole u r
    let n := O (axis 0)
    d4 (seedMasterCutCovector O w 3) 2 p + d4 (seedMasterCutCovector O w 2) 3 p =
      4 * ∑ i : Axis, ∑ j : Axis, O (axis 1) i * seedMasterSymmGradient w n i j * O (axis 2) j := by
  intro p n
  rw [seedMaster_cutCovector_cross u r O w 2 3 (by decide) hw,
    seedMaster_cutCovector_cross u r O w 3 2 (by decide) hw]
  simp only [flatRicci_stereo_pole, flatRicci_stereoTangent_atPole,
    show (3 : Index) ≠ 2 by decide, ite_true, ite_false, map_smul, PiLp.smul_apply,
    smul_eq_mul, seedMasterSymmGradient, Matrix.of_apply, n]
  rw [Finset.sum_comm (f := fun a b : Axis =>
    (2 * O (axis 2) a) * flatFaceSpherePartial (w b) a (O (axis 0)) * (2 * O (axis 1) b))]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The mixed chart derivatives in the angular equation are the
symmetrized angular derivatives of the lapse gradient and radial shift jet. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterAngularSource
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) {u r : ℝ}, (u,r) ∈ D.patch →
        let a : QuotientPoint := (u,r)
        let p := facePastArealPole u r
        let K := pullMetric (flatRicci_chart D.q O) v.1
        let L (q : Four) := K q 0 1
        let U₁ (q : Four) := K q 0 2
        let U₂ (q : Four) := K q 0 3
        let n := O (axis 0)
        let k := D.k a
        let grad (i : Axis) := flatFaceSpherePartial (fun y => seedRicciLapse D v.1 (a,y)) i
        let m₁ (i : Axis) (y : Space3) := flatRicciCutDerivative (seedSphereShift D v.1 i) (a,y)
        d4 (d4 U₂ 1) 2 p + d4 (d4 U₁ 1) 3 p - 2*d4 (d4 L 2) 3 p =
          4 * ∑ i : Axis, ∑ j : Axis,
            O (axis 1) i * (k * seedMasterSymmGradient grad n i j -
              seedMasterSymmGradient m₁ n i j) * O (axis 2) j := by
  intro D J R A hR hA ξ v hGauge hBondi O u r ha a p K L U₁ U₂ n k grad m₁
  let U (j : Index) (q : Four) := K q 0 j
  let ℓ (y : Space3) := seedRicciLapse D v.1 (a,y)
  let F (q : Four) := ℓ (O (stereo q))
  let m := seedSphereShift D v.1
  let M (i : Axis) := flatRicciCutDerivative (m i)
  have hp : base p = a := (pole_coords u r).1
  have hp' : base p ∈ D.patch := hp.symm ▸ ha
  have hNear : ∀ᶠ q in 𝓝 p, base q ∈ D.patch :=
    ((coordinate 0).prod (coordinate 1)).continuous.continuousAt.preimage_mem_nhds
      (D.chart.1.mem_nhds hp')
  have hUnit (q : Four) : ‖O (stereo q)‖ = 1 := by
    simpa only [LinearIsometryEquiv.norm_map] using stereo_norm q
  have hReg := P.seedSphere_signed_regular hχ hz hR hA hGauge
  have hFields (q : QuotientPoint) (hq : q ∈ D.patch) (y : Space3) (hy : ‖y‖ = 1) :=
    seedSphere_fields_contDiffAt D v.1 (p := (q,y)) hq (hReg q hq y hy 2).1
      (P.seedSphere_V_contDiffAt hχ hz q hq 2)
  have hLine (y : Space3) : ContDiffAt ℝ 2 (fun w : Space3 => (a,w)) y :=
    contDiffAt_const.prodMk contDiffAt_id
  have hℓ (q : Four) : ContDiffAt ℝ 2 ℓ (O (stereo q)) :=
    (hFields a ha _ (hUnit q)).1.comp _ (hLine _)
  have hm (q : Four) (hq : base q ∈ D.patch) (i : Axis) :
      ContDiffAt ℝ 2 (m i) (flatRicciChartCut O q) :=
    (hFields (base q) hq _ (hUnit q)).2.2 i
  have hM (i : Axis) : ContDiffAt ℝ 1 (M i) (flatRicciChartCut O p) :=
    (((hm p hp' i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
  have hM₁ (i : Axis) : ContDiffAt ℝ 1 (m₁ i) (O (stereo p)) := by
    have h := hM i
    rw [show flatRicciChartCut O p = (a,O (stereo p)) by simp only [flatRicciChartCut,hp]] at h
    exact h.comp _ ((hLine _).of_le (by norm_num))
  have hStereo : ContDiffAt ℝ 2 (fun q => O (stereo q)) p :=
    (flatRicci_chartCut_contDiffAt O p).snd
  have hF : ContDiffAt ℝ 2 F p := by
    change ContDiffAt ℝ 2 (ℓ ∘ (fun q => O (stereo q))) p
    exact (hℓ p).comp p hStereo
  obtain ⟨_, hK, _, _, _⟩ := P.signedGreen_seedRicci_chart hχ hz hR hA hGauge hBondi O hp'
  have hL : ContDiffAt ℝ 2 L p := contDiffAt_metric_iff.mp hK 0 1
  have hFix (q : Four) (hq : base q = base p) : L q = -k * F q := by
    have hq' := hq.trans hp
    have h := (seedSphere_chart_fields D v.1 O (show base q ∈ D.patch by rw [hq']; exact ha)).1
    simpa only [L,K,k,F,ℓ,flatRicciChartCut,hq'] using h
  have hLjet := flatRicci_d4d4_cutScale 3 2 (Or.inr rfl) (Or.inl rfl) hL hF (-k) hFix
  have hU (i j : Index) (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3) :
      d4 (d4 (U j) 1) i p = -d4 (seedMasterCutCovector O m₁ j) i p := by
    have hEq : U j =ᶠ[𝓝 p] fun q => -flatRicciCovectorChart O m j q :=
      hNear.mono fun q hq => (seedSphere_chart_fields D v.1 O hq).2.1 j hj
    have hDr : d4 (U j) 1 =ᶠ[𝓝 p] fun q => -flatRicciCovectorChart O M j q := by
      filter_upwards [flatRicci_d4_congr_germ hEq 1,hNear] with q hq hqa
      rw [hq,dneg,flatRicci_d4_chartCovector_radial O
        (fun b => (hm q hqa b).differentiableAt two_ne_zero)]
    have hC := flatRicci_chartCovector_contDiffAt O (by norm_num : (1 : ℕ∞ω) ≤ 2) hM j
    have hW : ContDiffAt ℝ 1 (seedMasterCutCovector O m₁ j) p :=
      flatRicci_fixedCovector_contDiffAt O (by norm_num) hM₁ j
    rw [flatRicci_d4_congr hDr i,dneg,
      flatRicci_d4_angular_congr i hi (hC.differentiableAt one_ne_zero) hW.differentiableAt_one]
    intro q hq
    simp only [seedMasterCutCovector,flatRicciCovectorChart,flatRicciChartCut,hq.trans hp,M,m,m₁]
  have hGrad (i : Axis) : DifferentiableAt ℝ (grad i) (O (stereo p)) := by
    rw [show grad i = (fun y => fderiv ℝ ℓ y (screenAxis y i)) from
      funext fun y => flatFaceSpherePartial_apply_screen ℓ y i]
    have hS : DifferentiableAt ℝ (fun n : Space3 => screenAxis n i) (O (stereo p)) :=
      (differentiableAt_const _).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.smul differentiableAt_id)
    exact (((hℓ p).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply hS
  have hGradRead (j : Index) : seedMasterCutCovector O grad j = d4 F j := by
    funext q
    exact flatRicci_gradient_of_stereo q O ((hℓ q).differentiableAt two_ne_zero) j
  have hGradSymm := seedMaster_symmGradient_atPole u r O grad hGrad
  dsimp only at hGradSymm
  rw [hGradRead 3,hGradRead 2,d4_comm_at hF 3 2] at hGradSymm
  have hShiftSymm := seedMaster_symmGradient_atPole u r O m₁
    (fun i => (hM₁ i).differentiableAt_one)
  dsimp only at hShiftSymm
  change d4 (d4 (U 3) 1) 2 p + d4 (d4 (U 2) 1) 3 p - 2*d4 (d4 L 2) 3 p = _
  rw [hU 2 3 (Or.inl rfl) (Or.inr rfl),hU 3 2 (Or.inr rfl) (Or.inl rfl),hLjet]
  calc
    _ = k * (d4 (d4 F 2) 3 p + d4 (d4 F 2) 3 p) -
        (d4 (seedMasterCutCovector O m₁ 3) 2 p + d4 (seedMasterCutCovector O m₁ 2) 3 p) := by ring
    _ = _ := by
      rw [hGradSymm,hShiftSymm]
      simp only [mul_sub,sub_mul,Finset.sum_sub_distrib]
      have hFactor (i j : Axis) :
          O (axis 1) i * (k * seedMasterSymmGradient grad n i j) * O (axis 2) j =
            k * (O (axis 1) i * seedMasterSymmGradient grad n i j * O (axis 2) j) := by ring
      simp only [hFactor, ← Finset.mul_sum]
      ring

end QG.Scalar.Laboratory
