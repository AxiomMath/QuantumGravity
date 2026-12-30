import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackBianchiPole
import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
import QG.Scalar.Fields.Peierls.WaitAffineRegularity
import QG.Scalar.Fields.Slices.ReducedWaveSymmetricFields

/-! The linearized Bianchi identity on the signed areal background. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.Scalar.Fields
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap)
open QG.Scalar.Geometry (fieldEq_pullback_on)
open QG.Scalar.Geometry.Gauge (coordinate jacobian pullMetric ricci_eq_scalarDyad_of_fieldEq)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff scalarDyad)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private base radius stereographicDenominator den_pos sphereFactor stereo stereo_norm
  pole_coords areal_det_unit from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_chart_point from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private seedRicciArealMetric seedRicci_chart_smooth from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart
open private fieldEq_germ from QG.Scalar.Integration.Charts.Proper

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedMaster_arealCoefficients (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ContDiffOn ℝ ∞ (fun a => -D.k a) D.patch ∧
      ContDiffOn ℝ ∞ (fun a => D.k a * (D.V a / a.2)) D.patch := by
  intro D
  have hk : ContDiffOn ℝ ∞ D.k D.patch := contDiffOn_infty.mpr fun n => (D.chart.2.2.1 n).2.1
  have hV : ContDiffOn ℝ ∞ D.V D.patch := P.fields.smooth.2.1.mono
    (fun _ h => ⟨h.1, h.2.1⟩)
  exact ⟨hk.neg, hk.mul (hV.div contDiffOn_snd fun a ha => (D.chart.2.2.2 a ha).2.1.ne')⟩

private theorem seedMaster_arealBackground (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    let W := base ⁻¹' D.patch
    let G := seedRicciArealMetric D
    let Φ := D.φ ∘ base
    (∀ i j, ContDiffOn ℝ ∞ (fun q => G q i j) W) ∧ ContDiffOn ℝ ∞ Φ W ∧
      (∀ q ∈ W, (G q).IsSymm) ∧ (∀ q ∈ W, IsUnit (G q).det) ∧
      ∀ q ∈ W, fieldEq c G Φ q = 0 := by
  intro D W G Φ
  have hBase : ContDiff ℝ ∞ base := ((coordinate 0).prod (coordinate 1)).contDiff
  have hW : IsOpen W := D.chart.1.preimage hBase.continuous
  have hMap : MapsTo base W D.patch := fun _ h => h
  obtain ⟨hK, hE⟩ := seedMaster_arealCoefficients P hχ hz
  have hKC : ContDiffOn ℝ ∞ (fun q => -D.k (base q)) W :=
    hK.comp hBase.contDiffOn hMap
  have hEC : ContDiffOn ℝ ∞ (fun q => -(D.k (base q) * (D.V (base q) / (base q).2))) W :=
    (hE.comp hBase.contDiffOn hMap).neg
  have hDen : ContDiff ℝ ∞ stereographicDenominator := by
    unfold stereographicDenominator
    fun_prop
  have hSphere : ContDiff ℝ ∞ sphereFactor := by
    unfold sphereFactor
    exact contDiff_const.div (hDen.pow 2) (fun q => pow_ne_zero 2 (den_pos q).ne')
  have hRad : ContDiff ℝ ∞ radius := (coordinate 1).contDiff
  have hAngular := ((hRad.pow 2).mul hSphere).contDiffOn (s := W)
  have hg (i j : Index) : ContDiffOn ℝ ∞ (fun q => G q i j) W := by
    fin_cases i <;> fin_cases j <;>
      simp [G, seedRicciArealMetric, facePastArealMetric, contDiffOn_const, hKC, hEC, hAngular]
  have hφ : ContDiffOn ℝ ∞ D.φ D.patch := contDiffOn_infty.mpr fun n => (D.chart.2.2.1 n).2.2
  have hSym (q : Four) : (G q).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hDet (q : Four) (hq : q ∈ W) : IsUnit (G q).det :=
    areal_det_unit (K := fun a => -D.k a) (E := fun a => D.k a * (D.V a / a.2))
      (neg_ne_zero.mpr (D.chart.2.2.2 _ hq).1.ne') (D.chart.2.2.2 _ hq).2.1.ne'
  refine ⟨hg, hφ.comp hBase.contDiffOn hMap, fun q _ => hSym q, hDet, ?_⟩
  let V := Ioo (-τ) τ ×ˢ (univ : Set Space3)
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_univ
  let O := LinearIsometryEquiv.refl ℝ Space3
  let Y := flatRicci_chart D.q O
  have hTarget (q : Four) (hq : q ∈ W) : Y q ∈ V := by
    have hPatch : base q ∈ P.U ×ˢ (P.S ∩ Ioi 0) := hq
    rw [show Y q = radialMap D.q (base q) (O (stereo q)) from flatRicci_chart_point ..]
    exact ⟨P.date (base q) ⟨hPatch.1, hPatch.2.1⟩, mem_univ _⟩
  obtain ⟨_, _, _, _, hPhysicalG, hPhysicalΦ, _, _, _, hPhysicalEq⟩ :=
    seedRaw_regularFields (e := e) hχ hz (J := Ioo (-τ) τ) P.regular
  have hSmoothY : ContDiffOn ℝ 3 Y W := by
    intro q hq
    exact (seedRicci_chart_smooth O ((D.chart.2.2.1 3).1.contDiffAt
      (D.chart.1.mem_nhds hq))).contDiffWithinAt
  have hPhysicalMetric : ContDiffOn ℝ 2 D.g V := by
    intro q hq
    apply ContDiffAt.contDiffWithinAt
    exact contDiffAt_metric_iff.mpr fun i j =>
      ((hPhysicalG i j).of_le (by simp)).contDiffAt (hV.mem_nhds hq)
  intro q hq
  have hNear := hW.mem_nhds hq
  have hGerm : pullMetric Y D.g =ᶠ[𝓝 q] G :=
    mem_of_superset hNear fun _ hp => P.seedRicci_chart_metric hχ hz O hp
  have hΦGerm : D.field ∘ Y =ᶠ[𝓝 q] Φ := by
    filter_upwards [hNear] with p hp
    change D.field (Y p) = D.φ (base p)
    rw [show Y p = radialMap D.q (base p) (O (stereo p)) from flatRicci_chart_point ..]
    exact ((D.chart.2.2.2 _ hp).2.2.2.2 _ (by simpa using stereo_norm p)).1
  have hFact : (jacobian Y q).det * (D.g (Y q)).det * (jacobian Y q).det ≠ 0 := by
    have hPullDet : (pullMetric Y D.g q).det ≠ 0 := hGerm.eq_of_nhds.symm ▸ (hDet q hq).ne_zero
    simpa only [pullMetric, Matrix.det_mul, Matrix.det_transpose] using hPullDet
  have hJac : IsUnit (jacobian Y q).det := isUnit_iff_ne_zero.mpr fun h => hFact (by simp [h])
  have hPhysicalDet : IsUnit (D.g (Y q)).det := isUnit_iff_ne_zero.mpr fun h => hFact (by simp [h])
  have hPullEq := fieldEq_pullback_on hW hV hq (hTarget q hq) hSmoothY hPhysicalMetric
    (hPhysicalΦ.of_le (by simp)) (fun p hp => (hPhysicalEq p hp).1.eq) hJac hPhysicalDet
    (hPhysicalEq (Y q) (hTarget q hq)).2
  exact (fieldEq_germ c hGerm hΦGerm).symm.trans hPullEq

/-- Both the symmetry and the contracted Bianchi identity for a smooth
variation of the signed areal background, on the open chart. -/
theorem SeedDiamondRawInputs.seedMaster_backBianchi (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z)
    {S : Set Four} (hS : IsOpen S) {p : Four} (hp : p ∈ S)
    (ha : base p ∈ (P.realize hχ hz).patch)
    {m : Metric4} {ψ : Function4}
    (hm : ContDiffOn ℝ ∞ m S) (hψ : ContDiffOn ℝ ∞ ψ S)
    (hms : ∀ q ∈ S, (m q).IsSymm) :
    let D := P.realize hχ hz
    let G := seedRicciArealMetric D
    let Φ := D.φ ∘ base
    let T : Metric4 := fun q => Matrix.of (metricScalarRicciVariation c.gamma G m Φ ψ q)
    (∀ᶠ q in 𝓝 p, (T q).IsSymm) ∧ ∀ k, tensorTraceDivergence G T p k =
      -c.gamma / 2 * scalarWaveVariation G m Φ ψ p * d4 Φ k p := by
  intro D G Φ T
  let W := base ⁻¹' D.patch ∩ S
  have hBase : Continuous base := ((coordinate 0).prod (coordinate 1)).continuous
  have hW : IsOpen W := (D.chart.1.preimage hBase).inter hS
  have hpW : p ∈ W := ⟨ha, hp⟩
  obtain ⟨hg, hφ, hgs, hgu, hEq⟩ := seedMaster_arealBackground P hχ hz
  have hmAt (q : Four) (hq : q ∈ W) (i j : Index) :
      ContDiffAt ℝ ∞ (fun y => m y i j) q :=
    contDiffAt_metric_iff.mp (hm.contDiffAt (hS.mem_nhds hq.2)) i j
  have hDefect (q : Four) (hq : q ∈ W) : ricciScalarDefect c.gamma G Φ q = 0 := by
    obtain ⟨hR, _⟩ := ricci_eq_scalarDyad_of_fieldEq (hgu q hq.1) (hgs q hq.1) (hEq q hq.1)
    change ricci G q = (c.gamma / 2) • scalarDyad Φ q at hR
    ext i j
    simp [ricciScalarDefect, hR, scalarDyad, smul_eq_mul]
  have hBox : box G Φ p = 0 := congrArg Prod.snd (hEq p ha)
  refine ⟨?_, fun k => ?_⟩
  · filter_upwards [hW.mem_nhds hpW] with q hq
    have hNear := hW.mem_nhds hq
    apply Matrix.IsSymm.ext
    intro i j
    exact metricScalarRicciVariation_symm
      (fun i j => (((hg i j).mono inter_subset_left).contDiffAt hNear).of_le (by simp))
      (fun i j => (hmAt q hq i j).of_le (by simp))
      (mem_of_superset hNear fun y hy => hgs y hy.1)
      (mem_of_superset hNear fun y hy => hms y hy.2)
      (hgu q hq.1) (((hφ.mono inter_subset_left).contDiffAt hNear).differentiableAt (by simp))
      ((hψ.contDiffAt (hS.mem_nhds hq.2)).differentiableAt (by simp)) c.gamma j i
  · exact linearized_bianchi_of_open_metric hW (fun i j => (hg i j).mono inter_subset_left)
      (fun i j q hq => (hmAt q hq i j).contDiffWithinAt)
      (fun q hq => hgs q hq.1) (fun q hq => hms q hq.2) (fun q hq => hgu q hq.1)
      (hφ.mono inter_subset_left) (hψ.mono inter_subset_right) hpW c.gamma hDefect hBox k

/-- The scalar wave equation and the spatial Einstein equations eliminate
the time-radial Einstein residual at the signed areal pole. -/
theorem SeedDiamondRawInputs.seedMaster_backBianchi_radial (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {a : QuotientPoint}
    (ha : a ∈ (P.realize hχ hz).patch)
    {S : Set Four} (hS : IsOpen S) (hp : facePastArealPole a.1 a.2 ∈ S)
    {m : Metric4} {ψ : Function4}
    (hm : ContDiffOn ℝ ∞ m S) (hψ : ContDiffOn ℝ ∞ ψ S)
    (hms : ∀ q ∈ S, (m q).IsSymm) :
    let D := P.realize hχ hz
    let G := seedRicciArealMetric D
    let Φ := D.φ ∘ base
    let p := facePastArealPole a.1 a.2
    let T : Metric4 := fun q => Matrix.of (metricScalarRicciVariation c.gamma G m Φ ψ q)
    scalarWaveVariation G m Φ ψ p = 0 →
    (∀ᶠ q in 𝓝 p, ∀ i j : Index, i ≠ 0 → j ≠ 0 → T q i j = 0) →
    T p 0 1 = 0 := by
  intro D G Φ p T hWave hZero
  have hBase : base p = a := (pole_coords a.1 a.2).1
  obtain ⟨hSym, hDiv⟩ := P.seedMaster_backBianchi hχ hz hS hp (hBase.symm ▸ ha) hm hψ hms
  obtain ⟨hK, hE⟩ := seedMaster_arealCoefficients P hχ hz
  have hNear := D.chart.1.mem_nhds ha
  have hr : a.2 ≠ 0 := (D.chart.2.2.2 a ha).2.1.ne'
  have hk : -D.k a ≠ 0 := neg_ne_zero.mpr (D.chart.2.2.2 a ha).1.ne'
  have hRad := hDiv 1
  change tensorTraceDivergence G T p 1 = -c.gamma / 2 * scalarWaveVariation G m Φ ψ p *
    d4 Φ 1 p at hRad
  rw [hWave, mul_zero, zero_mul] at hRad
  exact seedMaster_backBianchi_mixedZero_of_chart hr hk
    ((hK.contDiffAt hNear).of_le (by simp)) ((hE.contDiffAt hNear).of_le (by simp)) hSym hZero hRad

end QG.Scalar.Laboratory
