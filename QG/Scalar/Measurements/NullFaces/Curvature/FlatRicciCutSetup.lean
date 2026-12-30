import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciChartFields

/-! The open cut germs and trace-free radial derivatives of the actual moved metric. -/

noncomputable section

open Filter Metric Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open QG.Canonical.Null (Bondi)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private metricPair_comm_of_symmetric from QG.Scalar.Measurements.Area.Focusing.AreaFocusingShapeVariation

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The moved metric has an open (C^2) germ at every physical point of
the signed vacuum patch. -/
theorem SeedDiamondRawInputs.vacuum_signedGreen_metricOnPatch
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
        ContDiffAt ℝ 3 ξ (radialMap D.q a n)) →
      ∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
        ContDiffAt ℝ 2 v.1 (radialMap D.q a n) ∧ (v.1 (radialMap D.q a n)).IsSymm := by
  intro D J R A hR hA ξ v hξ a ha n hn
  obtain ⟨hq,hSeg⟩ := P.vacuum_patch_ray_segment hχ hz a ha
  have hr := (D.chart.2.2.2 a ha).2.1
  have ht : (radialMap D.q a n).1 ∈ D.slab := by
    change (D.q a).1 ∈ D.slab
    rw [hq]
    exact hSeg a.2 ⟨hr.le,le_rfl⟩
  obtain ⟨hV,hS⟩ := P.vacuum_signedGreen_move_metric_germ hχ hz hR hA ht (hξ a ha n hn)
  exact ⟨hV,hS.self_of_nhds⟩

private theorem flatRicci_cutDerivative_hasDerivAt {f : QuotientPoint × Space3 → ℝ}
    {a : QuotientPoint} {n : Space3} (hf : DifferentiableAt ℝ f (a,n)) :
    HasDerivAt (fun s => f ((a.1,s),n)) (flatRicciCutDerivative f (a,n)) a.2 := by
  have h := ((hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id' a.2)).prodMk
    (hasDerivAt_const a.2 n)
  exact hf.hasFDerivAt.comp_hasDerivAt a.2 h

private def flatRicci_TTlinear (n : Space3) : Mat3 →ₗ[ℝ] Mat3 where
  toFun := TTproject n
  map_add' A B := by
    simp only [TTproject,mul_add,add_mul,trace_add,add_div,add_smul]
    abel
  map_smul' a A := by
    simp only [TTproject,RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,
      smul_sub,smul_smul]
    congr 2
    ring

/-- A fixed trace-free screen projection is preserved by differentiation
along a radial line. -/
theorem flatRicci_cutBlockDerivative_tt {B : QuotientPoint × Space3 → Mat3}
    {a : QuotientPoint} {n : Space3}
    (hB : ∀ i j, DifferentiableAt ℝ (fun p => B p i j) (a,n))
    (hT : ∀ᶠ s in 𝓝 a.2, TTproject n (B ((a.1,s),n)) = B ((a.1,s),n)) :
    let B₁ := Matrix.of fun i j => flatRicciCutDerivative (fun p => B p i j) (a,n)
    TTproject n B₁ = B₁ := by
  intro B₁
  let f (s : ℝ) : Mat3 := B ((a.1,s),n)
  let E : Mat3 ≃L[ℝ] (Axis → Axis → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  have hf : HasDerivAt f B₁ a.2 := by
    have he : HasDerivAt (fun s => E (f s)) (E B₁) a.2 := by
      rw [hasDerivAt_pi]
      intro i
      rw [hasDerivAt_pi]
      exact fun j => flatRicci_cutDerivative_hasDerivAt (hB i j)
    have h := E.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt a.2 he
    change HasDerivAt (fun s => E.symm (E (f s))) (E.symm (E B₁)) a.2 at h
    simpa only [E.symm_apply_apply] using h
  let T := (flatRicci_TTlinear n).toContinuousLinearMap
  have hTT : HasDerivAt (fun s => T (f s)) (T B₁) a.2 :=
    T.hasFDerivAt.comp_hasDerivAt a.2 hf
  change (fun s => T (f s)) =ᶠ[𝓝 a.2] f at hT
  exact (hTT.congr_of_eventuallyEq hT.symm).unique hf

/-- The same radial derivative preserves symmetry of the physical block. -/
theorem flatRicci_cutBlockDerivative_symmetric {B : QuotientPoint × Space3 → Mat3}
    {a : QuotientPoint} {n : Space3}
    (hB : ∀ i j, DifferentiableAt ℝ (fun p => B p i j) (a,n))
    (hS : ∀ᶠ s in 𝓝 a.2, (B ((a.1,s),n))ᵀ = B ((a.1,s),n)) :
    let B₁ := Matrix.of fun i j => flatRicciCutDerivative (fun p => B p i j) (a,n)
    B₁ᵀ = B₁ := by
  intro B₁
  ext i j
  have he : (fun s => B ((a.1,s),n) j i) =ᶠ[𝓝 a.2] fun s => B ((a.1,s),n) i j := by
    filter_upwards [hS] with s hs
    exact congrArg (fun M : Mat3 => M i j) hs
  exact ((flatRicci_cutDerivative_hasDerivAt (hB j i)).congr_of_eventuallyEq he.symm).unique
    (flatRicci_cutDerivative_hasDerivAt (hB i j))

/-- The physical normalized block and its radial derivative are symmetric
and trace-free on the same unit screen. -/
theorem SeedDiamondRawInputs.vacuum_normalizedBlock_radialScreen
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) (v : Metric4) :
    let D := P.realize hχ hz
    Bondi D v →
    (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
      ContDiffAt ℝ 2 v (radialMap D.q a n) ∧ (v (radialMap D.q a n)).IsSymm) →
    ∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 →
      let B := flatRicciNormalizedBlock D v
      let B₁ := Matrix.of fun i j => flatRicciCutDerivative (fun p => B p i j) (a,n)
      (B (a,n))ᵀ = B (a,n) ∧ TTproject n (B (a,n)) = B (a,n) ∧
        B₁ᵀ = B₁ ∧ TTproject n B₁ = B₁ := by
  intro D hBondi hv a ha n hn B B₁
  have hScreen (s : QuotientPoint) (hs : s ∈ D.patch) :
      (B (s,n))ᵀ = B (s,n) ∧ TTproject n (B (s,n)) = B (s,n) := by
    have hSym := (hv s hs n hn).2
    have hT := P.vacuum_bondi_tangentBlock_tt hχ hz v s hs n hn hSym hBondi
    refine ⟨?_,?_⟩
    · ext i j
      simp only [B,flatRicciNormalizedBlock,Matrix.transpose_apply,Matrix.smul_apply,
        QG.Canonical.Null.tangentBlock,Matrix.of_apply]
      congr 1
      exact metricPair_comm_of_symmetric hSym _ _
    · change flatRicci_TTlinear n (_ • _) = _
      rw [map_smul]
      change (s.2^2)⁻¹ • TTproject n (QG.Canonical.Null.tangentBlock D v s n) = _
      rw [hT]
      rfl
  have hAlong : ∀ᶠ s in 𝓝 a.2, (a.1,s) ∈ D.patch :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually (D.chart.1.mem_nhds ha)
  have hB (i j : Axis) : DifferentiableAt ℝ (fun p => B p i j) (a,n) :=
    (flatRicci_normalizedBlock_contDiffAt D v ha (hv a ha n hn).1 i j).differentiableAt two_ne_zero
  exact ⟨(hScreen a ha).1,(hScreen a ha).2,
    flatRicci_cutBlockDerivative_symmetric hB (hAlong.mono fun s hs => (hScreen (a.1,s) hs).1),
    flatRicci_cutBlockDerivative_tt hB (hAlong.mono fun s hs => (hScreen (a.1,s) hs).2)⟩

end QG.Scalar.Laboratory
