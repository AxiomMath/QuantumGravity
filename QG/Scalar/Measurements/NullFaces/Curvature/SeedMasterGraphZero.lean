import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphPhysical
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore
import QG.Scalar.Measurements.NullFaces.Flux.FaceAffine

/-! Zero upper data force all the master germs to vanish inside a common
tilted triangle. The conclusion applies to every signed Green pair. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null
open private faceAffine_image from QG.Scalar.Measurements.NullFaces.Flux.FaceAffine

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b C : ℝ} {χ : Test} {θ : Param} {positive : Bool}

private theorem seedMaster_graphRegular (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D C positive → (positive = false → z = 0 ∧ θ.1 = 0) →
    ∃ t > 0, ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ (V : SeedMasterMove P hχ hz (A-R))
        (H : Harmonics) (j : ModeIndex),
      (∀ r ∈ Ioc 0 P.rim, V.read H j (D.affine r) = V.wave positive H j (0,r)) ∧
      ∀ p ∈ seedMasterGraphTriangle t P.rim, 0 < p.2 → ContDiffAt ℝ 2 (V.wave positive H j) p := by
  intro D hS hv
  obtain ⟨U,I,G,hLow⟩ := P.seedMaster_lowGraph hχ hz hS hv
  refine ⟨G.s,G.slope,?_⟩
  intro J R A hR hA V H j
  by_cases ho : j.type = .odd
  · obtain ⟨hTr,hY,_⟩ := seedMaster_graphOddFields P hχ hz G hR hA V positive H j ho
    exact ⟨hTr,fun p hp => hY p (G.inside hp)⟩
  by_cases hl : j.degree < 2
  · obtain ⟨hTr,hY,_⟩ := hLow hR hA V H j hl
    exact ⟨hTr,fun p hp => hY p (G.inside hp)⟩
  obtain ⟨hTr,hY,_⟩ := seedMaster_graphHighFields P hχ hz G hR hA V positive H
    (le_of_not_gt hl) j.component
  rcases j with ⟨t,l,m,h⟩
  cases t with
  | odd => exact (ho rfl).elim
  | polar => exact ⟨hTr 0,fun p hp => hY 0 p (G.inside hp)⟩
  | scalar => exact ⟨hTr 1,fun p hp => hY 1 p (G.inside hp)⟩

private theorem seedMaster_graphMode_zero {s R a : ℝ} (hR : 0 < R) (ha : 0 ≤ a)
    {Y : QuotientPoint → ℝ}
    (hY : ∀ r ∈ Ioo 0 R, ContinuousAt Y (s*(R-r),r))
    (hInt : IntervalIntegrable (seedMasterGraphDensity s R a Y) volume 0 R)
    (hzero : seedMasterGraphMode s R a Y = 0) :
    ∀ r ∈ Ioo 0 R, Y (s*(R-r),r) = 0 := by
  let f (r : ℝ) := Y (s*(R-r),r)
  have hp : Continuous (fun r : ℝ => (s*(R-r),r)) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).prodMk continuous_id
  have hCont : ContinuousOn f (Ioo 0 R) := fun r hr =>
    ((hY r hr).comp (f := fun r : ℝ => (s*(R-r),r)) hp.continuousAt).continuousWithinAt
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at hInt
  rw [seedMasterGraphMode,intervalIntegral.integral_of_le hR.le] at hzero
  have hEq := (integral_eq_zero_iff_of_nonneg
    (seedMasterGraphDensity_nonneg ha Y) hInt).mp hzero
  have he : f =ᵐ[volume.restrict (Ioo 0 R)] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hEq] with r hr
    have hBound : f r ^ 2 ≤ seedMasterGraphDensity s R a Y r := by
      dsimp only [seedMasterGraphDensity,f]
      exact le_add_of_nonneg_of_le (by positivity)
        (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (by positivity)))
    rw [hr] at hBound
    exact sq_eq_zero_iff.mp (le_antisymm hBound (sq_nonneg _))
  exact fun _ hr => Measure.eqOn_open_of_ae_eq he isOpen_Ioo hCont continuousOn_const hr

private theorem seedMaster_graphGerm {s t R : ℝ} (hs : s ∈ Ioo 0 t)
    {Y : QuotientPoint → ℝ}
    (hY : ∀ u ∈ Ioc 0 t, ∀ r ∈ Ioo 0 R, Y (u*(R-r),r) = 0)
    {r : ℝ} (hr : r ∈ Ioo 0 R) : Y =ᶠ[𝓝 (s*(R-r),r)] 0 := by
  let p := (s*(R-r),r)
  let f (q : QuotientPoint) := q.1 / (R-q.2)
  have h : 0 < R-r := sub_pos.mpr hr.2
  have hf : ContinuousAt f p := continuousAt_fst.div
    (continuousAt_const.sub continuousAt_snd) h.ne'
  have he : f p = s := mul_div_cancel_right₀ s h.ne'
  filter_upwards [hf (isOpen_Ioo.mem_nhds (show f p ∈ Ioo 0 t from he.symm ▸ hs)),
    continuous_snd.continuousAt (isOpen_Ioo.mem_nhds hr)] with q hq hR
  have hqp : (f q*(R-q.2),q.2) = q := Prod.ext (div_mul_cancel₀ q.1
    (sub_ne_zero.mpr hR.2.ne')) rfl
  exact hqp ▸ hY _ (Ioo_subset_Ioc_self hq) q.2 hR

/-- Zero values of all normalized waves on the positive cut suffice for zero
germs of the same waves at every interior point of every shallower graph. -/
theorem seedMaster_graphZero (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D C positive → (positive = false → z = 0 ∧ θ.1 = 0) →
    ∃ t > 0, ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ (V : SeedMasterMove P hχ hz (A-R))
        (H : Harmonics), (∀ j, ∀ r ∈ Ioc 0 P.rim, V.wave positive H j (0,r) = 0) →
      V.read H = 0 ∧ ∀ s ∈ Ioo 0 t, ∀ j, ∀ r ∈ Ioo 0 P.rim,
        V.wave positive H j =ᶠ[𝓝 (s*(P.rim-r),r)] 0 := by
  intro D hS hv
  obtain ⟨U,I,G,hG⟩ := seedMaster_graphPhysical P hχ hz hS hv
  obtain ⟨t,ht,hReg⟩ := seedMaster_graphRegular P hχ hz hS hv
  refine ⟨min G.s t,lt_min G.slope ht,?_⟩
  intro J R A hR hA V H hCut
  have hF : V.read H = 0 := by
    funext j y
    by_cases hy : y ∈ Ioc 0 D.B
    · obtain ⟨r,hr,rfl⟩ : y ∈ D.affine '' Icc 0 D.rim :=
        (faceAffine_image D).symm ▸ Ioc_subset_Icc_self hy
      have hr' : r ∈ Ioc 0 P.rim := by
        refine ⟨hr.1.lt_of_ne ?_,hr.2⟩
        intro h
        exact hy.1.ne (D.ends.1.symm.trans (congrArg D.affine h))
      exact ((hReg hR hA V H j).1 r hr').trans (hCut j r hr')
    · simp [SeedMasterMove.read,seedPhysicalAffineRead,hy,D]
  have hE : energyForm positive D.B (V.read H) = 0 := by
    rw [hF]
    simp [energyForm]
  have hDom : energyDomain positive D.B (V.read H) := by
    refine faceEnergyDomain_of_finite D.regular.2.2.2.2.2.2.1 ?_ ?_ (hE ▸ ENNReal.zero_lt_top)
    · rw [hF]
      exact fun _ => ⟨measurable_const,fun _ _ => rfl⟩
    · rw [hF]
      exact fun _ => contDiffOn_const.absolutelyContinuousOnInterval
  refine ⟨hF,fun s hs j r hr => seedMaster_graphGerm hs ?_ hr⟩
  intro u hu
  obtain ⟨hInt,hNonneg,hSum,_,hBound⟩ := hG hR hA V H hDom u
    ⟨hu.1,hu.2.trans (min_le_left _ _)⟩
  rw [hE,ENNReal.toReal_zero,mul_zero] at hBound
  refine seedMaster_graphMode_zero P.rim_pos (seedMasterAngular_nonneg positive j) ?_ (hInt j)
    (le_antisymm ((hSum.le_tsum j (fun i _ => hNonneg i)).trans hBound) (hNonneg j))
  intro v hv
  have hp : (u*(P.rim-v),v) ∈ seedMasterGraphTriangle t P.rim :=
    seedMasterGraphTriangle_mono (hu.2.trans (min_le_right _ _))
      ⟨Ioo_subset_Icc_self hv,mul_nonneg hu.1.le (sub_nonneg.mpr hv.2.le),le_rfl⟩
  exact ((hReg hR hA V H j).2 _ hp hv.1).continuousAt

end QG.Scalar.Measurements.Stations
