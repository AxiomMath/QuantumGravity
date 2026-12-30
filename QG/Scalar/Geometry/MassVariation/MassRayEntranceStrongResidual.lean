import QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields
import QG.Scalar.Geometry.MassVariation.MassRayAffineValueJets
import QG.Scalar.Geometry.MassVariation.MassRayStrongPhysicalLoad

/-! The strong nonlinear residual at the actual selected radial entrance.
Its weak pairing is the canonical first variation on the physical comparison set. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace Topology BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Approximation

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open private strongRayValue_eq auxValueSlot freeMetricValues_jets word_sum auxValueMap_sum from
  QG.Scalar.Geometry.MassVariation.MassRayAffineValueJets
open private freeMetricValues flatMetricValues values_affine from
  QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates
open private spatialDifferentialWord_add spatialDifferentialWord_const_smul spatialDirection_const
  spatialDifferentialWord_zero from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private spatialDifferentialWord_clm norm_le_lpNorm_top_of_continuous from
  QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit

@[reducible] private local instance entranceResidualWeakNormed : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)
@[reducible] private local instance entranceResidualWeakInner : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

private theorem continuationCentreValue_memLp_six {P : ScalarModel.BH.Shape} {δ J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} (A : Canonical.BH.Continuation g J) (t : ℝ)
    (l : List Axis) (hl : 0 < l.length) :
    MemLp (spatialDifferentialWord (fun x => (baseDensityValues units (A.y t) (A.a t) x).coords) l)
      6 volume := by
  obtain ⟨_,hy,_,_,_,hstat,_⟩ := A.lift t
  let C (_ : Space3) := flatMetricValues
  let B := freeMetricValues (A.y t)
  let T (q : AuxiliarySlot) := auxValueSlot q ∘ auxiliarySlot (A.a t) q
  have hEq : (fun x => (baseDensityValues units (A.y t) (A.a t) x).coords) =
      C + B + ∑ q, T q := by
    funext x
    have h := values_affine hy hy (fun _ => A.a t) 0 x
    dsimp only at h
    rw [zero_smul, add_zero, zero_smul, add_zero, auxValueMap_sum] at h
    simpa only [C,B,T,Pi.add_apply,Finset.sum_apply,Function.comp_apply] using h
  have hs (q : AuxiliarySlot) (m : ℕ) : ContDiff ℝ m (auxiliarySlot (A.a t) q) :=
    (hstat.regular _ (auxiliarySlot_mem (A.a t) q)).1 m
  have hTs (q : AuxiliarySlot) (m : ℕ) : ContDiff ℝ m (T q) :=
    (auxValueSlot q).contDiff.comp (hs q m)
  obtain ⟨hB,hB₆⟩ := freeMetricValues_jets hy
  have hCs (n : ℕ) : ContDiff ℝ n C := contDiff_const
  have hBs (n : ℕ) : ContDiff ℝ n B := hB.smooth n
  have hsum (n : ℕ) : ContDiff ℝ n (∑ q, T q) := by
    rw [show (∑ q, T q) = (fun x => ∑ q, T q x) by funext x; rw [Finset.sum_apply]]
    exact ContDiff.sum fun q _ => hTs q n
  rw [hEq, spatialDifferentialWord_add (f := C+B) (g := ∑ q, T q)
    (fun n => (hCs n).add (hBs n)) hsum, spatialDifferentialWord_add hCs hBs,
    word_sum _ (fun q _ => hTs q)]
  have hC : spatialDifferentialWord C l = 0 := by
    rcases l.eq_nil_or_concat' with rfl | ⟨l,i,rfl⟩
    · simp at hl
    · simp only [C, spatialDifferentialWord, List.foldr_append, List.foldr_cons, List.foldr_nil]
      change spatialDifferentialWord (spatialDirection i C) l = 0
      rw [show spatialDirection i C = 0 from spatialDirection_const i _, spatialDifferentialWord_zero]
  rw [hC, zero_add]
  refine (hB₆ l hl).add ?_
  rw [show (∑ q, spatialDifferentialWord (T q) l) =
      (fun x => ∑ q, spatialDifferentialWord (T q) l x) by
    funext x
    rw [Finset.sum_apply]]
  refine memLp_finsetSum Finset.univ fun q _ => ?_
  rw [show T q = auxValueSlot q ∘ auxiliarySlot (A.a t) q from rfl,
    spatialDifferentialWord_clm _ (hs q)]
  apply (auxValueSlot q).comp_memLp'
  have h₂ (b : List Axis) (hb : 0 < b.length) :=
    continuation_centre_auxiliary_spatialDerivative_memLp_two A t q b hb
  exact (sobolev_l6_of_memLp (spatialDifferentialWord_smooth (hs q) l 1)
    (fun i => h₂ (i :: l) (by simp)) (Or.inl (h₂ l hl))).1

/-- The exact affine strong parameters give a uniform spatial bound on
the change of the metric, lapse and shift value coordinates. -/
theorem strongRayValue_sub_le {y w : Amp} (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    (a : Aux) :
    ∃ C ≥ (0 : ℝ), ∀ z : StrongRayParameter, ∀ x,
      ‖(baseDensityValues units (y + z.1 • w) (strongRayAuxiliary a z) x).coords -
        (baseDensityValues units y a x).coords‖ ≤ C * ‖z‖ := by
  let V₀ (x : Space3) := (baseDensityValues units y a x).coords
  let V (z : StrongRayParameter) (x : Space3) :=
    (baseDensityValues units (y + z.1 • w) (strongRayAuxiliary a z) x).coords
  have hB := (freeMetricValues_jets hw).1
  let B := lpNorm (freeMetricValues w) ∞ volume
  have hBnorm (x : Space3) : ‖freeMetricValues w x‖ ≤ B :=
    norm_le_lpNorm_top_of_continuous (hB.smooth 0).continuous (hB.memLp []) x
  let W (q : AuxiliarySlot) : StrongRayParameter →L[ℝ] BoundedField :=
    dirichletValue 4 ∘L ContinuousLinearMap.proj q ∘L
      ContinuousLinearMap.snd ℝ ℝ (AuxiliarySlot → ScalarCompletion 6)
  let C := B + ∑ q, ‖auxValueSlot q‖ * ‖W q‖
  have hC : 0 ≤ C := add_nonneg (norm_nonneg _ |>.trans (hBnorm 0))
    (Finset.sum_nonneg fun q _ => mul_nonneg (norm_nonneg (auxValueSlot q)) (norm_nonneg (W q)))
  have hdiff (z : StrongRayParameter) (x : Space3) :
      ‖V z x - V₀ x‖ ≤ C * ‖z‖ := by
    have hv := congrFun (strongRayValue_eq hy hw a z) x
    simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_apply,Function.comp_apply] at hv
    have hW (q : AuxiliarySlot) :
        auxiliarySlot (nativeAuxiliaryIncrement z.2) q x = W q z x := by
      rw [nativeAuxiliaryIncrement_slot]
      rfl
    rw [show V z x = V₀ x + z.1 • freeMetricValues w x +
      ∑ q, auxValueSlot q (W q z x) by simpa only [hW] using hv]
    have hcancel : V₀ x + z.1 • freeMetricValues w x + ∑ q, auxValueSlot q (W q z x) - V₀ x =
        z.1 • freeMetricValues w x + ∑ q, auxValueSlot q (W q z x) := by abel
    rw [hcancel]
    refine (norm_add_le _ _).trans ?_
    change ‖z.1 • freeMetricValues w x‖ + ‖∑ q, auxValueSlot q (W q z x)‖ ≤
      (B + ∑ q, ‖auxValueSlot q‖ * ‖W q‖) * ‖z‖
    rw [norm_smul, add_mul, Finset.sum_mul]
    apply add_le_add
    · calc
        ‖z.1‖ * ‖freeMetricValues w x‖ ≤ ‖z‖ * B :=
          mul_le_mul (norm_fst_le z) (hBnorm x) (norm_nonneg _) (norm_nonneg _)
        _ = _ := mul_comm _ _
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      have hW' : ‖W q z x‖ ≤ ‖W q‖ * ‖z‖ :=
        (BoundedContinuousFunction.norm_coe_le_norm _ _).trans ((W q).le_opNorm z)
      simpa only [mul_assoc] using ((auxValueSlot q).le_opNorm (W q z x)).trans
        (mul_le_mul_of_nonneg_left hW' (norm_nonneg _))
  exact ⟨C,hC,hdiff⟩

/-- One open order-six ball at a fixed actual entrance stays in a bounded
positive determinant interval for all spatial points and all increments. -/
theorem continuationStrongRay_det_range {P : ScalarModel.BH.Shape} {δ J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} (A : Canonical.BH.Continuation g J) (t : ℝ)
    (w : Amp) (hw : SmoothEnergy w) :
    ∃ r > (0 : ℝ), ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
      ∀ z : StrongRayParameter, ‖z‖ < r → ∀ x, let D :=
        (baseDensityValues units (A.y t + z.1 • w) (strongRayAuxiliary (A.a t) z) x).metric.det
        m ≤ D ∧ D ≤ M := by
  obtain ⟨R, m, hm, hmargin⟩ := continuation_centre_value_margin A t
  let V₀ (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
  let V (z : StrongRayParameter) (x : Space3) :=
    (baseDensityValues units (A.y t + z.1 • w) (strongRayAuxiliary (A.a t) z) x).coords
  let det (v : ValueCoordinates) := (DensityValues.ofCoords v).metric.det
  let K := Metric.closedBall (0 : ValueCoordinates) (R+1)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨e, he, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous valueCoord_det_continuous.continuousOn) (m/2) (half_pos hm)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn valueCoord_det_continuous.continuousOn
  obtain ⟨C,hC,hdiff⟩ := strongRayValue_sub_le (A.lift t).2.1 hw (A.a t)
  let r := min 1 e / (C+1)
  have hr : 0 < r := div_pos (lt_min zero_lt_one he) (by positivity)
  refine ⟨r,hr,m/2,max (m/2) M,half_pos hm,le_max_left _ _,fun z hz x => ?_⟩
  have h₀ : V₀ x ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hmargin x).1.trans (le_add_of_nonneg_right zero_le_one)
  have hsmall : C * ‖z‖ < min 1 e := by
    calc
      C * ‖z‖ ≤ (C+1) * ‖z‖ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < min 1 e := by
        rw [mul_comm]
        exact (lt_div_iff₀ (show 0 < C+1 by positivity)).mp hz
  have h₁ : V z x ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖V z x‖ = ‖V₀ x + (V z x - V₀ x)‖ := by congr 1; abel
      _ ≤ R + 1 := (norm_add_le _ _).trans (add_le_add (hmargin x).1
        ((hdiff z x).trans (hsmall.le.trans (min_le_left _ _))))
  have hnear := hunif (V z x) h₁ (V₀ x) h₀ (by
    rw [dist_eq_norm]
    exact (hdiff z x).trans_lt (hsmall.trans_le (min_le_right _ _)))
  change m/2 ≤ det (V z x) ∧ det (V z x) ≤ max (m/2) M
  have hfloor : m ≤ det (V₀ x) := (hmargin x).2
  change dist (det (V z x)) (det (V₀ x)) < m/2 at hnear
  rw [Real.dist_eq] at hnear
  have hupper : |det (V z x)| ≤ M := by simpa only [det, Real.norm_eq_abs] using hM _ h₁
  exact ⟨by linarith [(abs_lt.mp hnear).1],
    (le_abs_self _).trans (hupper.trans (le_max_right _ _))⟩

/-- The actual entrance has a Cⁿ strong canonical residual on a common
ball. Compact weak tests identify it on the entire Schwartz comparison
set, and it vanishes at the stationary entrance. -/
theorem continuationCentre_strongResidual
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) (n : ℕ) :
    ∃ r > (0 : ℝ), ∃ F : StrongRayParameter → (AuxiliarySlot → ScalarCompletion 6),
      ContDiffOn ℝ n F (Metric.ball 0 r) ∧ F 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : StrongRayParameter) r, z ∈ SchwartzAuxiliaryParameters →
        ∀ v : TestAux, compactAux v →
          ⟪strongAuxiliaryForget (F z), includeWeakAux v⟫_ℝ =
            weakVariation units (A.y t + z.1 • w) (strongRayAuxiliary (A.a t) z) (testAux v)) := by
  obtain ⟨_,hy,_,_,_,hstat,_⟩ := A.lift t
  obtain ⟨r,hr,m,M,hm,hM,hdet⟩ := continuationStrongRay_det_range A t w hw
  let U := Metric.ball (0 : StrongRayParameter) r
  let S := U ∩ SchwartzAuxiliaryParameters
  have hS : S ⊆ SchwartzAuxiliaryParameters := inter_subset_right
  obtain ⟨hV,hTop,h₆⟩ := strongRayValue_jets hy hw (A.a t)
    (continuation_centre_value_spatialJetMemLp A t) (continuationCentreValue_memLp_six A t)
    (U := U) hS n
  have hs (q : AuxiliarySlot) (m : ℕ) : ContDiff ℝ m (auxiliarySlot (A.a t) q) :=
    (hstat.regular _ (auxiliarySlot_mem (A.a t) q)).1 m
  have hA (q : AuxiliarySlot) (i : Axis) : SpatialJetMemLp 2 (partialD (auxiliarySlot (A.a t) q) i) := by
    refine ⟨fun n => partialD_smooth (hs q (n+1)) i, fun l => ?_⟩
    simpa only [spatialDifferentialWord_real, spatialDerivative, List.foldr_append, List.foldr_cons,
      List.foldr_nil] using
      continuation_centre_auxiliary_spatialDerivative_memLp_two A t q (l ++ [i]) (by simp)
  obtain ⟨hR,hRmem⟩ := strongRayRate_jets hy hw (A.a t) hs hA (U := U) hS n
  obtain ⟨F,hF,hpair,hzero⟩ := canonicalStrongResidual_of_value_coordinates
    units (fun z : StrongRayParameter => A.y t + z.1 • w) (strongRayAuxiliary (A.a t)) hm hM
    (fun z hz x => hdet z (by simpa only [U, Metric.mem_ball, dist_zero_right] using hz.1) x)
    hV hTop h₆ hR (fun z hz i => (hRmem z hz i).1) (fun z hz i => (hRmem z hz i).2)
  have hz : (0 : StrongRayParameter) ∈ S := ⟨Metric.mem_ball_self hr,
    ⟨fun _ => 0, fun q => by rw [map_zero]; rfl⟩⟩
  have ha0 : strongRayAuxiliary (A.a t) 0 = A.a t := by
    rw [strongRayAuxiliary]
    have h : nativeAuxiliaryIncrement 0 = 0 := by
      simp [nativeAuxiliaryIncrement]
      rfl
    rw [show (0 : StrongRayParameter).2 = 0 from rfl, h, add_zero]
  refine ⟨r,hr,F,hF,hzero 0 hz ?_ ?_,fun z hz hsz => hpair z ⟨hz,hsz⟩⟩
  · simpa only [ha0, Prod.fst_zero, zero_smul, add_zero] using hstat
  · simpa only [Prod.fst_zero, zero_smul, add_zero] using hy

end QG.Scalar.Geometry.Dirichlet
