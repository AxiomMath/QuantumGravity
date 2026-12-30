import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickWeightedPairs

/-! Bounded radial multipliers on the physical real white space. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped ComplexConjugate InnerProductSpace
open QG.Scalar.Evaporation.TerminalContractedShell QG.Scalar.Evaporation.TerminalMarkedProjection

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

private theorem momentumWeight_real (w : Space3 → ℝ) (hm : Measurable w)
    (he : ∀ p, w (-p) = w p) {D : ℝ} (hD : 0 ≤ D) (hb : ∀ p, |w p| ≤ D) (x : realFrameSpace) :
    RealSection (weightAmp w (frameRep x)) := by
  have hx := frameRep_real x
  refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
  · refine ((hx.1.1 a).const_mul (D : ℂ)).norm.mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.mul
        (hx.1.1 a).aestronglyMeasurable
    · simp only [weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hD]
      exact mul_le_mul_of_nonneg_right (hb p) (by positivity)
  · filter_upwards [hx.1.2] with p hp
    exact screen_smul (w p : ℂ) hp
  · filter_upwards [hx.2] with p hp
    funext a
    simp only [realMate, weightAmp, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, he]
    rw [show conj (frameRep x (-p) a) = frameRep x p a from congrFun hp a]

private def momentumWeightValue (w : Space3 → ℝ) (hm : Measurable w)
    (he : ∀ p, w (-p) = w p) {D : ℝ} (hD : 0 ≤ D) (hb : ∀ p, |w p| ≤ D)
    (x : realFrameSpace) : realFrameSpace :=
  realFrameOfAmp _ (momentumWeight_real w hm he hD hb x)

private theorem momentumWeightValue_rep (w : Space3 → ℝ) (hm : Measurable w)
    (he : ∀ p, w (-p) = w p) {D : ℝ} (hD : 0 ≤ D) (hb : ∀ p, |w p| ≤ D)
    (x : realFrameSpace) :
    frameRep (momentumWeightValue w hm he hD hb x) =ᵐ[volume] weightAmp w (frameRep x) :=
  realFrameOfAmp_rep _ (momentumWeight_real w hm he hD hb x)

/-- Every bounded measurable even real multiplier preserves the spin
screen and the real section on the original one-body space. -/
def whiteWickMomentumWeight (w : Space3 → ℝ) (hm : Measurable w)
    (he : ∀ p, w (-p) = w p) {D : ℝ} (hD : 0 ≤ D) (hb : ∀ p, |w p| ≤ D) :
    realFrameSpace →L[ℝ] realFrameSpace := by
  let F := momentumWeightValue w hm he hD hb
  have hRep := momentumWeightValue_rep w hm he hD hb
  let L : realFrameSpace →ₗ[ℝ] realFrameSpace :=
    { toFun := F
      map_add' := fun x y => by
        apply Subtype.ext
        apply frameRep_ext
        filter_upwards [hRep (x + y), hRep x, hRep y, frameRep_add x y, frameRep_add (F x) (F y)]
          with p hxy hx hy hAdd hAddF
        change frameRep (F (x + y)) p = frameRep ((F x : RealFrameAmbient) + F y) p
        rw [hxy, hAddF]
        change frameRep (F x) p = _ at hx
        change frameRep (F y) p = _ at hy
        have hL := congrArg (fun a : Fibre => (w p : ℂ) • a) hAdd
        exact hL.trans ((smul_add _ _ _).trans (congrArg₂ (· + ·) hx.symm hy.symm))
      map_smul' := fun t x => by
        apply Subtype.ext
        apply frameRep_ext
        filter_upwards [hRep (t • x), hRep x, frameRep_real_smul t x, frameRep_real_smul t (F x)]
          with p htx hx hSmul hSmulF
        change frameRep (F (t • x)) p = frameRep (t • F x : realFrameSpace) p
        rw [htx, hSmulF]
        change frameRep (F x) p = _ at hx
        have hL := congrArg (fun a : Fibre => (w p : ℂ) • a) hSmul
        exact hL.trans ((smul_comm (w p : ℂ) t (frameRep x p)).trans (congrArg (t • ·) hx.symm)) }
  refine L.mkContinuous D fun x => ?_
  change ‖(F x : RealFrameAmbient)‖ ≤ D * ‖(x : RealFrameAmbient)‖
  rw [← Real.norm_of_nonneg hD, ← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hRep x, Lp.coeFn_smul D (x : RealFrameAmbient)] with p hp hDx
  have hValue : (F x : RealFrameAmbient) p = (w p : ℂ) • (x : RealFrameAmbient) p := by
    apply PiLp.ext
    exact congrFun hp
  rw [hValue, show (D • (x : RealFrameAmbient)) p = D • (x : RealFrameAmbient) p from hDx]
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hD]
  exact mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _)

theorem whiteWickMomentumWeight_rep (w : Space3 → ℝ) (hm : Measurable w)
    (he : ∀ p, w (-p) = w p) {D : ℝ} (hD : 0 ≤ D) (hb : ∀ p, |w p| ≤ D) (x : realFrameSpace) :
    frameRep (whiteWickMomentumWeight w hm he hD hb x) =ᵐ[volume] weightAmp w (frameRep x) :=
  momentumWeightValue_rep w hm he hD hb x

theorem whiteWickMomentumWeight_adjoint_rep (w : Space3 → ℝ) (hm : Measurable w)
    (he : ∀ p, w (-p) = w p) {D : ℝ} (hD : 0 ≤ D) (hb : ∀ p, |w p| ≤ D) (x : realFrameSpace) :
    frameRep ((whiteWickMomentumWeight w hm he hD hb).adjoint x) =ᵐ[volume] weightAmp w (frameRep x) := by
  let W := whiteWickMomentumWeight w hm he hD hb
  have hSymm : W.toLinearMap.IsSymmetric := by
    intro x y
    rw [realFrame_inner_rep, realFrame_inner_rep]
    congr 1
    unfold pairAmp
    apply integral_congr_ae
    filter_upwards [whiteWickMomentumWeight_rep w hm he hD hb x,
      whiteWickMomentumWeight_rep w hm he hD hb y] with p hx hy
    apply Finset.sum_congr rfl
    intro a _
    change conj (frameRep (W x) p a) * frameRep y p a = conj (frameRep x p a) * frameRep (W y) p a
    change frameRep (W x) p = _ at hx
    change frameRep (W y) p = _ at hy
    rw [hx, hy]
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
    ring
  rw [show W.adjoint = W from hSymm.clm_adjoint_eq]
  exact whiteWickMomentumWeight_rep w hm he hD hb x

/-- Truncate exactly the (j)-th positive physical momentum weight. -/
def whiteWickTruncatedWeight (j : ℕ) {D : ℝ} (hD : 1 ≤ D) : realFrameSpace →L[ℝ] realFrameSpace :=
  whiteWickMomentumWeight (fun p => min D ((1 + ‖p‖)^j))
    ((continuous_const.min ((continuous_const.add continuous_norm).pow j)).measurable)
    (fun p => by rw [norm_neg]) (zero_le_one.trans hD) (fun p => by
      rw [abs_of_nonneg (le_min (zero_le_one.trans hD) (by positivity))]
      exact min_le_left ..)

theorem whiteWickTruncatedWeight_adjoint_rep (j : ℕ) {D : ℝ} (hD : 1 ≤ D) (x : realFrameSpace) :
    frameRep ((whiteWickTruncatedWeight j hD).adjoint x) =ᵐ[volume]
      weightAmp (fun p => min D ((1 + ‖p‖)^j)) (frameRep x) :=
  whiteWickMomentumWeight_adjoint_rep _ _ _ _ _ x

private theorem truncatedWeight_mul_memLp (j k : ℕ) {D E : ℝ} (hD : 1 ≤ D) (hE : 1 ≤ E)
    {F : Plane → ℂ} (hF : MemLp F 2 whiteWickPlaneVolume) :
    MemLp (fun q => (min D ((1 + ‖q.1‖)^j) : ℝ) * (min E ((1 + ‖q.2‖)^k) : ℝ) * F q)
      2 whiteWickPlaneVolume := by
  let w (q : Plane) := min D ((1 + ‖q.1‖)^j) * min E ((1 + ‖q.2‖)^k)
  have hw : Continuous w := by unfold w; fun_prop
  have h₁ := zero_le_one.trans hD
  have h₂ := zero_le_one.trans hE
  suffices h : MemLp (fun q => (w q : ℂ) * F q) 2 whiteWickPlaneVolume by
    simpa only [w, Complex.ofReal_mul] using h
  refine (hF.const_mul ((D * E : ℝ) : ℂ)).norm.mono'
    ((Complex.continuous_ofReal.comp hw).aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
  apply ae_of_all
  intro q
  have hw₀ : 0 ≤ w q := mul_nonneg (le_min h₁ (by positivity)) (le_min h₂ (by positivity))
  have hwUpper : w q ≤ D * E := mul_le_mul (min_le_left ..) (min_le_left ..) (le_min h₂ (by positivity)) h₁
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw₀,
    abs_of_nonneg h₁, abs_of_nonneg h₂]
  exact mul_le_mul_of_nonneg_right hwUpper (norm_nonneg _)

private theorem truncatedWeight_le_max (j : ℕ) (D : ℝ) (p : Space3) :
    min D ((1 + ‖p‖)^j) ≤ 2^j * (max 1 ‖p‖)^j := by
  rw [← mul_pow]
  have hp : 1 + ‖p‖ ≤ 2 * max 1 ‖p‖ := by linarith [le_max_left 1 ‖p‖, le_max_right 1 ‖p‖]
  exact (min_le_right ..).trans (pow_le_pow_left₀ (by positivity) hp _)

/-- The existing Cartesian output weights dominate the exact positive
physical momentum weights, uniformly in both truncation levels. -/
theorem whiteWickPhysicalPair_truncated_sub_sq_le (b : WhiteBasis) (j k : ℕ)
    {D E : ℝ} (hD : 1 ≤ D) (hE : 1 ≤ E) {F G : SpinPair → Plane → ℂ}
    (hF : ∀ i, MemLp (F i) 2 whiteWickPlaneVolume) (hG : ∀ i, MemLp (G i) 2 whiteWickPlaneVolume)
    (hI : ∀ i, Integrable (fun q => ((max 1 ‖q.1‖)^j * (max 1 ‖q.2‖)^k)^2 *
      ‖F i q - G i q‖^2) whiteWickPlaneVolume) :
    ‖map2 (whiteWickTruncatedWeight j hD) (whiteWickTruncatedWeight k hE)
      (physicalKernel b (packKernel F) - physicalKernel b (packKernel G))‖ ^ 2 ≤
      (2^j * 2^k)^2 * ∑ i, ∫ q, ((max 1 ‖q.1‖)^j * (max 1 ‖q.2‖)^k)^2 *
        ‖F i q - G i q‖^2 ∂whiteWickPlaneVolume := by
  let w (p : Space3) := min D ((1 + ‖p‖)^j)
  let v (p : Space3) := min E ((1 + ‖p‖)^k)
  have h₁ (p : Space3) : 0 ≤ w p := le_min (zero_le_one.trans hD) (by positivity)
  have h₂ (p : Space3) : 0 ≤ v p := le_min (zero_le_one.trans hE) (by positivity)
  have h := whiteWickPhysicalPair_weighted_sub_sq_le b (whiteWickTruncatedWeight j hD)
    (whiteWickTruncatedWeight k hE) w v (whiteWickTruncatedWeight_adjoint_rep j hD)
    (whiteWickTruncatedWeight_adjoint_rep k hE) hF hG
    (fun i => truncatedWeight_mul_memLp j k hD hE (hF i))
    (fun i => truncatedWeight_mul_memLp j k hD hE (hG i))
  refine h.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let H (q : Plane) := ((max 1 ‖q.1‖)^j * (max 1 ‖q.2‖)^k)^2 * ‖F i q - G i q‖^2
  change (∫ q, (w q.1 * v q.2)^2 * ‖F i q - G i q‖^2 ∂whiteWickPlaneVolume) ≤
    (2^j * 2^k)^2 * ∫ q, H q ∂whiteWickPlaneVolume
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ (fun _ => by positivity)) ((hI i).const_mul _)
  apply ae_of_all
  intro q
  have hPrice : w q.1 * v q.2 ≤ (2^j * 2^k) * ((max 1 ‖q.1‖)^j * (max 1 ‖q.2‖)^k) :=
    (mul_le_mul (truncatedWeight_le_max j D q.1) (truncatedWeight_le_max k E q.2)
      (h₂ q.2) (by positivity)).trans_eq (by ring)
  calc
    _ ≤ ((2^j * 2^k) * ((max 1 ‖q.1‖)^j * (max 1 ‖q.2‖)^k))^2 * ‖F i q - G i q‖^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (h₁ q.1) (h₂ q.2)) hPrice _) (sq_nonneg _)
    _ = _ := by dsimp only [H]; ring

end QG.Scalar.Laboratory
