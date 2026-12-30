import QG.Scalar.Geometry.ForwardRates.ForwardSecondMixedPrice
import QG.Scalar.Geometry.ForwardRates.ForwardSecondMixedTesting

/-! The literal compactly tested stationary mixed load in the
order-two Dirichlet completion. -/

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private LoadCoordinates canonicalLoadPolynomial canonicalLoadPolynomial_smooth
  canonicalLoadPolynomial_read frozenRayLoadCoordinates frozenRayLoadCoordinates_value frozenRayLoadCoordinates_rate
  canonical_mixed_load_pointwise from QG.Scalar.Geometry.ForwardRates.ForwardSecondMixedDensity
open private freeMetricValues freeMetricValues_bounded from QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates
open private rateEntries rateEntries_read from QG.Scalar.Geometry.ForwardRates.ForwardSecondMixedCoefficients

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

@[reducible] private local instance : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)
@[reducible] private local instance : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

private theorem continuation_frozen_value_ray_margins
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ M ≥ (1 / 2 : ℝ), ∀ t ∈ K, ∀ w, SmoothEnergy w → ∃ r > (0 : ℝ),
      ∀ z ∈ ball (0 : ℝ) r, ∀ x,
        (1 / 2 : ℝ) ≤ (baseDensityValues units (A.y t + z • w) (A.a t) x).metric.det ∧
          (baseDensityValues units (A.y t + z • w) (A.a t) x).metric.det ≤ M := by
  let D := fun z : ValueCoordinates => (DensityValues.ofCoords z).metric.det
  have hDc : Continuous D := valueCoord_det_continuous
  obtain ⟨R,hR⟩ := continuation_centre_value_margin_on_compact A hK
  let S := closedBall (0 : ValueCoordinates) (R + 1)
  have hS : IsCompact S := isCompact_closedBall _ _
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hDc.continuousOn
  obtain ⟨ε,hε,hεD⟩ := Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous hDc.continuousOn) (1 / 2) (by norm_num)
  refine ⟨max M (1 / 2),le_max_right _ _,fun t ht w hw => ?_⟩
  obtain ⟨B,hB,hBw⟩ := freeMetricValues_bounded hw
  let r := min ε 1 / (B + 1)
  have hB₁ : 0 < B + 1 := by linarith
  have hr : 0 < r := div_pos (lt_min hε zero_lt_one) hB₁
  refine ⟨r,hr,fun z hz x => ?_⟩
  let v₀ := (baseDensityValues units (A.y t) (A.a t) x).coords
  let v := (baseDensityValues units (A.y t + z • w) (A.a t) x).coords
  have hv : v = v₀ + z • freeMetricValues w x :=
    (frozenRayLoadCoordinates_value (A.y t) w (A.a t) (A.lift t).2.1 hw z x).symm
  have hz' : ‖z‖ < r := by simpa only [mem_ball, dist_zero_right] using hz
  have hsmall : ‖z‖ * B < min ε 1 := by
    have h := (lt_div_iff₀ hB₁).1 hz'
    nlinarith [norm_nonneg z]
  have hClose : ‖v - v₀‖ < min ε 1 := by
    rw [hv, add_sub_cancel_left, norm_smul]
    exact (mul_le_mul_of_nonneg_left (hBw x) (norm_nonneg z)).trans_lt hsmall
  have h₀S : v₀ ∈ S := by
    rw [show S = closedBall 0 (R+1) from rfl, mem_closedBall, dist_zero_right]
    exact ((hR t ht x).1).trans (le_add_of_nonneg_right zero_le_one)
  have hvS : v ∈ S := by
    rw [show S = closedBall 0 (R+1) from rfl, mem_closedBall, dist_zero_right]
    calc
      ‖v‖ = ‖v₀ + (v - v₀)‖ := by rw [add_comm v₀, sub_add_cancel]
      _ ≤ ‖v₀‖ + ‖v-v₀‖ := norm_add_le _ _
      _ ≤ R + 1 := add_le_add (hR t ht x).1 (hClose.le.trans (min_le_right _ _))
  have hDiff := hεD v hvS v₀ h₀S (by
    rw [dist_eq_norm]
    exact hClose.trans_le (min_le_left _ _))
  rw [Real.dist_eq, abs_lt] at hDiff
  have hD₀ : 1 ≤ D v₀ := (hR t ht x).2
  have hD' : (1 / 2 : ℝ) ≤ D v := by linarith [hDiff.1]
  have hBound : D v ≤ max M (1 / 2) :=
    (le_abs_self _).trans ((hM v hvS).trans (le_max_left _ _))
  have he : D v = (baseDensityValues units (A.y t + z • w) (A.a t) x).metric.det := rfl
  exact he ▸ ⟨hD',hBound⟩

/-- One uniform order-two bound for the actual horizontal derivative of
the stationary residual on compact radial dates. The derivative is
taken with the auxiliary fields held fixed. -/
theorem continuation_mixed_load_order_two
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∃ L : AuxiliarySlot → ScalarCompletion 2, ‖L‖ ≤ B * xNorm 2 w ∧
        ∀ test : TestAux, compactAux test → HasDerivAt
          (fun z : ℝ => weakVariation units (A.y t + z • w) (A.a t) (testAux test))
          ⟪forwardStrongForget L, includeWeakAux test⟫_ℝ 0 := by
  obtain ⟨M,hM,hDet⟩ := continuation_frozen_value_ray_margins A hK
  have hm : (0 : ℝ) < 1/2 := by norm_num
  choose Q hQ hQr using fun i j => rateEntry_smooth_extension units i j hm hM
  choose V hV hVr using fun i j k => rateEntryVariation_smooth_extension units i j k hm hM
  obtain ⟨C,hC,hPrice⟩ := continuation_mixed_load_words A hK Q V hQ hV
  refine ⟨‖radialAuxiliaryLoadAtOrder (m := 2)‖ * C, by positivity,fun t ht w hw => ?_⟩
  let y := A.y t
  let a := A.a t
  have hy : SmoothEnergy y := (A.lift t).2.1
  have ha : ∀ f ∈ auxFields a, Differentiable ℝ f :=
    fun f hf => (((A.lift t).2.2.2.2.2.1.regular f hf).1 1).differentiable_one
  let E := frozenRayLoadCoordinates y w a
  let F (i : AuxiliaryJet) := canonicalLoadPolynomial Q V i
  let U (x : Space3) : LoadCoordinates := (freeMetricValues w x, fun j => freeMassRate w j x)
  let f (s : ℝ) (i : AuxiliaryJet) (x : Space3) := fderiv ℝ (F i) (E s x) (U x)
  obtain ⟨r,hr,hMargin⟩ := hDet t ht w hw
  have hReal (s : ℝ) (hs : s ∈ ball (0 : ℝ) r) (i : AuxiliaryJet) (x : Space3) :
      F i (E s x) = canonicalLoadCoefficient units (y + s • w) a i x := by
    let H := baseDensityValues units (y+s • w) a x
    let D := baseDensityRates units (y+s • w) a x
    have hH : DensityValues.ofCoords H.coords = H := by cases H; rfl
    have hDE := hMargin s hs x
    have hQ' (j k : RateIndex) : Q j k H.coords = rateEntry units H j k :=
      (hQr j k H.coords (by rw [hH]; exact hDE.1) (by rw [hH]; exact hDE.2)).trans (by rw [hH])
    have hV' (l : AuxiliarySlot) (j k : RateIndex) : V l j k H.coords = rateEntryVariation units H l j k :=
      (hVr l j k H.coords (by rw [hH]; exact hDE.1) (by rw [hH]; exact hDE.2)).trans (by rw [hH])
    have hE : E s x = (H.coords,D.entry) := Prod.ext (frozenRayLoadCoordinates_value y w a hy hw s x)
      (funext (frozenRayLoadCoordinates_rate y w a hy hw ha s x))
    rw [hE]
    exact canonicalLoadPolynomial_read Q V H D i (hm.trans_le hDE.1) hQ' hV'
  have hU : Continuous U := by
    refine (Continuous.prodMk ?_ (continuous_pi fun j => freeMassRate_continuous hw j))
    exact (continuous_pi fun i => continuous_pi fun j =>
      continuous_const.mul ((position_smooth_order hw (tt i j) 0).continuous)).prodMk continuous_const
  have hE : Continuous (fun p : ℝ × Space3 => E p.1 p.2) := by
    have hv := (continuation_centre_value_spatialJetMemLp A t).smooth 0 |>.continuous
    have hd := (continuation_centre_rate_spatialJetMemLp A t).smooth 0 |>.continuous
    have h₀ : E 0 = fun x =>
        ((baseDensityValues units y a x).coords, rateEntries (baseDensityRates units y a x).coords) := by
      funext x
      simp only [E,frozenRayLoadCoordinates,zero_smul,add_zero,rateEntries_read]
    have h₁ : Continuous (E 0) := by
      rw [h₀]
      exact hv.prodMk (rateEntries.continuous.comp hd)
    have he : (fun p : ℝ × Space3 => E p.1 p.2) = fun p => E 0 p.2 + p.1 • U p.2 := by
      funext p
      simp only [E,U,frozenRayLoadCoordinates,zero_smul,add_zero]
    rw [he]
    exact (h₁.comp continuous_snd).add (continuous_fst.smul (hU.comp continuous_snd))
  let s₀ := r / 2
  have hs₀ : 0 < s₀ := half_pos hr
  have hInside (s : ℝ) (hs : s ∈ Icc (-s₀) s₀) : s ∈ ball (0 : ℝ) r := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by dsimp [s₀] at hs; linarith [hs.1],by dsimp [s₀] at hs; linarith [hs.2]⟩
  have hS (i : AuxiliaryJet) (n : ℕ) : ContDiff ℝ n (F i) :=
    canonicalLoadPolynomial_smooth Q V hQ hV i n
  have hCont (i : AuxiliaryJet) : ContinuousOn
      (fun p : ℝ × Space3 => canonicalLoadCoefficient units (y + p.1 • w) a i p.2)
      (Icc (-s₀) s₀ ×ˢ univ) :=
    ((hS i 0).continuous.comp hE).continuousOn.congr fun p hp => (hReal p.1 (hInside p.1 hp.1) i p.2).symm
  have hCont' (i : AuxiliaryJet) : Continuous (fun p : ℝ × Space3 => f p.1 i p.2) := by
    have hFD : ContDiff ℝ 0 (fderiv ℝ (F i)) := (hS i 1).fderiv_right (by norm_num)
    exact (hFD.continuous.comp hE).clm_apply (hU.comp continuous_snd)
  have hDer (i : AuxiliaryJet) (x : Space3) (s : ℝ) (hs : s ∈ Icc (-s₀) s₀) :
      HasDerivAt (fun z => canonicalLoadCoefficient units (y + z • w) a i x) (f s i x) s :=
    canonical_mixed_load_pointwise Q V hQ hV y w a i x
      (mem_of_superset (isOpen_ball.mem_nhds (hInside s hs)) fun z hz => hReal z hz i x)
  have hF (i : AuxiliaryJet) := hPrice t ht w hw i
  have hF₀ (i : AuxiliaryJet) :
      let G := f 0 i
      SpatialJetMemLp (loadExponent i) G ∧ ∀ l : List Axis, l.length ≤ 2 →
        lpNorm (spatialDerivative G l) (loadExponent i) volume ≤ C * xNorm 2 w := by
    simpa only [f,F,E,U,frozenRayLoadCoordinates,zero_smul,add_zero,y,a] using hF i
  exact canonical_mixed_load_of_order_two_coefficients units y w a f hs₀
    (fun i => (hF₀ i).1) (fun l i => (hF₀ i).2 _ (by simpa using Nat.le_of_lt_succ l.1.2))
    hCont (fun i => (hCont' i).continuousOn) hDer

end QG.Scalar.Geometry.Dirichlet
