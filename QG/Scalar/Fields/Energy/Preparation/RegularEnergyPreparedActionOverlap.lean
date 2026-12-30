import QG.Scalar.Geometry.MassVariation.MixedCompactGraph
import QG.Scalar.Geometry.CalibrationNative.NativePositiveDilation
import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearNumerator
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedCentreNormalization
import QG.Scalar.Geometry.Radial.Evolution.RadialADMPhysicalFloor

/-! Comparison of the literal selected actions in different physical entrance charts. -/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology NNReal ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (Schedule units)
open NativeAperture
open NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)

open private dilatedAux_inv dilatedEnergy_sub from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private regularEnergy_translate_sub from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsTranslation
open private regularEnergy_nativeAuxiliaryIncrement_add from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedGraphOverlap
open private regularEnergyAuxiliaryDilationCost from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedCentreNormalization
open private shiftAuxFields_zero from QG.Scalar.Geometry.MassVariation.MassRayTranslatedEntranceResidual

open private scalarSliceReading continuation_centre_scalar_reading_ne_zero scalarSliceReading_sub_bound
  from QG.Scalar.Geometry.Radial.Evolution.RadialADMPhysicalFloor

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

private theorem regularEnergy_dilatedEnergy_mul (L M : ℝ) (u : Amp) :
    dilatedEnergy L (dilatedEnergy M u) = dilatedEnergy (M * L) u := by
  funext k i
  simp only [dilatedEnergy, smul_smul, Complex.ofReal_mul]
  ring

private theorem regularEnergy_dilatedEnergy_translate (L : ℝ) (x : Space3) (u : Amp) :
    dilatedEnergy L (DS.translate x u) = DS.translate (L • x) (dilatedEnergy L u) := by
  funext k i
  simp only [dilatedEnergy, DS.translate, Pi.smul_apply, smul_eq_mul,
    real_inner_smul_left, real_inner_smul_right]
  ring

private theorem regularEnergy_shiftAuxFields_add (x x' : Space3) (a : Aux) :
    shiftAuxFields x (shiftAuxFields x' a) = shiftAuxFields (x+x') a := by
  rcases a with ⟨⟨u, Y⟩, n, V⟩
  simp only [shiftAuxFields, add_assoc]

private theorem regularEnergy_relative_free {L M : ℝ} (hM : 0 < M)
    (x y : Space3) (u : Amp) :
    DS.translate (-((M / L) • y - x))
      (dilatedEnergy (M / L) (DS.translate y (dilatedEnergy M⁻¹ u))) =
      DS.translate x (dilatedEnergy L⁻¹ u) := by
  rw [regularEnergy_dilatedEnergy_translate, FractionSymbol.translate_add, regularEnergy_dilatedEnergy_mul]
  rw [show M⁻¹ * (M / L) = L⁻¹ by rw [div_eq_mul_inv, ← mul_assoc,
    inv_mul_cancel₀ hM.ne', one_mul]]
  congr 1
  abel

private theorem regularEnergy_relative_aux {L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    (x y : Space3) (a : Aux) :
    shiftAuxFields (-x) (dilatedAux L⁻¹ (dilatedAux M (shiftAuxFields y a))) =
      shiftAuxFields ((M / L) • y - x) (dilatedAux (M / L) a) := by
  have hR : (M / L)⁻¹ = M⁻¹ * L := by rw [inv_div, div_eq_mul_inv, mul_comm]
  have hScale (r : Space3) :
      M⁻¹ • ((L⁻¹)⁻¹ • (r + -x)) + y =
        (M / L)⁻¹ • (r + ((M / L) • y - x)) := by
    rw [inv_inv, smul_smul, hR, smul_add, smul_add, smul_sub, smul_smul]
    rw [show (M⁻¹ * L) * (M / L) = 1 by field_simp]
    simp only [one_smul, smul_neg]
    abel
  rcases a with ⟨⟨u, Y⟩, n, V⟩
  simp only [shiftAuxFields, dilatedAux, hScale]

private theorem regularEnergy_nativeAux_eq_of_recentered_eq {L : ℝ} (hL : 0 < L)
    (x : Space3) (a b : Aux)
    (h : a = shiftAuxFields (-x) (dilatedAux L⁻¹ b)) :
    dilatedAux L (shiftAuxFields x a) = b := by
  rw [h, regularEnergy_shiftAuxFields_add, add_neg_cancel, shiftAuxFields_zero, dilatedAux_inv hL]

variable {ι : Type*} {shape : ι → ScalarModel.BH.Shape} {gap : ι → ℝ}
  {geo : ∀ i, ScalarModel.BH.Geometry (shape i) (gap i)} {J : ℝ}

/-- On each compact date set there is a free aperture and a closed
order-six auxiliary uniqueness ball. On an overlap, admission of the
competing selected auxiliary into the first ball forces equality of
the native auxiliaries, even across different references and dates. -/
theorem regularEnergyPrepared_selected_overlap
    (A : ∀ i, Continuation (geo i) J) {K : ι → Set ℝ} (hK : ∀ i, IsCompact (K i)) :
    ∃ ε ρ : ι → ℝ, (∀ i, 0 < ε i) ∧ (∀ i, 0 < ρ i) ∧
      ∀ (i j : ι) (t : K i) (s : K j) {L M : ℝ}, 0 < L → 0 < M →
      ∀ (x y : Space3) (u : Amp), SmoothEnergy u →
      let Y := DS.translate x (dilatedEnergy L⁻¹ u)
      let Z := DS.translate y (dilatedEnergy M⁻¹ u)
      let β := dilatedAux M (shiftAuxFields y ((A j).solve s Z))
      xNorm 6 (Y - (A i).y t) < ε i →
      xNorm 6 (Z - (A j).y s) < ε j →
      (∃ v : StrongAux, ‖v‖ ≤ ρ i ∧
        nativeAuxiliaryIncrement v = shiftAuxFields (-x) (dilatedAux L⁻¹ β) - (A i).a t) →
      dilatedAux L (shiftAuxFields x ((A i).solve t Y)) = β := by
  choose e he ρ hρ _ hGraphs using fun i =>
    continuationCentre_phaseSixStationaryGraph_uniform (A i) (hK i) 1
  choose d hd C hSelected using fun i => continuation_selected_mixed_compact (A i) (hK i) 1
  let ε (i : ι) := min (d i) (min (e i) (ρ i / ((C i : ℝ) + 1)))
  have hC (i : ι) : 0 < (C i : ℝ) + 1 := by positivity
  refine ⟨ε, ρ, fun i => lt_min (hd i) (lt_min (he i) (div_pos (hρ i) (hC i))), hρ, ?_⟩
  intro i j t s L M hL hM x y u hu Y Z β hY hZ hAdmission
  have hYSmooth : SmoothEnergy Y :=
    smoothEnergy_translate (fun m => (dilatedEnergy_X_of_pos (inv_pos.mpr hL) (hu m)).1) x
  have hZSmooth : SmoothEnergy Z :=
    smoothEnergy_translate (fun m => (dilatedEnergy_X_of_pos (inv_pos.mpr hM) (hu m)).1) y
  obtain ⟨G, _, _, _, hUnique⟩ := hGraphs i t
  obtain ⟨G₁, _, _, _, _, h₁⟩ := hSelected i t
  obtain ⟨G₂, _, _, _, _, h₂⟩ := hSelected j s
  obtain ⟨hRep, hStat, hBound⟩ := h₁ Y hYSmooth (hY.trans_le (min_le_left _ _))
  have hStat₂ := (h₂ Z hZSmooth (hZ.trans_le (min_le_left _ _))).2.1
  let η := coordinates 6 Y - coordinates 6 ((A i).y t)
  have hη : η ∈ ball (0 : Phase) (e i) := by
    have hCentre := ((A i).lift t).2.1 6
    rw [mem_ball, dist_zero_right, show η = coordinates 6 (Y - (A i).y t) from
      (coordinates_sub (hYSmooth 6) hCentre).symm]
    exact ((coordinates_norm_le_xNorm (x_sub (hYSmooth 6) hCentre)).trans_lt hY).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  have hCoord : coordinates 6 ((A i).y t) + η = coordinates 6 Y := by
    dsimp only [η]
    abel
  have hSmall : G₁ η ∈ closedBall (0 : StrongAux) (ρ i) := by
    rw [mem_closedBall, dist_zero_right]
    have hSize : xNorm 6 (Y - (A i).y t) * ((C i : ℝ) + 1) < ρ i :=
      (lt_div_iff₀ (hC i)).mp
        (hY.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    exact hBound.trans ((mul_le_mul_of_nonneg_right (by linarith : (C i : ℝ) ≤ (C i : ℝ) + 1)
      (xNorm_nonneg _ _)).trans (by linarith only [hSize]))
  have hMatch₁ : G η = G₁ η := by
    apply (hUnique η hη _ hSmall Y hYSmooth hCoord).mpr
    rw [hRep]
    intro v hv
    obtain ⟨test, rfl⟩ := exists_testAux hv
    exact stationary_compact_weak_zero hStat hYSmooth test hv
  obtain ⟨v, hv, hV⟩ := hAdmission
  have hRep₂ : phaseSixAuxiliary ((A i).a t) (η,v) =
      shiftAuxFields (-x) (dilatedAux L⁻¹ β) := by
    rw [phaseSixAuxiliary, hV]
    abel
  let R := M / L
  let a := R • y - x
  have hR : 0 < R := div_pos hM hL
  have hTransport := stationary_dilated hR hStat₂
  have hSmooth : SmoothEnergy (dilatedEnergy R Z) :=
    fun m => (dilatedEnergy_X_of_pos hR (hZSmooth m)).1
  have hWeak := (weakVariation_stationary_shift_iff units (dilatedEnergy R Z)
    (dilatedAux R ((A j).solve s Z)) a).mpr (by
      intro w hw
      obtain ⟨test, rfl⟩ := exists_testAux hw
      exact stationary_compact_weak_zero hTransport hSmooth test hw)
  have hFree : DS.translate (-a) (dilatedEnergy R Z) = Y :=
    regularEnergy_relative_free hM x y u
  have hAux : shiftAuxFields (-x) (dilatedAux L⁻¹ β) =
      shiftAuxFields a (dilatedAux R ((A j).solve s Z)) :=
    regularEnergy_relative_aux hL hM x y _
  rw [hFree, ← hAux, ← hRep₂] at hWeak
  have hMatch₂ : G η = v := (hUnique η hη v
    (by simpa only [mem_closedBall, dist_zero_right] using hv) Y hYSmooth hCoord).mpr hWeak
  apply regularEnergy_nativeAux_eq_of_recentered_eq hL
  rw [← hRep, ← hMatch₁, hMatch₂, hRep₂]


private theorem regularEnergy_dilatedAux_add (L : ℝ) (a b : Aux) :
    dilatedAux L (a + b) = dilatedAux L a + dilatedAux L b := rfl

/-- For finitely many compact reference windows, bounded relative scales, and positive receiving radii, one free aperture pays
all competing strong auxiliary increments on the scheduled overlaps. -/
theorem regularEnergyPrepared_scheduled_auxiliary_bound [Finite ι]
    (A : ∀ i, Continuation (geo i) J) {K : ι → Set ℝ} (hK : ∀ i, IsCompact (K i))
    (hNonzero : ∀ i (t : K i), 0 < xNorm 6 ((A i).y t))
    {H : ℝ} (hH : 1 ≤ H) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) :
    ∃ e > (0 : ℝ), ∀ (i j : ι) (t : K i) (s : K j) {L M : ℝ}, 0 < L → 0 < M →
      (M / L) ≤ H → (M / L)⁻¹ ≤ H →
      ∀ (x y : Space3) (u : Amp), SmoothEnergy u →
      let Y := DS.translate x (dilatedEnergy L⁻¹ u)
      let Z := DS.translate y (dilatedEnergy M⁻¹ u)
      let β := dilatedAux M (shiftAuxFields y ((A j).solve s Z))
      xNorm 6 (Y - (A i).y t) < e → xNorm 6 (Z - (A j).y s) < e →
      ∃ v : StrongAux, ‖v‖ ≤ ρ i ∧
        nativeAuxiliaryIncrement v = shiftAuxFields (-x) (dilatedAux L⁻¹ β) - (A i).a t := by
  classical
  choose r hr hCentre using fun i j => regularEnergyPrepared_near_placed_radial_centres_on_compact
    (A i) (A j) (hK i) (hNonzero i) (half_pos (hρ i))
  choose d hd B hSelect using fun j => continuation_selected_mixed_compact (A j) (hK j) 1
  let C := regularEnergyAuxiliaryDilationCost H
  let D := Real.sqrt H * H^6
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hC : 0 ≤ C := by unfold C regularEnergyAuxiliaryDilationCost; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hWidths : ∀ᶠ e : ℝ in 𝓝 0, ∀ i j,
      e + D*e < r i j ∧ C * ((B j : ℝ) * e) < ρ i / 2 ∧ e < d j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h₁ : Continuous (fun e : ℝ => e + D*e) := by fun_prop
    have h₂ : Continuous (fun e : ℝ => C * ((B j : ℝ) * e)) := by fun_prop
    exact (h₁.continuousAt.eventually_lt_const (by simpa only [mul_zero, add_zero] using hr i j)).and
      ((h₂.continuousAt.eventually_lt_const (by simpa only [mul_zero] using half_pos (hρ i))).and
        (gt_mem_nhds (hd j)))
  obtain ⟨w,hw,hWidth⟩ := Metric.eventually_nhds_iff_ball.mp hWidths
  let e := w/2
  have he : 0 < e := half_pos hw
  have hE := hWidth e (by rw [mem_ball, dist_zero_right, Real.norm_of_nonneg he.le]; dsimp [e]; linarith)
  refine ⟨e,he,?_⟩
  intro i j t s L M hL hM hTop hInv x y u hu Y Z β hY hZ
  let R := M / L
  let a := R • y - x
  have hR : 0 < R := div_pos hM hL
  have hYS : SmoothEnergy Y :=
    smoothEnergy_translate (fun m => (dilatedEnergy_X_of_pos (inv_pos.mpr hL) (hu m)).1) x
  have hZS : SmoothEnergy Z :=
    smoothEnergy_translate (fun m => (dilatedEnergy_X_of_pos (inv_pos.mpr hM) (hu m)).1) y
  let W := DS.translate (-a) (dilatedEnergy R ((A j).y s))
  have hW : X 6 W := X_translate (dilatedEnergy_X_of_pos hR (((A j).lift s).2.1 6)).1 _
  have hAct : DS.translate (-a) (dilatedEnergy R Z) = Y := regularEnergy_relative_free hM x y u
  have hDiff : W - Y = DS.translate (-a) (dilatedEnergy R ((A j).y s - Z)) := by
    rw [dilatedEnergy_sub, regularEnergy_translate_sub, hAct]
  have hRev : xNorm 6 ((A j).y s - Z) = xNorm 6 (Z - (A j).y s) := by
    rw [show (A j).y s - Z = (-1 : ℝ) • (Z - (A j).y s) by rw [neg_one_smul, neg_sub],
      xNorm_smul _ (x_sub (hZS 6) (((A j).lift s).2.1 6))]
    simp
  have hFourier : Real.sqrt R * (max 1 R⁻¹)^6 ≤ D := by
    apply mul_le_mul (Real.sqrt_le_sqrt hTop) (pow_le_pow_left₀ (by positivity) (max_le hH hInv) _)
      (by positivity) (Real.sqrt_nonneg _)
  have hWD : xNorm 6 (W - Y) ≤ D * xNorm 6 (Z - (A j).y s) := by
    rw [hDiff, xNorm_translate]
    refine (dilatedEnergy_X_of_pos hR (x_sub (((A j).lift s).2.1 6) (hZS 6))).2.trans ?_
    rw [hRev]
    exact mul_le_mul_of_nonneg_right hFourier (xNorm_nonneg _ _)
  have hNear : xNorm 6 (W - (A i).y t) < r i j := by
    have h := xNorm_add_le (x_sub hW (hYS 6)) (x_sub (hYS 6) (((A i).lift t).2.1 6))
    rw [sub_add_sub_cancel] at h
    have hWE := hWD.trans (mul_le_mul_of_nonneg_left hZ.le hD)
    exact h.trans_lt ((by linarith only [hWE,hY] :
      xNorm 6 (W - Y) + xNorm 6 (Y - (A i).y t) < e + D * e).trans (hE i j).1)
  obtain ⟨v,hv,hV⟩ := hCentre i j t s hR a hNear
  obtain ⟨G, _, _, _, _, hGraph⟩ := hSelect j s
  obtain ⟨hRep, _, hG⟩ := hGraph Z hZS (hZ.trans (hE i j).2.2)
  let z := G (coordinates 6 Z - coordinates 6 ((A j).y s))
  have hSolve : (A j).a s + nativeAuxiliaryIncrement z = (A j).solve s Z := hRep
  obtain ⟨v',hv',hV'⟩ := regularEnergyPrepared_auxiliaryIncrement_dilate hH hR hTop hInv z
  have hvSmall : ‖v'‖ < ρ i / 2 := by
    have hz : ‖z‖ ≤ (B j : ℝ) * e := hG.trans (mul_le_mul_of_nonneg_left hZ.le (B j).coe_nonneg)
    exact (hv'.trans (mul_le_mul_of_nonneg_left hz hC)).trans_lt (hE i j).2.1
  refine ⟨v + strongAuxiliaryShift a v', ?_, ?_⟩
  · exact (norm_add_le _ _).trans (by rw [norm_strongAuxiliaryShift]; linarith only [hv,hvSmall])
  · rw [regularEnergy_nativeAuxiliaryIncrement_add, nativeAuxiliaryIncrement_shift, hV, hV',
      regularEnergy_relative_aux hL hM x y _, ← hSolve, regularEnergy_dilatedAux_add, shiftAuxFields_add]
    abel


private theorem regularEnergyPrepared_centre_xNorm_pos (i : ι) (A : ∀ i, Continuation (geo i) J)
    (t : ℝ) : 0 < xNorm 6 ((A i).y t) := by
  obtain ⟨q,x,hq⟩ := continuation_centre_scalar_reading_ne_zero (A i) t
  obtain ⟨C,hC,hBound⟩ := scalarSliceReading_sub_bound
  have hZero : SmoothEnergy (0 : Amp) := x_zero
  have hz : scalarSliceReading q 0 x = 0 := by
    cases q with
    | none => rw [scalarSliceReading, ← velocityEvaluation_eq le_rfl (x_zero 2), coordinates_zero, map_zero]
    | some k => rw [scalarSliceReading, ← positionGradientEvaluation_eq hZero, coordinates_zero, map_zero]
  have h := hBound ((A i).y t) 0 ((A i).lift t).2.1 hZero q x
  rw [hz, sub_zero, sub_zero] at h
  exact (mul_pos_iff_of_pos_left hC).mp ((abs_pos.mpr hq).trans_le h)

/-- Across all scheduled overlaps with bounded relative scales, the selected native auxiliary
is single valued, with the compact date sets and the original gauge fixed. -/
theorem regularEnergyPrepared_scheduled_overlap [Finite ι]
    (A : ∀ i, Continuation (geo i) J) {K : ι → Set ℝ} (hK : ∀ i, IsCompact (K i))
    {H : ℝ} (hH : 1 ≤ H) :
    ∃ e > (0 : ℝ), ∀ (i j : ι) (t : K i) (s : K j) {L M : ℝ}, 0 < L → 0 < M →
      (M / L) ≤ H → (M / L)⁻¹ ≤ H →
      ∀ (x y : Space3) (u : Amp), SmoothEnergy u →
      let Y := DS.translate x (dilatedEnergy L⁻¹ u)
      let Z := DS.translate y (dilatedEnergy M⁻¹ u)
      xNorm 6 (Y - (A i).y t) < e → xNorm 6 (Z - (A j).y s) < e →
      dilatedAux L (shiftAuxFields x ((A i).solve t Y)) =
        dilatedAux M (shiftAuxFields y ((A j).solve s Z)) := by
  obtain ⟨ε,ρ,hε,hρ,hOverlap⟩ := regularEnergyPrepared_selected_overlap A hK
  obtain ⟨d,hd,hBound⟩ := regularEnergyPrepared_scheduled_auxiliary_bound A hK
    (fun i t => regularEnergyPrepared_centre_xNorm_pos i A t) hH ρ hρ
  have hall : ∀ᶠ e : ℝ in 𝓝 0, ∀ i, e < ε i := eventually_all.mpr fun i => gt_mem_nhds (hε i)
  obtain ⟨w,hw,hWidth⟩ := Metric.eventually_nhds_iff_ball.mp hall
  let e := min d (w/2)
  have he : 0 < e := lt_min hd (half_pos hw)
  have hE : ∀ i, e < ε i := hWidth e (by
    rw [mem_ball, dist_zero_right, Real.norm_of_nonneg he.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hw))
  refine ⟨e,he,?_⟩
  intro i j t s L M hL hM hTop hInv x y u hu Y Z hY hZ
  exact hOverlap i j t s hL hM x y u hu (hY.trans (hE i)) (hZ.trans (hE j))
    (hBound i j t s hL hM hTop hInv x y u hu (hY.trans_le (min_le_left _ _))
      (hZ.trans_le (min_le_left _ _)))

private theorem regularEnergyInverseShear_glue_of_auxiliary_agreement {schedule : Schedule} {j : ℕ}
    (S : Stage schedule j) {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (A : ∀ i, Continuation (geo i) J) {K : ι → Set ℝ} (ε : ι → ℝ)
    {κ : Type*} (ref : κ → ι) (date : ∀ a, K (ref a)) (L : κ → ℝ) (x : κ → Space3)
    (hL : ∀ a, 0 < L a) {U : Set (Coeff S)} (hU : IsOpen U) :
    let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
    let Y (a : κ) (z : Amp) := DS.translate (x a) (dilatedEnergy (L a)⁻¹ (prepare z))
    let β (a : κ) (z : Amp) :=
      dilatedAux (L a) (shiftAuxFields (x a) ((A (ref a)).solve (date a) (Y a z)))
    let near (a : κ) (z : Amp) := xNorm 6 (Y a z - (A (ref a)).y (date a)) < ε (ref a)
    (∀ q ∈ U, ∀ a b : κ, SmoothEnergy (prepare (amplitude S q)) →
      near a (amplitude S q) → near b (amplitude S q) → β a (amplitude S q) = β b (amplitude S q)) →
    ∃ F : Amp → ℝ, ∀ a : κ, ∀ p ∈ U, near a (amplitude S p) →
      ∀ᶠ q in 𝓝 p, F (amplitude S q) = Energy.action units (prepare (amplitude S q)) 0
        (dilatedSolve (L a)
          (fun w => shiftAuxFields (x a) ((A (ref a)).solve (date a) (DS.translate (x a) w)))
          (prepare (amplitude S q))) := by
  classical
  intro prepare Y β near hAgreement
  let localAction (a : κ) (z : Amp) := Energy.action units (prepare z) 0 (β a z)
  let F (z : Amp) := if h : ∃ a, near a z then localAction h.choose z else 0
  have hMatch (q : Coeff S) (hq : q ∈ U) (a : κ) (ha : near a (amplitude S q)) :
      F (amplitude S q) = localAction a (amplitude S q) := by
    have h : ∃ b, near b (amplitude S q) := ⟨a, ha⟩
    have hSmooth : SmoothEnergy (prepare (amplitude S q)) := by
      have h := regularEnergyAnnularInverse_smoothEnergy S D
        (L := 1) (by norm_num) (amplitude_valid S q)
      have hOne (u : Amp) : dilatedEnergy 1 u = u := by
        funext k i
        simp [dilatedEnergy]
      simpa only [prepare, hOne] using h
    have hEq := hAgreement q hq a h.choose hSmooth ha h.choose_spec
    change (if hb : ∃ b, near b (amplitude S q) then localAction hb.choose (amplitude S q)
      else 0) = localAction a (amplitude S q)
    rw [dite_eq_left h]
    exact congrArg (Energy.action units (prepare (amplitude S q)) 0) hEq.symm
  refine ⟨F, fun a p hP hNear => ?_⟩
  obtain ⟨hSmooth, hCoordinates⟩ := regularEnergyAnnularInverse_coeff_coordinates_of_pos S D (inv_pos.mpr (hL a)) (x a)
  let η (q : Coeff S) := coordinates 6 (Y a (amplitude S q)) - coordinates 6 ((A (ref a)).y (date a))
  have hη : Continuous η := (hCoordinates 6).continuous.sub continuous_const
  have hCentre := ((A (ref a)).lift (date a)).2.1 6
  have hNorm (q : Coeff S) :
      phaseXTwo (η q) = xNorm 6 (Y a (amplitude S q) - (A (ref a)).y (date a)) := by
    unfold η phaseXTwo
    rw [← coordinates_sub (hSmooth q 6) hCentre,
      ← xNorm_sq (x_sub (hSmooth q 6) hCentre), Real.sqrt_sq (xNorm_nonneg _ _)]
  have hOpen : ∀ᶠ q in 𝓝 p, near a (amplitude S q) := by
    change ∀ᶠ q in 𝓝 p, xNorm 6 (Y a (amplitude S q) - (A (ref a)).y (date a)) < ε (ref a)
    simp_rw [← hNorm]
    exact (phaseXTwo_continuous.comp hη).continuousAt.eventually_lt_const ((hNorm p).trans_lt hNear)
  filter_upwards [hU.mem_nhds hP, hOpen] with q hq ha
  exact hMatch q hq a ha

/-- One prepared action agrees locally with all the literal selected
actions on a scheduled coefficient region if each pair of competing
auxiliaries is admitted on their overlap. The chart index may include
both reference faces and any of their continuation dates. -/
theorem regularEnergyInverseShear_glue_selected_actions {schedule : Schedule} {j : ℕ}
    (S : Stage schedule j) {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (A : ∀ i, Continuation (geo i) J) {K : ι → Set ℝ} (hK : ∀ i, IsCompact (K i)) :
    ∃ ε ρ : ι → ℝ, (∀ i, 0 < ε i) ∧ (∀ i, 0 < ρ i) ∧
      ∀ {κ : Type*} (ref : κ → ι) (date : ∀ a, K (ref a))
        (L : κ → ℝ) (x : κ → Space3),
      (∀ a, (L a)⁻¹ ∈ Icc (1 / 4 : ℝ) 4) →
      ∀ {U : Set (Coeff S)}, IsOpen U →
      let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
      let Y (a : κ) (z : Amp) := DS.translate (x a) (dilatedEnergy (L a)⁻¹ (prepare z))
      let β (a : κ) (z : Amp) :=
        dilatedAux (L a) (shiftAuxFields (x a) ((A (ref a)).solve (date a) (Y a z)))
      let near (a : κ) (z : Amp) := xNorm 6 (Y a z - (A (ref a)).y (date a)) < ε (ref a)
      (∀ q ∈ U, ∀ a b : κ, near a (amplitude S q) → near b (amplitude S q) →
        ∃ v : StrongAux, ‖v‖ ≤ ρ (ref a) ∧ nativeAuxiliaryIncrement v =
          shiftAuxFields (-x a) (dilatedAux (L a)⁻¹ (β b (amplitude S q))) -
            (A (ref a)).a (date a)) →
      ∃ F : Amp → ℝ, ∀ a : κ, ∀ p ∈ U, near a (amplitude S p) →
        ∀ᶠ q in 𝓝 p, F (amplitude S q) = Energy.action units (prepare (amplitude S q)) 0
          (dilatedSolve (L a)
            (fun w => shiftAuxFields (x a) ((A (ref a)).solve (date a) (DS.translate (x a) w)))
            (prepare (amplitude S q))) := by
  obtain ⟨ε, ρ, hε, hρ, hOverlap⟩ := regularEnergyPrepared_selected_overlap A hK
  refine ⟨ε, ρ, hε, hρ, ?_⟩
  intro κ ref date L x hL U hU prepare Y β near hAdmission
  have hPos (a : κ) : 0 < L a :=
    inv_pos.mp ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (hL a).1)
  apply regularEnergyInverseShear_glue_of_auxiliary_agreement S D A ε ref date L x hPos hU
  intro q hq a b hSmooth ha hb
  exact hOverlap (ref a) (ref b) (date a) (date b) (hPos a) (hPos b) (x a) (x b) _ hSmooth
    ha hb (hAdmission q hq a b ha hb)


/-- On active placements the reduced energy is one function
locally agreeing with every scheduled inverse-sheared chart action. -/
theorem regularEnergyInverseShear_glue_scheduled_actions_on_compact_scales [Finite ι] (A : ∀ i, Continuation (geo i) J) {K : ι → Set ℝ} (hK : ∀ i, IsCompact (K i))
    {H : ℝ} (hH : 1 ≤ H)
    : ∃ e > (0 : ℝ), ∀ {schedule : Schedule} {j : ℕ}
      (S : Stage schedule j) {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi),
      ∀ {κ : Type*} (ref : κ → ι) (date : ∀ a, K (ref a))
        (L : κ → ℝ) (x : κ → Space3),
      (∀ a, (L a)⁻¹ ∈ Icc H⁻¹ H) →
      ∀ {U : Set (Coeff S)}, IsOpen U →
      let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
      let near (a : κ) (z : Amp) := xNorm 6
        (DS.translate (x a) (dilatedEnergy (L a)⁻¹ (prepare z)) - (A (ref a)).y (date a)) < e
      ∃ F : Amp → ℝ, ∀ a : κ, ∀ p ∈ U, near a (amplitude S p) →
        ∀ᶠ q in 𝓝 p, F (amplitude S q) = Energy.action units (prepare (amplitude S q)) 0
          (dilatedSolve (L a)
            (fun w => shiftAuxFields (x a) ((A (ref a)).solve (date a) (DS.translate (x a) w)))
            (prepare (amplitude S q))) := by
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  obtain ⟨e, he, hOverlap⟩ :=
    regularEnergyPrepared_scheduled_overlap A hK (H := H ^ 2) (one_le_pow₀ hH)
  refine ⟨e, he, ?_⟩
  intro schedule j S lo hi D κ ref date L x hL U hU
  have hPos (a : κ) : 0 < L a := inv_pos.mp ((inv_pos.mpr hH₀).trans_le (hL a).1)
  have hUpper (a : κ) : L a ≤ H := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hH₀) (hL a).1
  have hRatio (a b : κ) : L b / L a ≤ H ^ 2 := by
    rw [div_eq_mul_inv, pow_two]
    exact mul_le_mul (hUpper b) (hL a).2 (inv_nonneg.mpr (hPos a).le) hH₀.le
  apply regularEnergyInverseShear_glue_of_auxiliary_agreement S D A (fun _ => e) ref date L x hPos hU
  intro q _ a b hSmooth ha hb
  exact hOverlap (ref a) (ref b) (date a) (date b) (hPos a) (hPos b) (hRatio a b)
    (by rw [inv_div]; exact hRatio b a) (x a) (x b) _ hSmooth ha hb

theorem regularEnergyInverseShear_glue_scheduled_actions [Finite ι] (A : ∀ i, Continuation (geo i) J) {K : ι → Set ℝ} (hK : ∀ i, IsCompact (K i))
    : ∃ e > (0 : ℝ), ∀ {schedule : Schedule} {j : ℕ}
      (S : Stage schedule j) {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi),
      ∀ {κ : Type*} (ref : κ → ι) (date : ∀ a, K (ref a))
        (L : κ → ℝ) (x : κ → Space3),
      (∀ a, (L a)⁻¹ ∈ Icc (1 / 4 : ℝ) 4) →
      ∀ {U : Set (Coeff S)}, IsOpen U →
      let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
      let near (a : κ) (z : Amp) := xNorm 6
        (DS.translate (x a) (dilatedEnergy (L a)⁻¹ (prepare z)) - (A (ref a)).y (date a)) < e
      ∃ F : Amp → ℝ, ∀ a : κ, ∀ p ∈ U, near a (amplitude S p) →
        ∀ᶠ q in 𝓝 p, F (amplitude S q) = Energy.action units (prepare (amplitude S q)) 0
          (dilatedSolve (L a)
            (fun w => shiftAuxFields (x a) ((A (ref a)).solve (date a) (DS.translate (x a) w)))
            (prepare (amplitude S q))) := by
  simpa only [one_div] using
    regularEnergyInverseShear_glue_scheduled_actions_on_compact_scales A hK (H := 4) (by norm_num)

end QG.Scalar.Fields
