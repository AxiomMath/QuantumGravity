import QG.Scalar.Measurements.Stations.Cells.StationCellRadial
import QG.Scalar.Measurements.Stations.Variation.StationVaryPotential

/-! Uniform variation of a row on a fixed affine cell. -/

noncomputable section

open Set QG.ScalarModel.Null QG.Canonical.StationPlacement
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private stationCellScale_deriv from QG.Scalar.Measurements.Stations.Cells.StationCellScale

set_option autoImplicit false

variable {n : ℕ} {ρ : Type} {M : StationCellPoint → Matrix ρ (Fin n × Bool) ℝ}
  {U : Set StationCellPoint} {G b y r : ℝ} {u : ℝ × ℝ}
  (T : StationCellChoice M U G b u y r) (F : StationCellBasis n)

/-- The normalized profiles and their spatial derivatives have a common
Lipschitz constant over the closed parameter region, uniformly on the line. -/
private theorem stationVaryRow_profile :
    ∃ A > (0 : ℝ), ∀ side p, p ∈ stationCellRegion u y r →
      ∀ p', p' ∈ stationCellRegion u y r → ∀ t : ℝ,
        |T.profile F side p t - T.profile F side p' t| ≤ A * ‖p-p'‖ ∧
        |deriv (T.profile F side p) t - deriv (T.profile F side p') t| ≤ A * ‖p-p'‖ := by
  obtain ⟨K, hK, _, hProfile⟩ := T.profile_bounds F
  have hRegion : IsCompact (stationCellRegion u y r) :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  have hConvex : Convex ℝ (stationCellRegion u y r) :=
    (convex_closedBall _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have hSide (side : Bool) :
      ∃ A > (0 : ℝ), ∀ p, p ∈ stationCellRegion u y r →
        ∀ p', p' ∈ stationCellRegion u y r → ∀ t : ℝ,
          |T.profile F side p t - T.profile F side p' t| ≤ A * ‖p-p'‖ ∧
          |deriv (T.profile F side p) t - deriv (T.profile F side p') t| ≤ A * ‖p-p'‖ := by
    let f (q : StationCellPlace × ℝ) := T.profile F side q.1 q.2
    let d : StationCellPlace × ℝ := (0, 1)
    obtain ⟨hSupport, hSmooth, _⟩ := hProfile side
    have hDeriv (p) (hp : p ∈ stationCellRegion u y r) (t : ℝ) :
        deriv (T.profile F side p) t = fderiv ℝ f (p,t) d := by
      have hLine : HasDerivAt (fun x : ℝ => (p,x)) d t :=
        (hasDerivAt_const t p).prodMk (hasDerivAt_id t)
      have hf : HasFDerivAt f (fderiv ℝ f (p,t)) (p,t) :=
        ((hSmooth p hp t).differentiableAt (by simp)).hasFDerivAt
      exact (hf.comp_hasDerivAt t hLine).deriv
    have hPair (q : StationCellPlace × ℝ) (hq : q ∈ stationCellRegion u y r ×ˢ K) :
        ContDiffAt ℝ 1 (fun z => (f z, fderiv ℝ f z d)) q := by
      have h := hSmooth q.1 hq.1 q.2
      have hFirst : ContDiffAt ℝ 1 f q := h.of_le (by simp)
      have hSecond : ContDiffAt ℝ 1 (fderiv ℝ f) q := h.fderiv_right (by simp)
      exact hFirst.prodMk (hSecond.clm_apply contDiffAt_const)
    obtain ⟨A, hA, hLip⟩ := stationVary_lipschitz hRegion hConvex hK hPair
    refine ⟨A, hA, ?_⟩
    intro p hp p' hp' t
    by_cases ht : t ∈ K
    · have hBoth :
          max |T.profile F side p t - T.profile F side p' t|
            |deriv (T.profile F side p) t - deriv (T.profile F side p') t| ≤ A * ‖p-p'‖ := by
        simpa only [hDeriv p hp t, hDeriv p' hp' t, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
          Real.norm_eq_abs] using (hLip p hp p' hp' t ht)
      exact ⟨(le_max_left _ _).trans hBoth, (le_max_right _ _).trans hBoth⟩
    · have hZero (z) (hz : z ∈ stationCellRegion u y r) :
          T.profile F side z t = 0 ∧ deriv (T.profile F side z) t = 0 := by
        have hOutside : (z,t) ∉ tsupport f := fun h => ht (hSupport h)
        have hValue : f (z,t) = 0 := image_eq_zero_of_notMem_tsupport hOutside
        refine ⟨hValue, ?_⟩
        rw [hDeriv z hz t, fderiv_of_notMem_tsupport ℝ hOutside, zero_apply]
      rw [(hZero p hp).1, (hZero p' hp').1, (hZero p hp).2, (hZero p' hp').2, sub_self, abs_zero]
      exact ⟨mul_nonneg hA.le (norm_nonneg _), mul_nonneg hA.le (norm_nonneg _)⟩
  choose A hA hLip using hSide
  refine ⟨max (A false) (A true), (hA false).trans_le (le_max_left _ _), ?_⟩
  intro side p hp p' hp' t
  have hBound : A side ≤ max (A false) (A true) := by
    cases side
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h := hLip side p hp p' hp' t
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hBound (norm_nonneg _)),
    h.2.trans (mul_le_mul_of_nonneg_right hBound (norm_nonneg _))⟩

/-- The same constant bounds row variation at every resolution. The
spatial derivative carries one inverse cell width. -/
theorem StationCellChoice.row_vary {I : Band}
    (hI : StationCellPatch b y r I) {w : ℝ} (hw : 0 < w) :
    ∃ L > (0:ℝ), ∀ {N : ℕ}, 0 < N → ∀ θ ∈ Metric.closedBall u r,
      ∀ φ ∈ Metric.closedBall u r, ∀ J : Cell, J.range ⊆ I.range →
      J.upper - J.lower = w * (b/N) → ∀ v : Bool → ℝ, ∀ s : ℝ,
      let f := T.row F θ J v
      let g := T.row F φ J v
      let q := Real.sqrt ((v false)^2+(v true)^2)
      |f s - g s| ≤ L * ‖θ-φ‖ * q ∧
      |deriv f s - deriv g s| ≤ L * N * ‖θ-φ‖ * q := by
  obtain ⟨A, hA, hProfile⟩ := stationVaryRow_profile T F
  let L := (2*A) * max 1 (w*b)⁻¹
  have hTwo : 0 ≤ 2*A := by positivity
  have hBase : 2*A ≤ L := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_max_left 1 (w*b)⁻¹) hTwo
  have hScaled : (2*A) * (w*b)⁻¹ ≤ L :=
    mul_le_mul_of_nonneg_left (le_max_right 1 (w*b)⁻¹) hTwo
  refine ⟨L, (show 0 < 2*A by positivity).trans_le hBase, ?_⟩
  intro N hN θ hθ φ hφ J hJ hWidth v s f g q
  let d := J.upper - J.lower
  let t := (s - J.center) / d
  let p := stationCellCoord b θ J
  let p' := stationCellCoord b φ J
  have hDistance : ‖p-p'‖ = ‖θ-φ‖ := by
    rw [Prod.norm_def, show (p-p').1 = θ-φ from rfl,
      show (p-p').2 = 0 by simp [p, p', stationCellCoord], norm_zero,
      max_eq_left (norm_nonneg _)]
  have hSide (side : Bool) := hProfile side p (hI.coord hθ hJ) p' (hI.coord hφ hJ) t
  simp only [hDistance] at hSide
  have hCoeff (side : Bool) : |v side| ≤ q := by
    apply Real.abs_le_sqrt
    cases side
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have hCombine (a a' : Bool → ℝ)
      (ha : ∀ side, |a side - a' side| ≤ A * ‖θ-φ‖) :
      |(v false * a false + v true * a true) - (v false * a' false + v true * a' true)| ≤
        (2*A) * ‖θ-φ‖ * q := by
    have hTerm (side : Bool) : |v side * (a side - a' side)| ≤ q * (A * ‖θ-φ‖) := by
      rw [abs_mul]
      exact mul_le_mul (hCoeff side) (ha side) (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [show (v false * a false + v true * a true) - (v false * a' false + v true * a' true) =
        v false * (a false - a' false) + v true * (a true - a' true) by ring]
    calc
      _ ≤ |v false * (a false - a' false)| + |v true * (a true - a' true)| := abs_add_le _ _
      _ ≤ q * (A * ‖θ-φ‖) + q * (A * ‖θ-φ‖) := add_le_add (hTerm false) (hTerm true)
      _ = _ := by ring
  let P (z : StationCellPlace) (x : ℝ) :=
    v false * T.profile F false z x + v true * T.profile F true z x
  have hPlace (η : ℝ × ℝ) : T.row F η J v = stationCellScale J.center d (P (stationCellCoord b η J)) := by
    let z := stationCellCoord b η J
    change stationCellScale (b*z.2.1) (b*z.2.2) (P z) = _
    rw [show b*z.2.1 = J.center from mul_div_cancel₀ _ hI.positive.ne',
      show b*z.2.2 = d from mul_div_cancel₀ _ hI.positive.ne']
  have hSmooth (z : StationCellPlace) (side : Bool) : ContDiff ℝ ∞ (T.profile F side z) :=
    (stationCellMix_smooth F.test F.smooth (T.weight side z)).1
  have hDeriv (η : ℝ × ℝ) :
      let z := stationCellCoord b η J
      deriv (T.row F η J v) s = d⁻¹ *
        (v false * deriv (T.profile F false z) t + v true * deriv (T.profile F true z) t) := by
    intro z
    have hP : ContDiff ℝ ∞ (P z) :=
      (contDiff_const.mul (hSmooth z false)).add (contDiff_const.mul (hSmooth z true))
    have hD (side : Bool) :=
      (((hSmooth z side).differentiable (by simp) t).hasDerivAt.const_mul (v side))
    rw [hPlace η, stationCellScale_deriv _ _ _ hP]
    exact congrArg (d⁻¹ * ·) ((hD false).add (hD true)).deriv
  have hInv : d⁻¹ = (N : ℝ) * (w*b)⁻¹ := by
    change (J.upper - J.lower)⁻¹ = _
    rw [hWidth, ← mul_div_assoc, inv_div, div_eq_mul_inv]
  have hNReal : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hInvNonneg : 0 ≤ d⁻¹ := by
    rw [hInv]
    exact mul_nonneg hNReal (inv_nonneg.mpr (mul_pos hw hI.positive).le)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  constructor
  · change |T.row F θ J v s - T.row F φ J v s| ≤ _
    rw [hPlace θ, hPlace φ]
    exact (hCombine (fun side => T.profile F side p t) (fun side => T.profile F side p' t)
      (fun side => (hSide side).1)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBase (norm_nonneg _)) hq)
  · change |deriv (T.row F θ J v) s - deriv (T.row F φ J v) s| ≤ _
    rw [hDeriv θ, hDeriv φ, ← mul_sub, abs_mul, abs_of_nonneg hInvNonneg]
    calc
      _ ≤ d⁻¹ * ((2*A) * ‖θ-φ‖ * q) :=
        mul_le_mul_of_nonneg_left
          (hCombine (fun side => deriv (T.profile F side p) t)
            (fun side => deriv (T.profile F side p') t) (fun side => (hSide side).2)) hInvNonneg
      _ = ((2*A) * (w*b)⁻¹) * N * ‖θ-φ‖ * q := by rw [hInv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hScaled hNReal) (norm_nonneg _)) hq

end QG.Scalar.Measurements.Stations
