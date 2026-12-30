import QG.Scalar.Measurements.Stations.Cells.StationCellConformal
import QG.Scalar.Measurements.Stations.Cells.StationCellJets
import QG.Scalar.Measurements.Stations.Cells.StationCellResidual
import Mathlib.Algebra.Polynomial.BigOperators

/-! The placed launch trace and its polynomial family of conformal face jets. -/

noncomputable section

open Set QG.ScalarModel.Null QG.Canonical.StationPlacement
open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem launchJets_transverse_polynomial (W : StationCellWave)
    (f : ℝ → ℝ) (j : ℕ) (ξ : ℝ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ j ∧ ∀ a, W.transverse f a j ξ = P.eval a := by
  let P : Polynomial ℝ := ∑ k ∈ Finset.range (j+1),
    Polynomial.C (W.jet f j k ξ / W.width^j) * Polynomial.X^k
  refine ⟨P, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  · intro a
    simp only [StationCellWave.transverse, StationCellWave.evalJet, P, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- The chosen affine cell supplies the entire angular family on its
conformal image, with the same zeroth trace on the full band. -/
theorem StationCellChoice.launchJets {C : StationCellCore} {U : Set StationCellPoint}
    {G b y r : ℝ} {u θ : ℝ × ℝ} {n : ℕ} {B : StationCellBasis n} {I : Band}
    (T : StationCellChoice (stationCellMatrix 9 C.wave B) U G b u y r)
    (h : C.Analytic U) (hI : StationCellPatch b y r I) (hθ : θ ∈ Metric.closedBall u r)
    {J : Cell} (hJ : J.range ⊆ I.range) (hMid : J.lower + J.upper = 2*J.center) (s : Bool) :
    let X := C.conformal G b θ
    let p := stationCellParam G b (θ,0,0)
    ∃ F : ℝ → ℕ → ℝ → ℝ,
      (∀ a, ∀ j ≤ 9, ContDiff ℝ ∞ (F a j) ∧ tsupport (F a j) ⊆ Ioo (X J.lower) (X J.upper)) ∧
      (∀ j ≤ 9, ∀ x, ∃ P : Polynomial ℝ, P.natDegree ≤ 9 ∧ ∀ a, F a j x = P.eval a) ∧
      (∀ a, ∀ t ∈ Icc I.A I.B, F a 0 (X t) = T.placed B s (stationCellCoord b θ J) t) ∧
      ∀ a, ∀ j < 9, ∀ x, 2 * deriv (F a (j+1)) x + deriv (deriv (F a j)) x =
        stationCellForce (C.potential p a) (F a) j x := by
  intro X p
  let q := stationCellCoord b θ J
  let pJ := stationCellParam G b q
  let f := T.profile B s q
  let w := J.upper-J.lower
  have hOrder := J.ordered.1.trans J.ordered.2
  have hw : 0 < w := sub_pos.mpr hOrder
  have hq := hI.coord hθ hJ
  have hqWidth : 0 < q.2.2 := div_pos hw hI.positive
  have hpJ : pJ ∈ U := T.inside hq
  have hpWidth : 0 < pJ.2 := hqWidth
  have hCenter : b*q.2.1 = J.center := mul_div_cancel₀ _ hI.positive.ne'
  have hWidth : b*q.2.2 = w := mul_div_cancel₀ _ hI.positive.ne'
  have hCoord (ξ : ℝ) : C.coordinate pJ ξ = X (J.center+w*ξ) :=
    C.coordinate_conformal G hI.positive θ J ξ
  have hLower : J.center+w*(-(1/2):ℝ) = J.lower := by dsimp [w]; linarith
  have hUpper : J.center+w*(1/2:ℝ) = J.upper := by dsimp [w]; linarith
  choose F hF using fun a => T.jets h (q := q) hq hqWidth s a
  have hSupp (a : ℝ) (j : ℕ) (hj : j ≤ 9) :
      tsupport (F a j) ⊆ Ioo (X J.lower) (X J.upper) := by
    have hjSupport := (hF a).support j hj
    change tsupport (F a j) ⊆ Ioo (C.coordinate pJ (-(1/2))) (C.coordinate pJ (1/2))
      at hjSupport
    simpa only [hCoord, hLower, hUpper] using hjSupport
  have hImage : C.coordinate pJ '' StationCellInterval = Icc (X J.lower) (X J.upper) := by
    simpa only [hCoord, hLower, hUpper] using stationCellImage (h.increasing hpJ hpWidth)
  refine ⟨F, fun a j hj => ⟨(hF a).smooth j hj, hSupp a j hj⟩, ?_, ?_, ?_⟩
  · intro j hj x
    by_cases hx : x ∈ Icc (X J.lower) (X J.upper)
    · rw [← hImage] at hx
      obtain ⟨ξ, hξ, rfl⟩ := hx
      obtain ⟨P, hDegree, hEval⟩ := launchJets_transverse_polynomial (C.wave pJ) f j ξ
      exact ⟨P, hDegree.trans hj, fun a => ((hF a).read j hj ξ hξ).trans (hEval a)⟩
    · refine ⟨0, by simp, fun a => ?_⟩
      rw [Polynomial.eval_zero]
      exact image_eq_zero_of_notMem_tsupport fun hx' => hx (Ioo_subset_Icc_self (hSupp a j hj hx'))
  · intro a t ht
    by_cases htCell : t ∈ J.range
    · let ξ := (t-J.center)/w
      have hξ : ξ ∈ StationCellInterval := by
        change -(1/2:ℝ) ≤ (t-J.center)/w ∧ (t-J.center)/w ≤ 1/2
        rw [le_div_iff₀ hw, div_le_iff₀ hw]
        constructor <;> linarith only [hLower, hUpper, htCell.1, htCell.2]
      have hAffine : J.center+w*ξ = t := by
        dsimp only [ξ]
        rw [mul_div_cancel₀ _ hw.ne']
        ring
      have hTrace := (hF a).trace ξ hξ
      rw [hCoord, hAffine] at hTrace
      change F a 0 (X t) = stationCellScale (b*q.2.1) (b*q.2.2) f t
      rw [hCenter, hWidth]
      exact hTrace
    · obtain ⟨_, _, hSecant⟩ := h.conformal_bound T.inside hI
      have hIncreasing : StrictMonoOn X (Icc I.A I.B) :=
        fun x hx z hz hxz => sub_pos.mp (hSecant θ hθ x hx z hz hxz).1
      have hLo : J.lower ∈ Icc I.A I.B :=
        Ioo_subset_Icc_self (hJ (left_mem_Icc.mpr hOrder.le))
      have hHi : J.upper ∈ Icc I.A I.B :=
        Ioo_subset_Icc_self (hJ (right_mem_Icc.mpr hOrder.le))
      have hOff : X t ∉ Ioo (X J.lower) (X J.upper) := by
        intro hXt
        by_cases hLeft : J.lower ≤ t
        · have hRight : J.upper < t := lt_of_not_ge (fun hRight => htCell ⟨hLeft,hRight⟩)
          exact not_lt_of_ge (hIncreasing hHi ht hRight).le hXt.2
        · exact not_lt_of_ge (hIncreasing ht hLo (lt_of_not_ge hLeft)).le hXt.1
      have hPair := hI.pair T B hθ hJ hMid (B := 7*b/8+1) (lt_add_of_pos_right _ zero_lt_one)
      exact (image_eq_zero_of_notMem_tsupport fun hx => hOff (hSupp a 0 (by decide) hx)).trans
        (image_eq_zero_of_notMem_tsupport fun hx => htCell (Ioo_subset_Icc_self ((hPair.1 s).2.1 hx))).symm
  · intro a j hj x
    exact (hF a).wave h hpJ hpWidth hj x

end QG.Scalar.Measurements.Stations
