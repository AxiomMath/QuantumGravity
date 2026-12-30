import QG.Scalar.Measurements.Stations.Cells.StationCellScaledJets
import QG.Scalar.Measurements.Stations.Cells.StationCellConformal

/-! Extend the conformal read of the row jets to the full affine band. -/

noncomputable section

open Set QG.ScalarModel.Null QG.Canonical.StationPlacement
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {C : StationCellCore} {U : Set StationCellPoint} {G b y r : ℝ}
  {u : ℝ × ℝ} {n d : ℕ} {B : StationCellBasis n} {I : Band}
  (T : StationCellChoice (stationCellMatrix d C.wave B) U G b u y r)

/-- The row jets are supported between the conformal endpoints of the
cell, satisfy the physical wave relation, and read the row on the entire band. -/
theorem StationCellChoice.conformal_jets (h : C.Analytic U)
    (hI : StationCellPatch b y r I) {w : ℝ} (hw : 0 < w) :
    ∃ A : Fin (d+1) → ℕ → ℝ, (∀ j l, 0 < A j l) ∧
    ∀ {N : ℕ}, 0 < N → ∀ θ ∈ Metric.closedBall u r, ∀ J : Cell,
      J.range ⊆ I.range → J.lower + J.upper = 2*J.center →
      J.upper - J.lower = w * (b/N) →
    ∀ v : Bool → ℝ, ∀ m ≥ (0:ℝ),
      let X := C.conformal G b θ
      let p := stationCellParam G b (θ,0,0)
      ∃ F : ℕ → ℝ → ℝ, (∀ j ≤ d, ContDiff ℝ ∞ (F j)) ∧
        (∀ j ≤ d, tsupport (F j) ⊆ Set.Ioo (X J.lower) (X J.upper)) ∧
        (∀ s ∈ Set.Icc I.A I.B, F 0 (X s) = T.row B θ J v s) ∧
        (∀ j < d, ∀ x : ℝ, 2 * deriv (F (j+1)) x + deriv (deriv (F j)) x =
          stationCellForce (C.potential p (m*(m+1))) F j x) ∧
        ∀ j : Fin (d+1), ∀ l x, |iteratedDeriv l (F j.val) x| ≤
          A j l * (N:ℝ)^(j.val+l) * (1+m/N)^(2*j.val) *
            Real.sqrt ((v false)^2+(v true)^2) := by
  obtain ⟨A, hA, hScaled⟩ := T.scaled_jets h hI hw
  obtain ⟨_, _, hSecant⟩ := h.conformal_bound T.inside hI
  refine ⟨A, hA, ?_⟩
  intro N hN θ hθ J hJ hMid hWidth v m hm X p
  obtain ⟨F, hSmooth, hSupport, hTrace, hWave, hBound⟩ :=
    hScaled hN θ hθ J hJ hWidth v m hm
  have hLower : J.center + (J.upper-J.lower) * (-(1/2):ℝ) = J.lower := by
    linarith only [hMid]
  have hUpper : J.center + (J.upper-J.lower) * (1/2:ℝ) = J.upper := by
    linarith only [hMid]
  have hConformalSupport (j : ℕ) (hj : j ≤ d) :
      tsupport (F j) ⊆ Ioo (X J.lower) (X J.upper) := by
    simpa only [C.coordinate_conformal G hI.positive, hLower, hUpper] using hSupport j hj
  refine ⟨F, hSmooth, hConformalSupport, ?_, hWave, hBound⟩
  intro s hs
  have hOrder := J.ordered.1.trans J.ordered.2
  by_cases hsCell : s ∈ J.range
  · let ξ := (s - J.center) / (J.upper-J.lower)
    have hWidthPos := sub_pos.mpr hOrder
    have hξ : ξ ∈ StationCellInterval := by
      change -(1/2:ℝ) ≤ (s-J.center)/(J.upper-J.lower) ∧
        (s-J.center)/(J.upper-J.lower) ≤ 1/2
      rw [le_div_iff₀ hWidthPos, div_le_iff₀ hWidthPos]
      constructor <;> linarith only [hLower, hUpper, hsCell.1, hsCell.2]
    have hAffine : J.center + (J.upper-J.lower) * ξ = s := by
      dsimp only [ξ]
      rw [mul_div_cancel₀ _ hWidthPos.ne']
      ring
    simpa only [C.coordinate_conformal G hI.positive, hAffine] using hTrace ξ hξ
  · have hLo : J.lower ∈ Icc I.A I.B :=
      Ioo_subset_Icc_self (hJ (left_mem_Icc.mpr hOrder.le))
    have hHi : J.upper ∈ Icc I.A I.B :=
      Ioo_subset_Icc_self (hJ (right_mem_Icc.mpr hOrder.le))
    have hIncreasing : StrictMonoOn X (Icc I.A I.B) :=
      fun x hx z hz hxz => sub_pos.mp (hSecant θ hθ x hx z hz hxz).1
    have hOff : X s ∉ Ioo (X J.lower) (X J.upper) := by
      intro hXs
      by_cases hLeft : J.lower ≤ s
      · have hRight : J.upper < s := lt_of_not_ge (fun hRight => hsCell ⟨hLeft,hRight⟩)
        exact not_lt_of_ge (hIncreasing hHi hs hRight).le hXs.2
      · exact not_lt_of_ge (hIncreasing hs hLo (lt_of_not_ge hLeft)).le hXs.1
    have hZero : F 0 (X s) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hx => hOff (hConformalSupport 0 (Nat.zero_le _) hx)
    have hPair := hI.pair T B hθ hJ hMid (B := 7*b/8+1) (lt_add_of_pos_right _ zero_lt_one)
    have hPlaced (e : Bool) :
        tsupport (T.placed B e (stationCellCoord b θ J)) ⊆ Ioo J.lower J.upper :=
      (hPair.1 e).2.1
    have hRow : tsupport (T.row B θ J v) ⊆ Ioo J.lower J.upper := by
      unfold StationCellChoice.row
      exact (tsupport_add (fun x => v false * T.placed B false (stationCellCoord b θ J) x)
        (fun x => v true * T.placed B true (stationCellCoord b θ J) x)).trans
          (union_subset (tsupport_mul_subset_right.trans (hPlaced false))
            (tsupport_mul_subset_right.trans (hPlaced true)))
    exact hZero.trans (image_eq_zero_of_notMem_tsupport
      (fun hx => hsCell (Ioo_subset_Icc_self (hRow hx)))).symm

end QG.Scalar.Measurements.Stations
