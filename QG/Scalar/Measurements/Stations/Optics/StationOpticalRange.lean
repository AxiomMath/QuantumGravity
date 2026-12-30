import QG.Scalar.Measurements.Stations.Cells.StationCellConformal

/-! Uniform bounds for the conformal endpoints of the station band. -/

noncomputable section

open Set QG.ScalarModel.Null QG.Canonical.StationPlacement

set_option autoImplicit false

namespace QG.Scalar.Measurements.Stations

/-- On the compact parameter box, the lower conformal endpoint has a
positive minimum and the upper endpoint leaves room for a fixed strip. -/
theorem StationCellCore.Analytic.opticalRange {Z : StationCellCore} {U : Set StationCellPoint}
    {G b y r : ℝ} {u : ℝ × ℝ} {I : Band} (h : Z.Analytic U)
    (hT : Set.MapsTo (stationCellParam G b) (stationCellRegion u y r) U)
    (hI : StationCellPatch b y r I)
    (hIn : ∀ θ ∈ Metric.closedBall u r, ∀ s ∈ Icc I.A I.B, Z.conformal G b θ s ∈ Ioo 0 b) :
    ∃ l > (0:ℝ), ∃ a ∈ Ico (0:ℝ) b, l < b-a ∧
      ∃ R ≥ (1:ℝ), ∀ B ≥ R, ∀ θ ∈ Metric.closedBall u r,
        B⁻¹ ≤ Z.conformal G b θ I.A ∧ Z.conformal G b θ I.B ≤ a := by
  let K := Metric.closedBall u r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hr : 0 ≤ r := (mul_nonneg_iff_of_pos_left hI.positive).mp
    ((mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) I.inside.1.le).trans hI.narrow)
  have hNonempty : K.Nonempty := ⟨u,Metric.mem_closedBall_self hr⟩
  have hAB : I.A ≤ I.B := by
    change I.center - I.width ≤ I.center + I.width
    linarith only [I.inside.1]
  have hA : I.A ∈ Icc I.A I.B := left_mem_Icc.mpr hAB
  have hB : I.B ∈ Icc I.A I.B := right_mem_Icc.mpr hAB
  have hContinuous (s : ℝ) (hs : s ∈ Icc I.A I.B) :
      ContinuousOn (fun θ => Z.conformal G b θ s) K := by
    let site (θ : ℝ × ℝ) : StationCellAxis := ((θ.2,b,Real.sqrt (θ.1/(Real.pi*G))),s/b)
    have hSite : Continuous site := by unfold site; fun_prop
    intro θ hθ
    have hRegular : Z.Regular (site θ) := h.conformal_regular hT hI hθ s hs
    exact (hRegular.radius.continuousAt.comp hSite.continuousAt).continuousWithinAt
  obtain ⟨θlo,hlo,hMin⟩ := hK.exists_isMinOn hNonempty (hContinuous I.A hA)
  obtain ⟨θhi,hhi,hMax⟩ := hK.exists_isMaxOn hNonempty (hContinuous I.B hB)
  let m := Z.conformal G b θlo I.A
  let a := Z.conformal G b θhi I.B
  have hm : 0 < m := (hIn θlo hlo I.A hA).1
  have ha : a ∈ Ioo 0 b := hIn θhi hhi I.B hB
  have hGap : 0 < b-a := sub_pos.mpr ha.2
  let R := max 1 m⁻¹
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨(b-a)/2,half_pos hGap,a,⟨ha.1.le,ha.2⟩,half_lt_self hGap,R,hR,?_⟩
  intro B hB' θ hθ
  have hBPos : 0 < B := zero_lt_one.trans_le (hR.trans hB')
  have hInv : B⁻¹ ≤ m := (inv_le_comm₀ hBPos hm).mpr ((le_max_right 1 m⁻¹).trans hB')
  exact ⟨hInv.trans (hMin hθ),hMax hθ⟩

end QG.Scalar.Measurements.Stations
