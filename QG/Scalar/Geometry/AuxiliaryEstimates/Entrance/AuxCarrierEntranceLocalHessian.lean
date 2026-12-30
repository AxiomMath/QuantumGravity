import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFirstDecay

/-! Uniform local Lebesgue L⁴ Hessian prices on the entire ball used
for the next interior estimate. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical QG.Geometry
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cutoff_eqOnJets from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceNestedCutoff
open private lpNorm_norm_sum_le from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCutoffLp

/-- The restricted L⁴ norm of the sum of the absolute Cartesian Hessian
entries on the ball containing the interior cutoff sequence. -/
def auxiliaryLocalHessianL4 (a : Aux) (z : Space3) : ℝ :=
  lpNorm (fun y => ∑ l : (AuxiliarySlot × Axis) × Axis,
    ‖partialD (partialD (auxiliarySlot a l.1.1) l.1.2) l.2 y‖) 4
      (volume.restrict (closedBall z (1 / 4)))

private theorem norm_center_lower {z c : Space3} {η : ℝ} (hz : η + 1 / 4 ≤ ‖z‖)
    (hc : c ∈ closedBall (0 : Space3) (1 / 4)) : η ≤ ‖z + c‖ := by
  have hn := norm_sub_le (z+c) c
  rw [add_sub_cancel_right] at hn
  linarith [mem_closedBall_zero_iff.mp hc]

/-- The same finite covering works on every translated ball in a shell
once its center is a quarter unit farther out than the cutoff centers. -/
theorem exists_auxiliaryLocalHessianL4_le : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {a : Aux} (_ha : ∀ j, ContDiff ℝ 2 (auxiliarySlot a j)) {C η : ℝ}
      (z : Space3), η + 1 / 4 ≤ ‖z‖ →
      (∀ w : Space3, η ≤ ‖w‖ →
        auxiliaryHessianL4 (cutAux (entranceBallCutoff w 0) a) ≤ C) →
      auxiliaryLocalHessianL4 a z ≤ K * C := by
  classical
  obtain ⟨s,hs,hFin,hCover⟩ := (isCompact_closedBall (0 : Space3) (1 / 4)).finite_cover_balls
    (e := 1 / 8) (by norm_num)
  let I := hFin.toFinset
  refine ⟨I.card, by positivity, ?_⟩
  intro a ha C η z hz hCut
  let U := closedBall z (1 / 4)
  let f (l : (AuxiliarySlot × Axis) × Axis) : Function3 :=
    partialD (partialD (auxiliarySlot a l.1.1) l.1.2) l.2
  let g (c : Space3) (l : (AuxiliarySlot × Axis) × Axis) : Function3 :=
    partialD (partialD (auxiliarySlot (cutAux (entranceBallCutoff (z+c) 0) a) l.1.1) l.1.2) l.2
  let G (c : Space3) : Function3 := fun y => ∑ l, ‖g c l y‖
  have hG (c : Space3) (l : (AuxiliarySlot × Axis) × Axis) : MemLp (g c l) 4 volume := by
    have hf : ContDiff ℝ 2 (auxiliarySlot (cutAux (entranceBallCutoff (z+c) 0) a) l.1.1) := by
      rw [auxiliarySlot_cutAux]
      exact ((entranceBallCutoff_smooth (z+c) 0).of_le (by simp)).mul (ha l.1.1)
    have hK : HasCompactSupport (auxiliarySlot (cutAux (entranceBallCutoff (z+c) 0) a) l.1.1) := by
      rw [auxiliarySlot_cutAux]
      exact (entranceBallCutoff_compact (z+c) 0).mul_right
    exact (partialD_continuous (partialD_smooth (m := 1) hf l.1.2) l.2).memLp_of_hasCompactSupport
      ((hK.fderiv_apply ℝ (axis l.1.2)).fderiv_apply ℝ (axis l.2))
  have hmG (c : Space3) : MemLp (G c) 4 volume := by
    change MemLp (fun y => ∑ l, ‖g c l y‖) 4 volume
    rw [show (fun y => ∑ l, ‖g c l y‖) = ∑ l, fun y => ‖g c l y‖ by
      funext y
      rw [Finset.sum_apply]]
    exact memLp_finsetSum' _ fun l _ => (hG c l).norm
  let F : Function3 := fun y => ∑ c ∈ I, G c y
  have hmF : MemLp F 4 volume := by
    rw [show F = ∑ c ∈ I, G c by funext y; rw [Finset.sum_apply]]
    exact memLp_finsetSum' _ fun c _ => hmG c
  have hMajor (y : Space3) : ‖U.indicator (fun y => ∑ l, ‖f l y‖) y‖ ≤ F y := by
    by_cases hy : y ∈ U
    · have hy' : y-z ∈ closedBall (0 : Space3) (1 / 4) := by
        rw [mem_closedBall_zero_iff]
        simpa only [dist_eq_norm] using (mem_closedBall.mp hy)
      obtain ⟨c,hc⟩ := mem_iUnion.mp (hCover hy')
      obtain ⟨hcs,hBall⟩ := mem_iUnion.mp hc
      have hcI : c ∈ I := hFin.mem_toFinset.mpr hcs
      have hNear : y ∈ ball (z+c) (1 / 8) := by
        rw [mem_ball, dist_eq_norm, show y - (z+c) = (y-z)-c by abel]
        simpa only [dist_eq_norm] using (mem_ball.mp hBall)
      have hOne : entranceBallCutoff (z+c) 0 =ᶠ[𝓝 y] 1 := by
        filter_upwards [isOpen_ball.mem_nhds hNear] with y' hy'
        exact entranceBallCutoff_zero_eq_one (z+c) hy'
      have hEq (l : (AuxiliarySlot × Axis) × Axis) : g c l y = f l y :=
        (cutoff_eqOnJets a hOne l.1.1).2.2 l.2 l.1.2
      rw [indicator_of_mem hy, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      have hImage : (∑ l, ‖f l y‖) = G c y := by simp only [G, hEq]
      rw [hImage]
      exact Finset.single_le_sum (f := fun p => G p y)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hcI
    · rw [indicator_of_notMem hy, norm_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  change lpNorm (fun y => ∑ l, ‖f l y‖) 4 (volume.restrict U) ≤ _
  rw [← toReal_eLpNorm, ← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall.nullMeasurableSet,
    toReal_eLpNorm]
  refine (lpNorm_mono_real hmF hMajor).trans ?_
  have hSum : lpNorm F 4 volume ≤ ∑ c ∈ I, lpNorm (G c) 4 volume := by
    change lpNorm (fun y => ∑ c ∈ I, G c y) 4 volume ≤ _
    rw [show (fun y => ∑ c ∈ I, G c y) = ∑ c ∈ I, G c by funext y; rw [Finset.sum_apply]]
    exact lpNorm_sum_le (fun c _ => hmG c) (by norm_num)
  refine (hSum.trans (Finset.sum_le_sum fun c hc => ?_)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  exact (lpNorm_norm_sum_le (g c) 4 (by norm_num) (hG c)).trans
    (hCut (z+c) (norm_center_lower hz (hs (hFin.mem_toFinset.mp hc))))

/-- The sharp cutoff Hessian estimate yields the same price on every
entire rescaled ball centered on the unit sphere. -/
theorem CarrierEntranceSlice.sharp_local_hessian_L4_of_value
    {c : Constants} {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
    (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u) (t : ℝ)
    (ha : ∀ j, ContDiff ℝ ∞ (auxiliarySlot (a t) j))
    {R₀ C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hVal : ∀ (x : Space3), R₀ ≤ ‖x‖ → ∀ j, ‖auxiliarySlot (a t) j x‖ ≤ C₀ / ‖x‖) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ (r : ℝ) (z : Space3), R ≤ r → 1 ≤ ‖z‖ →
      auxiliaryLocalHessianL4 (dilatedAux (a t) r) z ≤ C / r := by
  obtain ⟨R,C,hR,hC,hCut⟩ := E.annular_hessian_L4_of_value hu t ha hC₀ hVal
  obtain ⟨K,hK,hCover⟩ := exists_auxiliaryLocalHessianL4_le
  refine ⟨R,K * C,hR,by positivity,fun r z hr hz => ?_⟩
  have hb (j : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot (dilatedAux (a t) r) j) := by
    rw [funext (auxiliarySlot_dilatedAux _ _ _)]
    exact ((ha j).of_le (by simp)).comp (contDiff_id.const_smul r)
  exact (hCover hb (η := 3 / 4) z (by linarith) (fun w hw => hCut r w hr hw)).trans_eq (by ring)

end QG.Scalar.Geometry.AuxiliaryPrice
