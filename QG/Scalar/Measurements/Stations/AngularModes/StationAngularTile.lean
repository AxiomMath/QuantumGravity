import QG.Scalar.Measurements.Stations.AngularModes.StationAngularChart
import QG.ScalarModel.FaceInverse

/-! Closed coordinate rectangles inside the open station disks. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

set_option autoImplicit false

/-- The angular parametrization is continuous on the full height–azimuth plane. -/
theorem stationAngularPoint_continuous (d : ℝ) :
    Continuous (fun p : ℝ × ℝ => stationAngularPoint d p.1 p.2) := by
  have hCoords : Continuous (fun p : ℝ × ℝ =>
      (![d * Real.sqrt (1-p.1^2) * Real.cos p.2,
         d * Real.sqrt (1-p.1^2) * Real.sin p.2, p.1] : Fin 3 → ℝ)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hCoords

private theorem stationDisk_exists_unit_nonzero_first (O : Disk) :
    ∃ n ∈ O.region, ‖n‖ = 1 ∧ n 0 ≠ 0 := by
  by_cases hCenter : O.center 0 = 0
  · let g (t : ℝ) : Space3 := O.center + t • axis 0
    let n (t : ℝ) : Space3 := ‖g t‖⁻¹ • g t
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hg₀ : g 0 = O.center := by simp [g]
    have hNorm₀ : ‖g 0‖ ≠ 0 := by rw [hg₀, O.unit]; norm_num
    have hn : ContinuousAt n 0 := (hg.continuousAt.norm.inv₀ hNorm₀).smul hg.continuousAt
    have hn₀ : n 0 = O.center := by simp only [n, hg₀, O.unit, inv_one, one_smul]
    have hRegion : n ⁻¹' O.region ∈ 𝓝 (0 : ℝ) := hn (by
      rw [hn₀]
      exact Metric.ball_mem_nhds _ O.small.1)
    obtain ⟨η, hη, hBall⟩ := Metric.mem_nhds_iff.mp hRegion
    let t := η/2
    have ht : 0 < t := half_pos hη
    have htBall : t ∈ Metric.ball (0 : ℝ) η := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
      exact half_lt_self hη
    have hAxis : g t 0 = t := by simp [g, hCenter, axis]
    have hgNe : g t ≠ 0 := by
      intro he
      exact ht.ne' (by simpa only [he, WithLp.ofLp_zero, Pi.zero_apply] using hAxis.symm)
    have hNorm := norm_ne_zero_iff.mpr hgNe
    refine ⟨n t, hBall htBall, ?_, ?_⟩
    · change ‖(‖g t‖⁻¹ • g t)‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hNorm]
    · change ‖g t‖⁻¹ * g t 0 ≠ 0
      rw [hAxis]
      exact mul_ne_zero (inv_ne_zero hNorm) ht.ne'
  · exact ⟨O.center, Metric.mem_ball_self O.small.1, O.unit, hCenter⟩

/-- Each station disk contains a closed ray box centred at radius one, with
height and azimuth strictly inside their chart intervals. -/
theorem stationAngularTile (O : Disk) :
    ∃ (d z φ : ℝ), d^2 = 1 ∧ ∃ δ ∈ Set.Ioo (0:ℝ) 1,
      ∀ (r x y : ℝ), |r-1| ≤ δ → |x-z| ≤ δ → |y-φ| ≤ δ →
      x ∈ Set.Ioo (-1:ℝ) 1 ∧ y ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) ∧
        r • stationAngularPoint d x y ∈ O.region := by
  obtain ⟨n, hRegion, hUnit, hFirst⟩ := stationDisk_exists_unit_nonzero_first O
  obtain ⟨d, hd, hSign⟩ : ∃ d : ℝ, d^2 = 1 ∧ 0 < d*n 0 := by
    rcases lt_or_gt_of_ne hFirst with hNeg | hPos
    · exact ⟨-1, by norm_num, by linarith only [hNeg]⟩
    · exact ⟨1, by norm_num, by rwa [one_mul]⟩
  let p := stationAngularCoord n
  have hp₀ : p 0 = 1 := hUnit
  obtain ⟨hp, hRay⟩ := stationAngularCoord_ray hd hSign
  have hz : p 1 ∈ Set.Ioo (-1:ℝ) 1 := hp.2.1
  have hφ : p 2 ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) := hp.2.2
  have hPoint : stationAngularPoint d (p 1) (p 2) = n := by
    change p 0 • stationAngularPoint d (p 1) (p 2) = n at hRay
    simpa only [hp₀, one_smul] using hRay
  let G (q : ℝ × ℝ × ℝ) : Space3 := q.1 • stationAngularPoint d q.2.1 q.2.2
  have hG : Continuous G :=
    continuous_fst.smul ((stationAngularPoint_continuous d).comp continuous_snd)
  let U : Set (ℝ × ℝ × ℝ) :=
    {q | q.2.1 ∈ Set.Ioo (-1:ℝ) 1 ∧ q.2.2 ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) ∧
      G q ∈ O.region}
  have hU : IsOpen U :=
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).inter
      ((isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)).inter
        (Metric.isOpen_ball.preimage hG))
  let q₀ : ℝ × ℝ × ℝ := (1, p 1, p 2)
  have hq₀ : q₀ ∈ U := ⟨hz, hφ, by simpa only [q₀, G, one_smul, hPoint] using hRegion⟩
  obtain ⟨η, hη, hSubset⟩ := Metric.isOpen_iff.mp hU q₀ hq₀
  let δ := min (η/2) (1/2)
  have hδ : δ ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨lt_min (half_pos hη) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hδη : δ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  refine ⟨d, p 1, p 2, hd, δ, hδ, ?_⟩
  intro r x y hr hx hy
  change (r, x, y) ∈ U
  apply hSubset
  simp only [Metric.mem_ball, q₀, Prod.dist_eq, Real.dist_eq, max_lt_iff]
  exact ⟨hr.trans_lt hδη, hx.trans_lt hδη, hy.trans_lt hδη⟩


end QG.Scalar.Measurements.Stations
