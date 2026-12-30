import QG.Scalar.Measurements.Stations.Optics.SourceConeClock

/-! A sharper ambient speed bound on the solved singleton used to place compact launches. -/

noncomputable section
open Set Matrix QG.ScalarModel
open scoped Matrix

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Fields

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048

private theorem stationLaunchSpeed_coercive {h : Mat3}
    (hlo : (h - (2 : ℝ)⁻¹ • (1 : Mat3)).PosDef) (u : Space3) :
    ((7/10 : ℝ)*‖u‖)^2 ≤ admSpatialPair h (fun j => u j) (fun j => u j) := by
  let v : Axis → ℝ := fun j => u j
  have hnorm : v ⬝ᵥ v = ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Axis => ℝ)]
    simp only [v, dotProduct, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_congr rfl fun _ _ => (pow_two _).symm
  have hL := hlo.posSemidef.dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hnorm] at hL
  change ((7/10 : ℝ)*‖u‖)^2 ≤ v ⬝ᵥ (h *ᵥ v)
  nlinarith only [hL, sq_nonneg ‖u‖]

theorem stationLaunchSpeed {c : Constants} {x : Realized c} {e : Canonical.Background x}
    (G : Geometry.EinsteinFlow c) (hFlow : e.flow = G.flow)
    (hLift : e.lift = G.base.lift) (ht : e.time ≤ G.time)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ ∈ Set.Ioc 0 e.small, τ ≤ e.time / δ ∧
      ∀ {z : Label} {b : ℝ} (D : Canonical.Null.Diamond e b z), D.slab = Set.Ioo (-τ) τ →
        xNorm 6 (energyData c z) < δ →
          StationConeControl D ∧ Geometry.CausalSpeedBound (stationConeWait D) (3/2) := by
  obtain ⟨δ₀, hδ₀, hTime₀, hCone⟩ := stationConeControl_small G hFlow hLift ht hτ
  obtain ⟨rMetric, hMetricPos, hMetric⟩ := realizeAux_metric_lapse_bounds c
  obtain ⟨rNear, hNearPos, hNear⟩ := stationary_adm_nearFlat_bounds c
  let A := ‖scalarDerivativeBCF [] (by simp)‖
  let ε := (1/3000 : ℝ)/(1+A)
  have hDen : 0 < 1+A := by unfold A; positivity
  let r := min rMetric (min rNear ε)
  have hr : 0 < r := lt_min hMetricPos (lt_min hNearPos (div_pos (by norm_num) hDen))
  obtain ⟨d, hd, hdG, hGraph⟩ := G.uniform_graph_entrance hr
  let δ := min δ₀ d
  have hδ : δ ∈ Ioc 0 e.small := ⟨lt_min hδ₀.1 hd, (min_le_left _ _).trans hδ₀.2⟩
  have hδd : δ ∈ Ioc 0 d := ⟨hδ.1, min_le_right _ _⟩
  have hTime : τ ≤ e.time / δ :=
    hTime₀.trans (div_le_div_of_nonneg_left e.positive.2.2.1.le hδ.1 (min_le_left _ _))
  refine ⟨δ, hδ, hTime, ?_⟩
  intro z b D hSlab hSize
  refine ⟨hCone D hSlab (hSize.trans_le (min_le_left _ _)), ?_⟩
  let y := Canonical.restart e [(z,0)] 0
  have hy : y = energyData c z := by simp [y, Canonical.restart, Canonical.follow]
  have hySmooth : SmoothEnergy y := hy.symm ▸ Canonical.CarrierLabels.smoothLabels c z
  have hySize : xNorm 6 y ≤ δ := hy.symm ▸ hSize.le
  have hSolved := (G.solved y hySmooth δ hySize (G.public_size ⟨hδ.1, hδd.2.trans hdG⟩)).1
  intro p hp v hv₀ hv
  change p.1 ∈ D.slab at hp
  rw [hSlab] at hp
  have hWithin : |p.1| ≤ 4*G.time/δ := (abs_lt.mpr hp).le.trans
    (hTime.trans ((div_le_div_of_nonneg_right ht hδ.1.le).trans (G.public_time hδ.1).le))
  let q := G.flow y p.1
  let a := G.base.w (coordinates 2 q)
  have hq : SmoothEnergy q := (hSolved.2 p.1 (abs_le.mp hWithin)).2.1
  have hqSmall : xNorm 2 q + ‖a‖ < r := hGraph hySmooth hySize hδd hWithin
  let h := spatialMetric c q (realizeAux a) p.2
  let N := 1 + (realizeAux a).2.1 p.2
  let V : Space3 := WithLp.toLp 2 (fun j : Axis => (realizeAux a).2.2 j p.2)
  obtain ⟨hPos, hLapse, hShift, _⟩ :=
    hNear q a hq (hqSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))) p.2
  obtain ⟨hLo, _, _⟩ := hMetric q a hq (hqSmall.trans_le (min_le_left _ _)) p.2
  have ha : ‖a‖ < ε := ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans_lt hqSmall).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have hAε : A*‖a‖ < 1/3000 := calc
    _ ≤ (1+A)*‖a‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < _ := by rw [mul_comm]; exact (lt_div_iff₀ hDen).mp ha
  have hNu : (realizeAux a).2.1 p.2 ≤ 1/3000 := (le_abs_self _).trans (by
    simpa only [A, Real.norm_eq_abs, auxiliarySlot] using
      (realizeAux_pointwise a (true, none) p.2).trans hAε.le)
  have hN : N ≤ 1+1/3000 := by unfold N; linarith only [hNu]
  have hAssemble : (stationConeWait D).metric p = assemble h N (fun j => V j) := by
    change metricPath c e.lift (e.flow y) p = _
    rw [hFlow, hLift]
    rfl
  rw [hAssemble] at hv
  have hSpeed := adm_tangent_speed (Matrix.isHermitian_iff_isSymm.mp hPos.1)
    (show 0 ≤ N from (by norm_num : (0 : ℝ) ≤ 1/2).trans hLapse.1) hN
    (by norm_num : (0 : ℝ) < 7/10) hShift (stationLaunchSpeed_coercive hLo) hv₀ hv
  exact hSpeed.trans (mul_le_mul_of_nonneg_right (by norm_num) hv₀)

end QG.Scalar.Measurements.Stations
