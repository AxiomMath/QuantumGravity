import QG.Scalar.Fields.Newton.Cubic.NewtonSmallOpening
import QG.Scalar.Fields.Newton.Cubic.NewtonConfigOpening
import QG.Scalar.Fields.Newton.Cubic.NewtonOneWait
import QG.Geometry.Hamiltonian.QuadraticVertex

/-! The portion of the opening comparison that reaches zero load. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Integration
open QG.Scalar.Geometry (energyData_smul lower_X)
open private energyData_add from QG.Scalar.Geometry.Normalization.LabelHessian

variable {c : Constants} {x : Realized c}

/-- Centering a uniformly small shifted graph on a signed neighborhood
of zero costs only the continuous chart energy there and the unit shift. -/
theorem newton_opening_rms_near_zero (w : Field x) (a : Label)
    (hGraph : ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ b : ℝ, |b| ≤ δ →
      x.D.energy.graphBound 1 (launch w (b • a) L) (L * η)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ b : ℝ, |b| ≤ δ →
      rms x.D.energy (launch w (b • a) L)
        (L * x.Q.cutoff.chart.energy (b • a)) (L * ε) := by
  let C := x.Q.cutoff.chart
  obtain ⟨r, hr, hBound⟩ := hGraph (ε / 4) (by positivity)
  have hE : ContinuousAt (fun b : ℝ => C.energy (b • a)) 0 :=
    (QG.Geometry.plane_bounds C (QG.Geometry.rayLabel a)).energy.continuousAt
  have hSmallE : ∀ᶠ b : ℝ in 𝓝 0, |C.energy (b • a)| < ε / 4 :=
    hE.abs.eventually_lt_const (by simp [QG.Geometry.energy_zero, show 0 < ε / 4 by positivity])
  obtain ⟨δ, hδ, hNear⟩ := Metric.eventually_nhds_iff.mp hSmallE
  refine ⟨min (δ / 2) r, lt_min (half_pos hδ) hr, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (1 / (ε/4)), hBound]
    with L hL₀ hLarge hGraphL
  intro b hb
  have hNear' : dist b 0 < δ := by
    rw [Real.dist_eq, sub_zero]
    exact (hb.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hCentre := hNear hNear'
  have hSmall := (div_lt_iff₀ (show 0 < ε / 4 by positivity)).mp hLarge
  let v := launch w (b • a) L
  have hv : ‖v‖ = 1 := by
    rw [show v = w.W (L • dilate L (amplitude c.hbar (b • a))) x.o from rfl,
      LinearIsometryEquiv.norm_map]
    exact QG.Cutoffs.vacuumNorm x.D
  obtain ⟨p, hp, hpN⟩ := hGraphL b (hb.trans (min_le_right _ _))
  let y := p - v
  have hy : Graph x.D.energy.operator v y := (powerOne _ _ _).mp (by
    dsimp only [y]
    simpa only [sub_add_cancel] using hp)
  refine ⟨y, hy, ?_⟩
  have hAlpha : ‖(L * C.energy (b • a)) • v‖ = L * |C.energy (b • a)| := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hL₀]
  calc
    ‖y - (L * C.energy (b • a)) • v‖ ≤ ‖p‖ + 1 + L * |C.energy (b • a)| := by
      exact (norm_sub_le _ _).trans (by
        rw [hAlpha]
        exact add_le_add ((norm_sub_le p v).trans_eq (by rw [hv])) le_rfl)
    _ < L * ε := by
      have hC := mul_lt_mul_of_pos_left hCentre hL₀
      linarith only [hpN, hC, hSmall, mul_pos hL₀ hε]

/-- On a commuting ray the exact kick has arbitrarily small absolute
opening error on a whole signed neighborhood of zero. -/
theorem newton_opening_rms_near_zero_of_commuting {F : Factors x}
    (hAssigned : Assigned x F) (hOrders : RegisteredCutOrders x) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (a : Label) (hComm : commutingShift a = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ b : ℝ, |b| ≤ δ →
      rms x.D.energy (launch w (b • a) L)
        (L * x.Q.cutoff.chart.energy (b • a)) (L * ε) := by
  apply newton_opening_rms_near_zero w a _ hε
  intro η hη
  obtain ⟨K, hK, hGraph⟩ := newtonSmallOpening_graphBound hAssigned hOrders w A S B hx a hComm
  have hB : Continuous (fun b : ℝ => K * b ^ 2) := by fun_prop
  have hSmallB : ∀ᶠ b : ℝ in 𝓝 0, K * b^2 < η / 2 :=
    hB.continuousAt.eventually_lt_const (by simp [half_pos hη])
  obtain ⟨δ, hδ, hNear⟩ := Metric.eventually_nhds_iff.mp hSmallB
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) zero_lt_one, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (2*K/(η/2))]
    with L hL hLarge b hb
  have hL₀ := zero_lt_one.trans_le hL
  have hQuadratic : K * b^2 < η / 2 := hNear (by
    rw [Real.dist_eq, sub_zero]
    exact (hb.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
  have hSmall := (div_lt_iff₀ (half_pos hη)).mp hLarge
  obtain ⟨p, hp, hpN⟩ := hGraph L hL b
  refine ⟨p, hp, hpN.trans ?_⟩
  have hKb := mul_le_mul_of_nonneg_left (hb.trans (min_le_right _ _)) hK
  have hQ := mul_lt_mul_of_pos_left hQuadratic hL₀
  linarith only [hKb, hQ, hSmall]

/-- The shear correction and the twisted vacuum obey the same small-load
RMS assertion for every fixed Schwartz direction. -/
theorem newton_opening_rms_small {F : Factors x} (hAssigned : Assigned x F)
    (hOrders : RegisteredCutOrders x) (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (a : Label)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ b : ℝ, |b| ≤ δ →
      rms x.D.energy (launch w (b • a) L)
        (L * x.Q.cutoff.chart.energy (b • a)) (L * ε) :=
  newton_opening_rms_near_zero w a
    (newtonOpening_small_firstGraph hAssigned hOrders w A S B hx a) hε

private theorem opening_ball (e : Canonical.Background x) {z : Label}
    (hsize : xNorm 6 (energyData c z) < e.small) : inBall e.radius (energyData c z) := by
  have h := Canonical.CarrierLabels.smoothLabels c z
  have hs : e.small ≤ e.bound * e.small := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right e.positive.2.2.2.1 e.positive.2.1.le
  exact ⟨h 2, (lower_X (by decide : 2 ≤ 6) (h 6)).2.trans_lt
    (hsize.trans (hs.trans_lt e.positive.2.2.2.2))⟩

/-- On compact nonzero pieces of a Schwartz line the physical scalar
has a common positive floor and the upper bound of the selected flow. -/
theorem newton_opening_chart_bounds (e : Canonical.Background x) (z a : Label)
    {K : Set ℝ} (hK : IsCompact K)
    (hChart : ∀ u ∈ K, smallData x.Q.cutoff.chart.radius (z + u • a) ∧
      xNorm 6 (energyData c (z + u • a)) < e.small)
    (hNe : ∀ u ∈ K, z + u • a ≠ 0) :
    ∃ b > (0 : ℝ), ∀ u ∈ K,
      x.Q.cutoff.chart.energy (z + u • a) ∈ Icc b (e.bound * e.small) := by
  let C := x.Q.cutoff.chart
  let f := fun u : ℝ => C.energy (z + u • a)
  have he (u : ℝ) (hu : u ∈ K) : e.E (energyData c (z + u • a)) = f u :=
    e.agrees _ (hChart u hu).1 (opening_ball e (hChart u hu).2)
  have hc : ContinuousOn f K := by
    intro u hu
    let y := energyData c (z + u • a)
    let g := fun s : ℝ => e.E (y + s • energyData c a)
    have hg : ContinuousAt g 0 := (e.slope y (opening_ball e (hChart u hu).2)
      _ (Canonical.CarrierLabels.smoothLabels c a 2)).1.continuousAt
    have hd : Tendsto (fun v : ℝ => v - u) (𝓝[K] u) (𝓝 0) :=
      ((continuous_id.sub continuous_const).tendsto' u 0 (by simp)).mono_left nhdsWithin_le_nhds
    have h0 : g 0 = f u := by simpa only [g, y, zero_smul, add_zero] using he u hu
    rw [ContinuousWithinAt, ← h0]
    refine (hg.tendsto.comp hd).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    rw [Function.comp_apply, ← he v hv]
    dsimp only [g, y]
    rw [energyData_add, energyData_add, energyData_smul, energyData_smul,
      add_assoc, ← add_smul, show u + (v-u) = v by ring]
  by_cases hn : K.Nonempty
  · obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hn hc
    have hpos := C.positive _ (hChart u hu).1
    have hf : 0 < f u := lt_of_le_of_ne ((norm_nonneg _).trans hpos.1)
      (fun h => hNe u hu (hpos.2 h.symm))
    refine ⟨f u, hf, fun v hv => ⟨hmin hv, ?_⟩⟩
    change f v ≤ _
    rw [← he v hv]
    have hN := (lower_X (by decide : 2 ≤ 6)
      (Canonical.CarrierLabels.smoothLabels c (z + v • a) 6)).2.trans (hChart v hv).2.le
    refine (le_abs_self _).trans ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      ((e.analytic _ (opening_ball e (hChart v hv).2)).2.1.trans ?_))
    exact mul_le_mul_of_nonneg_left hN (zero_le_one.trans e.positive.2.2.2.1)
  · exact ⟨1, one_pos, fun u hu => (hn ⟨u, hu⟩).elim⟩

/-- It suffices to prove the positive-load comparison on compact pieces
bounded away from zero. The radius is chosen once, before either limit.
Only the inner interval about zero depends on the requested tolerance. -/
theorem newton_kicks_of_positive_segments {F : Factors x} (hAssigned : Assigned x F)
    (hOrders : RegisteredCutOrders x) (w : Field x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (hPositive : ∀ (z a : Label) (K : Set ℝ), IsCompact K →
      (∀ u ∈ K, smallData x.Q.cutoff.chart.radius (z + u • a) ∧
        xNorm 6 (energyData c (z + u • a)) < e.small) →
      ∀ b > (0 : ℝ), (∀ u ∈ K, x.Q.cutoff.chart.energy (z + u • a) ∈ Icc b (e.bound * e.small)) →
      ∀ ε > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ u ∈ K,
        rms x.D.energy (launch w (z + u • a) L) (L * x.Q.cutoff.chart.energy (z + u • a)) (L * ε)) :
    ∀ z, smallData x.Q.cutoff.chart.radius z → xNorm 6 (energyData c z) < e.small →
      ∀ a : Label, ∃ d > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
        ∀ u ∈ Icc (-d) d, let v := z + u • a
        rms x.D.energy (launch w v L) (L * x.Q.cutoff.chart.energy v) (L * ε) := by
  intro z hz hsize a
  obtain ⟨d, hd, hAll⟩ := newton_opening_closed_segment e hz hsize a
  by_cases hzero : z = 0
  · subst z
    refine ⟨d, hd, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hInner⟩ := newton_opening_rms_small hAssigned hOrders w A S B hx a hε
    by_cases ha : a = 0
    · filter_upwards [hInner] with L hL u _
      simpa only [ha, smul_zero, add_zero] using hL 0 (by simpa using hδ.le)
    let K := Icc (-d) d ∩ {u : ℝ | δ ≤ |u|}
    have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
    have hChart := fun u (hu : u ∈ K) => hAll u hu.1
    obtain ⟨b, hb, hE⟩ := newton_opening_chart_bounds e 0 a hK hChart (by
      intro u hu
      have hU : u ≠ 0 := abs_pos.mp (hδ.trans_le hu.2)
      rw [zero_add]
      exact smul_ne_zero hU ha)
    filter_upwards [hInner, hPositive 0 a K hK hChart b hb hE ε hε] with L hL hP u hu
    rcases le_total |u| δ with hi | ho
    · simpa only [zero_add] using hL u hi
    · exact hP u ⟨hu, ho⟩
  · have hc : Continuous (fun u : ℝ => z + u • a) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hn : ∀ᶠ u : ℝ in 𝓝 0, z + u • a ≠ 0 :=
      hc.continuousAt.eventually_ne (by simpa using hzero)
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp hn
    let t := min (r / 2) d
    have ht : 0 < t := lt_min (half_pos hr) hd
    have hSub : Icc (-t) t ⊆ Icc (-d) d := Icc_subset_Icc (neg_le_neg (min_le_right _ _))
      (min_le_right _ _)
    have hChart := fun u hu => hAll u (hSub hu)
    obtain ⟨b, hb, hE⟩ := newton_opening_chart_bounds e z a isCompact_Icc hChart (by
      intro u hu
      apply hr'
      rw [Real.dist_eq, sub_zero]
      exact ((abs_le.mpr hu).trans (min_le_left _ _)).trans_lt (half_lt_self hr))
    exact ⟨t, ht, hPositive z a _ isCompact_Icc hChart b hb hE⟩

end QG.Scalar.Fields
