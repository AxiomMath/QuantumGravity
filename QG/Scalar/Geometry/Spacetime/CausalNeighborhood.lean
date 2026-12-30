import QG.Scalar.Geometry.Spacetime.Development
import QG.Scalar.Geometry.Flow.MetricTTPath
import QG.Scalar.Fields.Reconstruction.CausalCone

/-! Open marked-slice neighborhoods from a coordinate bound for causal velocities. -/

noncomputable section
open Set Matrix
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical QG.Canonical.CommonDevelopment QG.Canonical.BH.RegularFlow
open QG.Scalar.Fields Dirichlet

/-- An open region tapering away from the marked slice at the coordinate
speed bound. Every causal segment from this region towards the slice stays
in the region, and all its reachable marked-slice points lie in the ball. -/
theorem causal_neighborhood_of_speed {A : Wait} (htimes : IsOpen A.times)
    {C : ℝ}
    (hspeed : ∀ p : Four, p.1 ∈ A.times → ∀ v : Four, 0 ≤ v.1 →
      metricPair (A.metric p) v v ≤ 0 → ‖v.2‖ ≤ C * v.1)
    {O : Set Space3} (hO : IsOpen O) {x : Space3} (hx : x ∈ O) :
    ∃ U : Set Four, IsOpen U ∧ (A.time,x) ∈ U ∧ CausallyAttached A O ∅ U := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hO x hx
  let f : Four → ℝ := fun p => ‖p.2 - x‖ + C * |p.1 - A.time|
  let U : Set Four := {p | p.1 ∈ A.times ∧ f p < R}
  have hf : Continuous f :=
    ((continuous_snd.sub continuous_const).norm).add
      (continuous_const.mul ((continuous_fst.sub continuous_const).abs))
  have hU : IsOpen U := (htimes.preimage continuous_fst).inter (isOpen_lt hf continuous_const)
  have hb : (A.time,x) ∈ U := ⟨A.time_mem, by simpa [f] using hR⟩
  have hback {p q : Four} (hp : p ∈ U) (hqt : A.time ≤ q.1)
      (h : Reaches A.metric A.times q p) : f q < R := by
    obtain ⟨ht, hs⟩ := reaches_of_speed_bound hspeed h
    have hp' : f p < R := hp.2
    have hd : ‖q.2 - x‖ ≤ ‖p.2 - q.2‖ + ‖p.2 - x‖ := by
      calc
        _ = ‖(q.2 - p.2) + (p.2 - x)‖ := congrArg norm (by abel)
        _ ≤ ‖q.2 - p.2‖ + ‖p.2 - x‖ := norm_add_le _ _
        _ = _ := by rw [norm_sub_rev q.2 p.2]
    simp only [f, abs_of_nonneg (sub_nonneg.mpr hqt),
      abs_of_nonneg (sub_nonneg.mpr (hqt.trans ht))] at hp' ⊢
    linarith only [hd, hs, hp']
  have hforward {p q : Four} (hp : p ∈ U) (hqt : q.1 ≤ A.time)
      (h : Reaches A.metric A.times p q) : f q < R := by
    obtain ⟨ht, hs⟩ := reaches_of_speed_bound hspeed h
    have hp' : f p < R := hp.2
    have hd : ‖q.2 - x‖ ≤ ‖q.2 - p.2‖ + ‖p.2 - x‖ := by
      calc
        _ = ‖(q.2 - p.2) + (p.2 - x)‖ := congrArg norm (by abel)
        _ ≤ ‖q.2 - p.2‖ + ‖p.2 - x‖ := norm_add_le _ _
    simp only [f, abs_of_nonpos (sub_nonpos.mpr hqt),
      abs_of_nonpos (sub_nonpos.mpr (ht.trans hqt))] at hp' ⊢
    linarith only [hd, hs, hp']
  have hdevelop : U ⊆ development A.metric A.times A.time O := by
    intro p hp
    refine ⟨hp.1, fun r h => hball ?_⟩
    have he : f (A.time,r) < R :=
      h.elim (hback hp le_rfl) (hforward hp le_rfl)
    simpa only [f, sub_self, abs_zero, mul_zero, add_zero, Metric.mem_ball, dist_eq_norm] using he
  refine ⟨U, hU, hb, ⟨interior_maximal hdevelop hU, ?_⟩⟩
  intro p hp q hqt h
  exact Or.inr ⟨hqt, h.elim (fun h' => hback hp h'.1 h'.2)
    (fun h' => hforward hp h'.1 h'.2)⟩

private theorem speed_of_spatial_margin {h : Mat3}
    (hh : (h - (2 : ℝ)⁻¹ • (1 : Mat3)).PosDef) (u : Space3) :
    ((1 / 2 : ℝ) * ‖u‖) ^ 2 ≤ admSpatialPair h (fun j => u j) (fun j => u j) := by
  have hp := hh.posSemidef.dotProduct_mulVec_nonneg (fun j => u j)
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hp
  have he : dotProduct (fun j => u j) (fun j => u j) = ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [dotProduct, ← pow_two, Real.norm_eq_abs, sq_abs]
  rw [he] at hp
  change _ ≤ dotProduct (fun j => u j) (h *ᵥ fun j => u j)
  nlinarith only [hp, sq_nonneg ‖u‖]

private theorem realized_shift_bound (a : Auxiliary 2) (r : Space3) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i : Axis, ‖(realizeAux a).2.2 i r‖ ≤ M) :
    ‖WithLp.toLp 2 (fun i : Axis => (realizeAux a).2.2 i r)‖ ≤ 2 * M := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hM)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _ : Axis, M ^ 2 := Finset.sum_le_sum fun i _ =>
      (sq_le_sq₀ (norm_nonneg _) hM).mpr (h i)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Axis, nsmul_eq_mul,
        Nat.cast_ofNat]
      nlinarith only [sq_nonneg M]

/-- One smaller entrance ball gives a uniform causal coordinate speed on the
enlarged open signed slab of the actual Einstein flow. -/
theorem EinsteinFlow.causal_coordinate_speed {c : Constants} (F : EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧ ∃ C ≥ 0,
      ∀ {y : Amp} {δ : ℝ}, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 d →
        ∀ p : Four, |p.1| < 4 * F.time / δ → ∀ v : Four, 0 ≤ v.1 →
          metricPair (metricPath c F.base.lift (F.flow y) p) v v ≤ 0 →
          ‖v.2‖ ≤ C * v.1 := by
  obtain ⟨r, hr, hbounds⟩ := realizeAux_metric_lapse_bounds c
  obtain ⟨d, hd, hdF, hsmall⟩ := F.uniform_graph_entrance hr
  let L := scalarDerivativeBCF [] (by simp)
  let M := ‖L‖ * r
  have hL : 0 ≤ ‖L‖ := norm_nonneg L
  have hM : 0 ≤ M := mul_nonneg hL hr.le
  refine ⟨d, hd, hdF, (1 + M) / (1 / 2) + 2 * M, by positivity, ?_⟩
  intro y δ hy hδ hδsmall p hp v hvt hv
  let z := F.flow y p.1
  let a := F.base.w (coordinates 2 z)
  let h := spatialMetric c z (realizeAux a) p.2
  let N := 1 + (realizeAux a).2.1 p.2
  let V : Space3 := WithLp.toLp 2 (fun i => (realizeAux a).2.2 i p.2)
  have hδF : δ ∈ Ioc 0 F.size := ⟨hδsmall.1, hδsmall.2.trans hdF⟩
  have hFlow := (F.solved y hy δ hδ (F.public_size hδF)).1
  have hz : SmoothEnergy z := (hFlow.2 p.1 (abs_le.mp hp.le)).2.1
  have hsmall' : xNorm 2 z + ‖a‖ < r := hsmall hy hδ hδsmall hp.le
  have ha : ‖a‖ ≤ r := (le_add_of_nonneg_left (xNorm_nonneg _ _)).trans hsmall'.le
  obtain ⟨hhlo, _, hN⟩ := hbounds z a hz hsmall' p.2
  have hh : h.IsSymm := by
    have hi : (((2 : ℝ)⁻¹) • (1 : Mat3)).IsSymm := Matrix.isSymm_one.smul _
    have he := (Matrix.isHermitian_iff_isSymm.mp hhlo.1).add hi
    simpa only [sub_add_cancel] using he
  have hNb : ‖(realizeAux a).2.1 p.2‖ ≤ M :=
    (realizeAux_pointwise a (true,none) p.2).trans (mul_le_mul_of_nonneg_left ha hL)
  have hNmax : N ≤ 1 + M := add_le_add (le_refl (1 : ℝ))
    ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hNb))
  have hV : ‖V‖ ≤ 2 * M := realized_shift_bound a p.2 hM fun i =>
    (realizeAux_pointwise a (true,some i) p.2).trans (mul_le_mul_of_nonneg_left ha hL)
  have hv' : metricPair (assemble h N (fun j => V j)) v v ≤ 0 := hv
  exact adm_tangent_speed hh (hN.le.trans' (by norm_num)) hNmax (by norm_num)
    hV (speed_of_spatial_margin hhlo) hvt hv'

/-- A wait on the smaller actual Einstein slab admits an open causal
neighborhood of every point of an open part of its marked slice. -/
theorem EinsteinFlow.causal_neighborhoods {c : Constants} (F : EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧
      ∀ {y : Amp} {δ : ℝ}, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 d →
        ∀ A : Wait, IsOpen A.times →
          (∀ t ∈ A.times, |t| < 4 * F.time / δ) →
          (∀ p : Four, p.1 ∈ A.times → A.metric p = metricPath c F.base.lift (F.flow y) p) →
          ∀ O : Set Space3, IsOpen O → ∀ x ∈ O,
            ∃ U : Set Four, IsOpen U ∧ (A.time,x) ∈ U ∧ CausallyAttached A O ∅ U := by
  obtain ⟨d, hd, hdF, C, _, hC⟩ := F.causal_coordinate_speed
  refine ⟨d, hd, hdF, ?_⟩
  intro y δ hy hδ hsmall A ht hslab hg O hO x hx
  refine causal_neighborhood_of_speed ht (C := C) (fun p hp v hvt hv => ?_) hO hx
  rw [hg p hp] at hv
  exact hC hy hδ hsmall p (hslab _ hp) v hvt hv

end QG.Scalar.Geometry
