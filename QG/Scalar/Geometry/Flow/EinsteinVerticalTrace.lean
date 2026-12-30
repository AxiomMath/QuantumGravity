import QG.Scalar.Geometry.Flow.MetricTTPath
import QG.Scalar.Fields.Reconstruction.CausalCone

/-! The stationary ADM chart gives timelike coordinate lines on a smaller
actual Einstein-flow slab. -/

noncomputable section
open Set Matrix

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow QG.Scalar.Fields Dirichlet

/-- A smaller uniform entrance ball makes every vertical line strictly
future timelike throughout the enlarged signed Einstein slab. -/
theorem EinsteinFlow.vertical_timelike {c : Constants} (F : EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧
      ∀ {y : Amp} {δ : ℝ}, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 d →
        ∀ p : Four, |p.1| < 4 * F.time / δ →
          metricPair (metricPath c F.base.lift (F.flow y) p) (1,0) (1,0) < 0 := by
  obtain ⟨r, hr, hbounds⟩ := realizeAux_metric_lapse_bounds c
  let L := ‖scalarDerivativeBCF [] (by simp)‖
  let s := min r (1 / (8 * (1 + L)))
  have hL : 0 ≤ L := norm_nonneg (scalarDerivativeBCF [] (by simp))
  have hden : 0 < 8 * (1 + L) := by positivity
  have hs : 0 < s := lt_min hr (div_pos zero_lt_one hden)
  obtain ⟨d, hd, hdF, hsmall⟩ := F.uniform_graph_entrance hs
  refine ⟨d, hd, hdF, ?_⟩
  intro y δ hy hδ hδsmall p hp
  let z := F.flow y p.1
  let a := F.base.w (coordinates 2 z)
  let h := spatialMetric c z (realizeAux a) p.2
  let N := 1 + (realizeAux a).2.1 p.2
  let V := fun i : Axis => (realizeAux a).2.2 i p.2
  have hδF : δ ∈ Ioc 0 F.size := ⟨hδsmall.1, hδsmall.2.trans hdF⟩
  have hFlow := (F.solved y hy δ hδ (F.public_size hδF)).1
  have hz : SmoothEnergy z := (hFlow.2 p.1 (abs_le.mp hp.le)).2.1
  have hsmall' : xNorm 2 z + ‖a‖ < s := hsmall hy hδ hδsmall hp.le
  have ha : ‖a‖ ≤ s := (le_add_of_nonneg_left (xNorm_nonneg _ _)).trans hsmall'.le
  obtain ⟨hhlo, hhhi, hn⟩ := hbounds z a hz (hsmall'.trans_le (min_le_left _ _)) p.2
  have hh : h.IsSymm := by
    have hi : (((2 : ℝ)⁻¹) • (1 : Mat3)).IsSymm := Matrix.isSymm_one.smul _
    simpa only [sub_add_cancel] using (Matrix.isHermitian_iff_isSymm.mp hhlo.1).add hi
  have hV (i : Axis) : ‖V i‖ ≤ (1 / 8 : ℝ) := calc
    _ ≤ L * ‖a‖ := realizeAux_pointwise a (true,some i) p.2
    _ ≤ L * s := mul_le_mul_of_nonneg_left ha hL
    _ ≤ 1 / 8 := by
      have ht := (le_div_iff₀ hden).mp (min_le_right r (1 / (8 * (1 + L))))
      nlinarith only [ht, hs.le]
  have hhi := hhhi.posSemidef.dotProduct_mulVec_nonneg V
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hhi
  have hsum : V ⬝ᵥ V ≤ (3 : ℝ) * (1/8)^2 := by
    simp only [dotProduct, ← pow_two]
    calc
      _ ≤ ∑ _ : Axis, (1 / 8 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs (V i)]
        exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (hV i)
      _ = _ := by simp [Axis]
  change metricPair (assemble h N V) (1,0) (1,0) < 0
  rw [adm_metricPair _ _ _ hh]
  change -(N^2) * 1 * 1 + admSpatialPair h (0 + 1 • V) (0 + 1 • V) < 0
  simp only [mul_one, one_smul, zero_add, admSpatialPair]
  nlinarith only [hn, hhi, hsum, show (1/2 : ℝ) < N from hn, sq_nonneg (N - 1/2)]

end QG.Scalar.Geometry
