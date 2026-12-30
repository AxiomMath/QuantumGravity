import QG.Scalar.Fields.Reconstruction.CausalEllipsoidTrace
import Mathlib.Analysis.Matrix.Order

/-! Local ellipsoid geometry for the near-flat ADM cone trace. -/

noncomputable section

open Set Matrix
open scoped InnerProductSpace Matrix MatrixOrder

namespace QG.Scalar.Fields
open ScalarModel

private theorem adm_exists_spatial_root {h : Mat3} (hh : h.PosDef) :
    ∃ R : Space3 →L[ℝ] Space3, ∀ u v : Space3,
      ⟪R u, R v⟫_ℝ = admSpatialPair h (fun j => u j) (fun j => v j) := by
  let S : Mat3 := CFC.sqrt h
  let R : Space3 →L[ℝ] Space3 := S.toEuclideanLin.toContinuousLinearMap
  have hS : S.IsHermitian := (CFC.sqrt_nonneg h).posSemidef.isHermitian
  have hprod : S * S = h := CFC.sqrt_mul_sqrt_self h hh.posSemidef.nonneg
  have hsym : R.toLinearMap.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  refine ⟨R, fun u v => ?_⟩
  have hab : R (R v) = h.toEuclideanLin v := by
    ext i
    simp only [R]
    change (S *ᵥ (S *ᵥ (fun j => v j))) i = (h *ᵥ (fun j => v j)) i
    rw [mulVec_mulVec, hprod]
  calc
    ⟪R u, R v⟫_ℝ = ⟪u, R (R v)⟫_ℝ := hsym u (R v)
    _ = _ := by
      rw [hab, EuclideanSpace.inner_eq_star_dotProduct]
      simp [admSpatialPair, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, star_trivial, dotProduct_comm]

private theorem adm_metricPair_one {h : Mat3} (hh : h.PosDef) (N : ℝ) (V u v : Space3) :
    metricPair (assemble h N (fun j => V j)) (1,u) (1,v) =
      -(N ^ 2) + admSpatialPair h (fun j => (u+V) j) (fun j => (v+V) j) := by
  rw [adm_metricPair h N (fun j => V j) (isHermitian_iff_isSymm.mp hh.1)]
  simp only [one_smul, mul_one]
  rfl

/-- A fixed near-flat margin for multiplying the time part of a graph
tangent of bounded spatial speed. -/
theorem nearFlatADM_delay_pairings {h : Mat3} {N : ℝ} {V u : Space3}
    (hh : h.PosDef) (hN : 1/2 ≤ N) (hV : ‖V‖ ≤ 1/1000) (hu : ‖u‖ ≤ 9)
    (hupper : ∀ v : Space3,
      admSpatialPair h (fun j => v j) (fun j => v j) ≤ (2 * ‖v‖) ^ 2) :
    let g := assemble h N (fun j => V j)
    metricPair g (1,u) (1,0) + metricPair g (1,0) (1,u) ≤ -(1/4) ∧
      metricPair g (1,0) (1,0) ≤ 0 := by
  obtain ⟨R, hR⟩ := adm_exists_spatial_root hh
  have hRu (v : Space3) : ‖R v‖ ≤ 2 * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← real_inner_self_eq_norm_sq, hR]
    exact hupper v
  have hRV : ‖R V‖ ≤ 1/500 := by linarith [hRu V]
  have hRuV : ‖R (u+V)‖ ≤ 19 := by linarith [hRu (u+V), norm_add_le u V]
  have hbound : ⟪R (u+V), R V⟫_ℝ ≤ 19 * (1/500) := by
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul hRuV hRV (norm_nonneg _) (by norm_num))
  have hbound' : ⟪R V, R V⟫_ℝ ≤ (1/500 : ℝ) ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hRV
  have hN2 : (1/2 : ℝ) ^ 2 ≤ N ^ 2 :=
    (sq_le_sq₀ (by norm_num) (by linarith)).mpr hN
  have hforward : metricPair (assemble h N (fun j => V j)) (1,u) (1,0) =
      -(N ^ 2) + ⟪R (u+V), R V⟫_ℝ := by
    rw [adm_metricPair_one hh, zero_add, ← hR]
  have hreverse : metricPair (assemble h N (fun j => V j)) (1,0) (1,u) =
      -(N ^ 2) + ⟪R (u+V), R V⟫_ℝ := by
    rw [real_inner_comm, adm_metricPair_one hh, zero_add, ← hR]
  have hvertical : metricPair (assemble h N (fun j => V j)) (1,0) (1,0) =
      -(N ^ 2) + ⟪R V, R V⟫_ℝ := by
    rw [adm_metricPair_one hh, zero_add, ← hR]
  dsimp only
  rw [hforward, hreverse, hvertical]
  constructor <;> linarith only [hN2, hbound, hbound']

/-- Enlarge the frozen ADM ellipsoid at each terminal point using the
uniform quadratic metric modulus on bounded tangents. -/
theorem nearFlatADM_ellipsoid_family
    {g : Metric4} {h : Four → Mat3} {N : Function4} {V : Four → Space3}
    {a b ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hmetric : ∀ z : Four, z.1 ∈ Icc a (b+ρ) → g z = assemble (h z) (N z) (fun j => V z j))
    (hh : ∀ z : Four, z.1 ∈ Icc a (b+ρ) → (h z).PosDef)
    (hN : ∀ z : Four, z.1 ∈ Icc a (b+ρ) → 1/2 ≤ N z ∧ N z ≤ 2)
    (hV : ∀ z : Four, z.1 ∈ Icc a (b+ρ) → ‖V z‖ ≤ 1/1000)
    (hs : ∀ z : Four, z.1 ∈ Icc a (b+ρ) → ∀ u : Space3,
      (‖u‖/2)^2 ≤ admSpatialPair (h z) (fun j => u j) (fun j => u j) ∧
        admSpatialPair (h z) (fun j => u j) (fun j => u j) ≤ (2*‖u‖)^2)
    (hmod : ∀ p q : Four, p.1 ∈ Icc a (b+ρ) → q.1 ∈ Icc a (b+ρ) →
      ∀ s ∈ Icc (1 : ℝ) 2, ∀ u : Space3, ‖u‖ ≤ 9 →
        metricPair (g p) (s,u) (s,u) ≤ metricPair (g q) (s,u) (s,u) + L * dist p q) :
    ∀ err > (0 : ℝ), ∃ step > (0 : ℝ), ∀ z : Four,
      z.1 ∈ Icc a b →
      let last := max a (z.1-step)
      ∃ T : Space3 →L[ℝ] Space3, ∃ w : Space3, ∃ k > (0 : ℝ), ∃ Δ > (0 : ℝ),
        (∀ u, k * ‖u‖ ≤ ‖T u‖) ∧
        (∀ t ∈ Ico last z.1, ∀ x,
          ‖waveEllipsoidOffset T w z.2 z.1 (t,x)‖ < Δ + (z.1-t) →
          ∀ v : Space3, (fun j => v j) ∈ admVelocities (h (t,x)) (N (t,x)) (fun j => V (t,x) j) →
            ‖T (v-w)‖ ≤ 1) ∧
        ∀ q : Four, q.1 ∈ Ico last z.1 →
          ‖waveEllipsoidOffset T w z.2 z.1 q‖ ≤ z.1-q.1 →
          approxCausalAffineEdge g a b ρ (1/4) L err q z := by
  intro err herr
  let η := min 1 (err/48)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηe : 48 * η ≤ err := by linarith [show η ≤ err / 48 from min_le_right _ _]
  let step := η / (100*(1+L))
  have hstep : 0 < step := by positivity
  have hbudget : L * (20*step) ≤ η / 5 := by
    have heq : 100*(1+L)*step = η := by
      dsimp [step]
      field_simp
    have hs' : 0 ≤ 100*step := by positivity
    linarith only [heq, hs']
  refine ⟨step, hstep, ?_⟩
  intro z hz
  let last := max a (z.1-step)
  have hz' : z.1 ∈ Icc a (b+ρ) := ⟨hz.1, by linarith [hz.2]⟩
  have hN₀ : 0 < N z := by linarith [(hN z hz').1]
  let w := -V z
  have hw : ‖w‖ ≤ 1/1000 := by simpa [w] using hV z hz'
  obtain ⟨R, hR⟩ := adm_exists_spatial_root (hh z hz')
  let s₀ := N z * (1+η)
  have hs₀ : 0 < s₀ := by positivity
  have hs₀max : s₀ ≤ 4 := by
    calc
      s₀ ≤ 2 * 2 :=
        mul_le_mul (hN z hz').2 (show 1+η ≤ 2 by linarith) (by positivity) (by norm_num)
      _ = 4 := by norm_num
  let T : Space3 →L[ℝ] Space3 := s₀⁻¹ • R
  have hTnorm (u : Space3) : ‖T u‖ = ‖R u‖ / s₀ := by
    simp [T, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs₀.le), div_eq_inv_mul]
  have hRcoer (u : Space3) : ‖u‖/2 ≤ ‖R u‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, hR]
    exact (hs z hz' u).1
  have hTcoer (u : Space3) : (1/8 : ℝ) * ‖u‖ ≤ ‖T u‖ := by
    rw [hTnorm, le_div_iff₀ hs₀]
    have hb₀ := mul_le_mul_of_nonneg_left hs₀max (show 0 ≤ (1/8 : ℝ) * ‖u‖ by positivity)
    linarith only [hb₀, hRcoer u]
  have hbase (u : Space3) : metricPair (g z) (1,u) (1,u) =
      ‖R (u-w)‖ ^ 2 - (N z)^2 := by
    rw [hmetric z hz', adm_metricPair_one (hh z hz'), ← hR, real_inner_self_eq_norm_sq]
    rw [show u-w = u + V z by simp [w]]
    ring
  have hNmin2 : (1/2 : ℝ)^2 ≤ (N z)^2 :=
    (sq_le_sq₀ (by norm_num) hN₀.le).2 (hN z hz').1
  have hNmax2 : (N z)^2 ≤ 2^2 := (sq_le_sq₀ hN₀.le (by norm_num)).2 (hN z hz').2
  have hslab {t : ℝ} (ht : t ∈ Icc last z.1) : t ∈ Icc a (b+ρ) :=
    ⟨(le_max_left ..).trans ht.1, ht.2.trans hz'.2⟩
  have htime {t : ℝ} (ht : t ∈ Icc last z.1) : 0 ≤ z.1-t ∧ z.1-t ≤ step := by
    exact ⟨sub_nonneg.mpr ht.2, by linarith [(le_max_right a (z.1-step)).trans ht.1]⟩
  have hconeDist {t : ℝ} {x : Space3} (ht : t ∈ Icc last z.1)
      (hx : ‖waveEllipsoidOffset T w z.2 z.1 (t,x)‖ ≤ step + (z.1-t)) :
      dist ((t,x) : Four) z ≤ 20*step := by
    have htt := htime ht
    have harg : ‖x-z.2 + (z.1-t) • w‖ ≤ 16*step := by
      have hco := hTcoer (x-z.2 + (z.1-t) • w)
      change ‖T (x-z.2 + (z.1-t) • w)‖ ≤ _ at hx
      linarith only [hco, hx, htt.2]
    have hsp := norm_sub_le (x-z.2 + (z.1-t) • w) ((z.1-t) • w)
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg htt.1] at hsp
    have hsw := mul_le_mul htt.2 hw (norm_nonneg w) hstep.le
    rw [Prod.dist_eq, max_le_iff]
    constructor
    · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith only [htt.2, hstep]
    · rw [dist_eq_norm]
      linarith only [hsp, harg, hsw, hstep]
  refine ⟨T, w, 1/8, by norm_num, step, hstep, hTcoer, ?_, ?_⟩
  · intro t ht x hx v hv
    have ht' := Ico_subset_Icc_self ht
    have hp : ((t,x) : Four).1 ∈ Icc a (b+ρ) := hslab ht'
    have hc : metricPair (g (t,x)) (1,v) (1,v) ≤ 0 := by
      rw [hmetric _ hp, adm_metricPair_one (hh _ hp)]
      linarith only [show admSpatialPair (h (t,x)) (fun j => (v+V (t,x)) j)
        (fun j => (v+V (t,x)) j) ≤ (N (t,x))^2 from hv]
    have hnorm : ‖v‖ ≤ 9 := by
      have hs' (u : Space3) : ((1/2 : ℝ) * ‖u‖)^2 ≤
          admSpatialPair (h (t,x)) (fun j => u j) (fun j => u j) := by
        convert (hs _ hp u).1 using 1
        ring
      have hb := adm_tangent_speed (isHermitian_iff_isSymm.mp (hh _ hp).1)
        (show 0 ≤ N (t,x) by linarith [(hN _ hp).1]) (hN _ hp).2
        (by norm_num : 0 < (1/2 : ℝ)) (hV _ hp) hs' (v := (1,v))
        (by norm_num) (by rw [hmetric _ hp] at hc; exact hc)
      norm_num at hb
      linarith
    have hQ := hmod z (t,x) hz' hp 1 (by norm_num) v hnorm
    rw [hbase] at hQ
    have hdist := hconeDist ht' hx.le
    have hLip := mul_le_mul_of_nonneg_left (by simpa [dist_comm] using hdist) hL
    have hηN := mul_le_mul_of_nonneg_left hNmin2 (show 0 ≤ 2*η by positivity)
    have hceil : ‖R (v-w)‖ ^ 2 ≤ s₀ ^ 2 := by
      dsimp [s₀]
      rw [mul_pow]
      have hquad : 0 ≤ (N z)^2 * η^2 := by positivity
      calc
        _ ≤ (N z)^2 + η/5 := by linarith only [hQ, hc, hLip, hbudget]
        _ ≤ (N z)^2 * (1+η)^2 := by
          linarith only [hηN, hquad, hη.le,
            show (N z)^2 * (1+η)^2 = (N z)^2 + (2*η)*(N z)^2 + (N z)^2*η^2 by ring]
    rw [hTnorm, div_le_iff₀ hs₀, one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) hs₀.le).1 hceil
  · intro q hq hqc
    let u := (z.1-q.1)⁻¹ • (z.2-q.2)
    have hd : 0 < z.1-q.1 := sub_pos.mpr hq.2
    have huT : ‖T (u-w)‖ ≤ 1 := by
      have he : (z.1-q.1) • (u-w) = -(q.2-z.2 + (z.1-q.1) • w) := by
        simp only [u, smul_sub, smul_smul, mul_inv_cancel₀ hd.ne', one_smul, neg_add_rev]
        abel
      have hb : ‖T ((z.1-q.1) • (u-w))‖ ≤ z.1-q.1 := by
        rw [he, map_neg, norm_neg]
        exact hqc
      rw [map_smul, norm_smul, Real.norm_of_nonneg hd.le] at hb
      exact (mul_le_mul_iff_right₀ hd).mp (by simpa only [mul_one] using hb)
    have hu : ‖u‖ ≤ 9 := by
      have hup := norm_sub_le (u-w) (-w)
      simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at hup
      linarith only [hTcoer (u-w), huT, hup, hw]
    have hQ : metricPair (g z) (1,u) (1,u) ≤ err/4 := by
      have hnorm : ‖R (u-w)‖ ≤ s₀ := by simpa only [hTnorm, div_le_iff₀ hs₀, one_mul] using huT
      have hsq := (sq_le_sq₀ (norm_nonneg _) hs₀.le).2 hnorm
      have hηsq : η^2 ≤ η := by nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hη₁)]
      have hpoly : (1+η)^2-1 ≤ 3*η := by linarith only [hηsq, show (1+η)^2 = 1+2*η+η^2 by ring]
      have hscale := mul_le_mul hNmax2 hpoly (by nlinarith [hη.le]) (by norm_num : 0 ≤ (2:ℝ)^2)
      have hrewrite : s₀^2 - (N z)^2 = (N z)^2*((1+η)^2-1) := by dsimp [s₀]; ring
      rw [hbase]
      linarith only [hsq, hscale, hrewrite, hηe]
    refine ⟨⟨(le_max_left ..).trans hq.1, hq.2.le.trans hz.2⟩, hz, hq.2, ?_⟩
    intro t ht
    let x := q.2 + ((t-q.1)/(z.1-q.1)) • (z.2-q.2)
    have ht₀ : t ∈ Icc last z.1 := ⟨hq.1.trans ht.1, ht.2⟩
    have hpt : ((t,x) : Four).1 ∈ Icc a (b+ρ) := hslab ht₀
    have hdiff : x-z.2 = -(z.1-t) • u := by
      have htcoef : (t-q.1)/(z.1-q.1) - 1 = -(z.1-t) * (z.1-q.1)⁻¹ := by
        field_simp
        ring
      change q.2 + ((t-q.1)/(z.1-q.1)) • (z.2-q.2) - z.2 = _
      calc
        _ = ((t-q.1)/(z.1-q.1) - 1) • (z.2-q.2) := by rw [sub_smul, one_smul]; abel
        _ = _ := by rw [htcoef, mul_smul]
    have hdist : dist ((t,x) : Four) z ≤ 20*step := by
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2),
        dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (htime ht₀).1]
      have hb := mul_le_mul (htime ht₀).2 hu (norm_nonneg _) hstep.le
      constructor <;> linarith only [hb, hstep, (htime ht₀).2]
    have hosc := hmod (t,x) z hpt hz' 1 (by norm_num) u hu
    have hnear : metricPair (g (t,x)) (1,u) (1,u) ≤ err := by
      have hlip := mul_le_mul_of_nonneg_left hdist hL
      linarith only [hosc, hQ, hlip, hbudget, hηe, herr]
    have hpairs := nearFlatADM_delay_pairings (hh _ hpt) (hN _ hpt).1 (hV _ hpt) hu
      (fun v => (hs _ hpt v).2)
    dsimp only at hpairs
    rw [← hmetric _ hpt] at hpairs
    refine ⟨hnear, hpairs.1, hpairs.2, ?_⟩
    intro d hd e he
    have hpd : ((t+d,x) : Four).1 ∈ Icc a (b+ρ) := by
      exact ⟨by linarith [hpt.1, hd.1], by linarith [ht.2, hz.2, hd.2]⟩
    have hdist' : dist ((t+d,x) : Four) (t,x) = d := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      simpa only [add_sub_cancel_left] using abs_of_nonneg hd.1
    simpa only [hdist'] using
      hmod (t+d,x) (t,x) hpd hpt (1+e) ⟨by linarith [he.1], by linarith [he.2]⟩ u hu

/-- Entrywise Lipschitz bounds provide the quadratic metric modulus
uniformly on the bounded graph tangents used by the delay. -/
theorem adm_trace_metric_modulus {g : Metric4} {J : Set Four} {K : ℝ}
    (hK : 0 ≤ K) (hg : ∀ p ∈ J, ∀ q ∈ J, ∀ i j,
      |g p i j - g q i j| ≤ K * dist p q)
    {p q : Four} (hp : p ∈ J) (hq : q ∈ J) {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 2)
    {u : Space3} (hu : ‖u‖ ≤ 9) :
    metricPair (g p) (s,u) (s,u) ≤ metricPair (g q) (s,u) (s,u) + (1296*K) * dist p q := by
  have hcoord (i : Index) : |at4 (s,u) i| ≤ 9 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change |s| ≤ 9
      rw [abs_of_nonneg (zero_le_one.trans hs.1)]
      linarith [hs.2]
    · change |u j| ≤ 9
      exact (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u j : |u j| ≤ ‖u‖).trans hu
  have hΔ (i j : Index) : (g p i j - g q i j) * at4 (s,u) i * at4 (s,u) j ≤
      (K * dist p q) * 9 * 9 := by
    have hC : 0 ≤ K * dist p q := mul_nonneg hK dist_nonneg
    calc
      _ ≤ |(g p i j - g q i j) * at4 (s,u) i * at4 (s,u) j| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul
          (mul_le_mul (hg p hp q hq i j) (hcoord i) (abs_nonneg _) hC)
          (hcoord j) (abs_nonneg _) (by positivity)
  have hsum : metricPair (g p) (s,u) (s,u) - metricPair (g q) (s,u) (s,u) ≤
      (1296*K) * dist p q := by
    unfold metricPair
    simp only [← Finset.sum_sub_distrib, ← sub_mul]
    have hh := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset Index)) =>
      Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset Index)) => hΔ i j
    simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hh
    convert hh using 1
    ring
  linarith only [hsum]

/-- A coordinate time segment supplies the observation room on a near-flat
slab. -/
theorem reaches_vertical_of_nonpos {g : Metric4} {J : Set ℝ} {a b : ℝ} {x : Space3}
    (hab : a ≤ b) (hJ : Icc a b ⊆ J)
    (hV : ∀ t ∈ Icc a b, metricPair (g (t,x)) (1,0) (1,0) ≤ 0) :
    Reaches g J (a,x) (b,x) := by
  rcases eq_or_lt_of_le hab with rfl | hab
  · exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    have h := causalPiece_delayed_affine (x := x) (y := x)
      (delay := fun _ => 0) (speed := fun _ => 0) hab contDiff_const
      (fun t _ => hasDerivAt_const t (0 : ℝ)) (fun t ht => by simpa using hJ ht)
      (fun _ _ => le_rfl) (fun t ht => by simpa using hV t ht)
    simpa using h

end QG.Scalar.Fields
