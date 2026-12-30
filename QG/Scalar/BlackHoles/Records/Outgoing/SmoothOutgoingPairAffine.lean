import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingPairedVolume

/-! Apply the rescaled paired estimate to physical momenta and the
literal single-leg Fourier and total-energy phases. -/

noncomputable section

set_option maxHeartbeats 1500000

open Set Metric MeasureTheory
open scoped InnerProductSpace ContDiff ENNReal

namespace QG.Scalar.Records.SmoothOutgoingHard

open ScalarModel ScalarModel.BH
open private unitBump from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingHardPacket
open private pairedIntegrand from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingPairedVolume

private theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem affine_integral (f : Space3 → ℂ) (p : Space3) {v : ℝ} (hv : 0 < v) :
    (∫ k, f k) = (v ^ 3 : ℝ) • ∫ u, f (p + v • u) := by
  let F : Space3 → ℂ := fun k => f (p + k)
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3, finrank_euclideanSpace]
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure Space3) F v (hR := hv.le)
  rw [hdim] at h
  change _ = (v ^ 3 : ℝ) • ∫ u, F (v • u)
  rw [h, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hv.ne'), one_smul]
  exact (MeasureTheory.integral_add_left_eq_self (μ := volume) f p).symm

private def pairPhysical (c : Constants) (b : Radius) (x j : Space3)
    (S m δ s : ℝ) (k : Space3) : ℂ :=
  (↑(legBump c m δ (s⁻¹ • k) * pairMomentumBump c δ (s⁻¹ • k) (s⁻¹ • j)) : ℂ) *
    cis (c.length * ⟪k,x⟫_ℝ + b.b * (frequency c k + S) ^ 2 / 2)

private theorem frequency_scale (c : Constants) (k : Space3) {s : ℝ} (hs : 0 ≤ s) :
    frequency c (s • k) = s * frequency c k := by
  rw [frequency, frequency, norm_smul, Real.norm_of_nonneg hs]
  ring

/-- Uniform physical one-leg oscillatory bound for a fixed spectator
partner and the sum of all spectator frequencies. -/
theorem pair_physical_bound (c : Constants) (b : Radius) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    ∃ ζ > 0, ∃ C ≥ 0, ∀ {m δ s S : ℝ} {x j : Space3},
      0 < m → 0 < δ → 0 < s → |s * δ / m| ≤ ζ →
      ‖-(m⁻¹ • (c.length • j))‖ ∈ Icc (1/32 : ℝ) 1 →
      |frequency c j - s * (m / 8)| ≤ s * δ →
      0 ≤ frequency c j + S → frequency c j + S ≤ 2 * m →
      b.b * |frequency c j + S - m| ≤ η * m / 2 →
      η ≤ |‖x‖ / m - b.b| →
      ‖∫ k, pairPhysical c b x j S m δ s k‖ ≤
        C * (s * δ / c.length) ^ 3 / (s * δ * (m + ‖x‖)) ^ n := by
  let θ := min (η / (2 * (1 + 4 * (b.b + 1)))) (1 / 4)
  have hb : 0 < b.b := (by norm_num : (0 : ℝ) < 0.5364).trans_le b.shot.1.1.1
  have hθ : 0 < θ := lt_min (div_pos hη (by positivity)) (by norm_num)
  obtain ⟨ζ, hζ, C, hC, hbound⟩ := paired_volume_bound b.b (θ / 3) (by positivity) n
  refine ⟨ζ, hζ, C, hC, ?_⟩
  intro m δ s S x j hm hδ hs hz hP hdet hd₀ hd₁ hclose hout
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let w := s * δ
  let z := w / m
  let P : Space3 := -(m⁻¹ • (c.length • j))
  let d₀ := frequency c j + S
  let Q := m + ‖x‖
  let L := w * Q
  let a := Q⁻¹ • x
  let B := b.b * m / Q
  let d := d₀ / m
  let Δ := (frequency c j - s * (m / 8)) / w
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hw : 0 < w := mul_pos hs hδ
  have hL : 0 < L := mul_pos hw hQ
  have hPn : 0 < ‖P‖ := (by norm_num : (0 : ℝ) < 1/32).trans_le hP.1
  have hv : 0 < w / c.length := div_pos hw hc
  have hPscale : m • P = -(c.length • j) := by
    simp [P, smul_smul, hm.ne']
  have heqNorm : m * ‖P‖ = frequency c j := by
    rw [← Real.norm_of_nonneg hm.le, ← norm_smul, hPscale, norm_neg, norm_smul,
      Real.norm_of_nonneg hc.le, frequency]
  have hunit : ‖‖P‖⁻¹ • P‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hPn.le), inv_mul_cancel₀ hPn.ne']
  have hcentral : a + (B * d / ‖P‖) • P = Q⁻¹ • (x + (b.b * d₀) • (‖P‖⁻¹ • P)) := by
    dsimp only [a, B, d]
    simp only [smul_add, smul_smul]
    congr 2
    field_simp
  have hG := collar_gradient_gap x (‖P‖⁻¹ • P) hm hb hη hd₀ hd₁ hunit hclose hout
  have hG' : 3 * (θ / 3) ≤ ‖a + (B * d / ‖P‖) • P‖ := by
    rw [hcentral, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hQ.le), ← div_eq_inv_mul,
      le_div_iff₀ hQ]
    convert hG using 1
    ring
  have ha : ‖a‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hQ.le), ← div_eq_inv_mul, div_le_iff₀ hQ]
    dsimp [Q]
    linarith
  have hB : B ∈ Icc 0 b.b := by
    refine ⟨by dsimp [B]; positivity, (div_le_iff₀ hQ).mpr ?_⟩
    dsimp [Q]
    nlinarith only [mul_nonneg hb.le (norm_nonneg x)]
  have hd : d ∈ Icc 0 2 := ⟨div_nonneg hd₀ hm.le, (div_le_iff₀ hm).mpr hd₁⟩
  have hΔ : Δ ∈ Icc (-1) 1 := abs_le.mp (by
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw, one_mul]
    exact hdet)
  have hvol := hbound z hz P a B d Δ L hP ha hB hd hΔ hL hG'
  let C₀ := cis (⟪x, m • P⟫_ℝ + b.b * d₀ ^ 2 / 2)
  have hexact (u : Space3) :
      pairPhysical c b x j S m δ s (-j + (w / c.length) • u) =
        C₀ * pairedIntegrand P a B d Δ z L u := by
    let k : Space3 := -j + (w / c.length) • u
    have hk : c.length • k = m • P + w • u := by
      dsimp only [k]
      rw [hPscale, smul_add, smul_neg, smul_smul]
      congr 2
      field_simp
    have hfk : frequency c k = ‖m • P + w • u‖ := by
      rw [← hk, norm_smul, Real.norm_of_nonneg hc.le, frequency]
    have hscale : m • P + w • u = m • (P + z • u) := by
      rw [smul_add, smul_smul]
      congr 2
      dsimp [z]
      field_simp
    have hrad : ‖m • P + w • u‖ - m * ‖P‖ = w * radialDifference P z u := by
      rw [hscale, norm_smul, Real.norm_of_nonneg hm.le, ← mul_sub,
        radialDifference_eq _ _ _ (norm_pos_iff.mp hPn)]
      dsimp [z]
      field_simp
    have hleg : legBump c m δ (s⁻¹ • k) =
        unitBump (Δ + radialDifference P z u) := by
      unfold legBump
      congr 1
      rw [frequency_scale c k (inv_nonneg.mpr hs.le), hfk,
        sub_eq_iff_eq_add.mp hrad, heqNorm]
      dsimp only [Δ, w]
      field_simp
      ring
    have hpair : pairMomentumBump c δ (s⁻¹ • k) (s⁻¹ • j) = unitBump u := by
      unfold pairMomentumBump
      congr 1
      rw [← smul_add, smul_smul]
      have hsum : k + j = (w / c.length) • u := by dsimp [k]; abel
      rw [hsum, smul_smul]
      rw [show (c.length / δ * s⁻¹) * (w / c.length) = 1 by dsimp [w]; field_simp, one_smul]
    have hphase := paired_phase_identity P u x hm (norm_pos_iff.mp hPn)
      (w := w) (d₀ := d₀) (β := b.b)
    have hpos : c.length * ⟪k,x⟫_ℝ = ⟪x,m • P + w • u⟫_ℝ := by
      rw [← hk, real_inner_smul_right, real_inner_comm x]
    have htot : frequency c k + S = d₀ + (‖m • P + w • u‖ - m * ‖P‖) := by
      rw [hfk, heqNorm]
      dsimp [d₀]
      ring
    have harg : c.length * ⟪k,x⟫_ℝ + b.b * (frequency c k + S) ^ 2 / 2 =
        (⟪x,m • P⟫_ℝ + b.b * d₀ ^ 2 / 2) +
          L * (⟪a,u⟫_ℝ + B * (d * radialDifference P z u + z / 2 * radialDifference P z u ^ 2)) := by
      rw [hpos, htot]
      have he : _ = _ := sub_eq_iff_eq_add.mp hphase
      rw [he, add_comm]
    change pairPhysical c b x j S m δ s k = _
    rw [pairPhysical, hleg, hpair, harg, cis_add]
    unfold pairedIntegrand C₀
    ring
  rw [affine_integral _ (-j) hv]
  simp_rw [hexact, integral_const_mul, norm_smul, norm_mul, C₀, cis,
    Complex.norm_exp_I_mul_ofReal, one_mul, Real.norm_of_nonneg (pow_nonneg hv.le _)]
  exact (mul_le_mul_of_nonneg_left hvol (pow_nonneg hv.le _)).trans_eq (by ring)

end QG.Scalar.Records.SmoothOutgoingHard
