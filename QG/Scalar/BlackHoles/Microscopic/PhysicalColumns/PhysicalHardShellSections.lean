import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellOscillation
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellNormalization
import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingPairAffine
import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingLegCoordinates

/-! The one-leg Fourier integral of the exact total-momentum shell. -/

noncomputable section

set_option maxHeartbeats 1500000

open Set Metric MeasureTheory QG.ScalarModel QG.Canonical
open QG.ScalarModel.BH hiding raw
open scoped InnerProductSpace ContDiff

namespace QG.Scalar.Microscopic.PhysicalHardShellSections

open PhysicalHardShellCutoffs PhysicalHardShellOscillation PhysicalHardShellNormalization
open QG.Scalar.Records.SmoothOutgoingHard
open private bump leg raw raw_pointwise energy_bound length_pos
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellCutoffs
open private affine_integral cis_add from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingPairAffine

private theorem rescale_bump (a t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    bump a hδ t = unitCutoff ((t - a) / δ) := by
  rw [ContDiffBump.apply, ContDiffBump.apply]
  congr 1
  · change δ / (δ / 2) = 1 / (1 / 2 : ℝ)
    field_simp
  · change (δ / 2)⁻¹ * (t - a) = (1 / 2 : ℝ)⁻¹ * ((t - a) / δ - 0)
    field_simp
    simp

private def physicalLeg (c : Constants) (b : Radius) (x j : Space3) (S : ℝ)
    {e δ : ℝ} (he : 0 < e) (hδ : 0 < δ) (k : Space3) : ℂ :=
  ((leg c he hδ k * bump 0 (sq_pos_of_pos hδ) (‖c.length • (k+j)‖ ^ 2) : ℝ) : ℂ) *
    cis (c.length * ⟪k,x⟫_ℝ + b.b * (frequency c k + S) ^ 2 / 2)

private theorem physical_leg_bound (c : Constants) (b : Radius) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    ∃ ζ > 0, ∃ C ≥ 0, ∀ {m e δ S : ℝ} {x j : Space3}
      (_hm : 0 < m) (he : 0 < e) (hδ : 0 < δ), |δ / m| ≤ ζ →
      ‖-(m⁻¹ • (c.length • j))‖ ∈ Icc (1/32 : ℝ) 1 →
      ( ((frequency c j)^2 - (e/8)^2) / ((e/8)*(δ/16)),
        m * δ / ((e/8)*(δ/16)) ) ∈ coefficientBox →
      0 ≤ frequency c j + S → frequency c j + S ≤ 2 * m →
      b.b * |frequency c j + S - m| ≤ η * m / 2 →
      η ≤ |‖x‖ / m - b.b| →
      ‖∫ k, physicalLeg c b x j S he hδ k‖ ≤
        C * (δ / c.length) ^ 3 / (δ * (m + ‖x‖)) ^ n := by
  let θ := min (η / (2 * (1 + 4 * (b.b + 1)))) (1 / 4)
  have hb : 0 < b.b := (by norm_num : (0 : ℝ) < 0.5364).trans_le b.shot.1.1.1
  have hθ : 0 < θ := lt_min (div_pos hη (by positivity)) (by norm_num)
  obtain ⟨ζ, hζ, C, hC, hbound⟩ := quadratic_volume_bound b.b (θ / 3) (by positivity) n
  refine ⟨ζ, hζ, C, hC, ?_⟩
  intro m e δ S x j hm he hδ hz hP hcoeff hd₀ hd₁ hclose hout
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let z := δ / m
  let P : Space3 := -(m⁻¹ • (c.length • j))
  let d₀ := frequency c j + S
  let Q := m + ‖x‖
  let L := δ * Q
  let a := Q⁻¹ • x
  let B := b.b * m / Q
  let d := d₀ / m
  let R := (e/8)*(δ/16)
  have hR : 0 < R := by dsimp [R]; positivity
  let q : ℝ × ℝ := (((frequency c j)^2 - (e/8)^2) / R, m * δ / R)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hL : 0 < L := mul_pos hδ hQ
  have hPn : 0 < ‖P‖ := (by norm_num : (0 : ℝ) < 1/32).trans_le hP.1
  have hv : 0 < δ / c.length := div_pos hδ hc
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
  have hvol := hbound z hz P a B d L q hP ha hB hd hcoeff hL hG'
  let C₀ := cis (⟪x, m • P⟫_ℝ + b.b * d₀ ^ 2 / 2)
  have hexact (u : Space3) :
      physicalLeg c b x j S he hδ (-j + (δ / c.length) • u) =
        C₀ * scaledIntegrand P a B d z L q u := by
    let k : Space3 := -j + (δ / c.length) • u
    have hk : c.length • k = m • P + δ • u := by
      dsimp only [k]
      rw [hPscale, smul_add, smul_neg, smul_smul]
      congr 2
      field_simp
    have hfk : frequency c k = ‖m • P + δ • u‖ := by
      rw [← hk, norm_smul, Real.norm_of_nonneg hc.le, frequency]
    have hleg : leg c he hδ k = unitCutoff
        (q.1 + q.2 * (2 * ⟪P,u⟫_ℝ + z * ‖u‖ ^ 2)) := by
      unfold leg
      rw [rescale_bump]
      congr 1
      rw [hfk, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
        norm_smul, norm_smul, Real.norm_of_nonneg hm.le, Real.norm_of_nonneg hδ.le]
      dsimp only [q, z, R]
      rw [← heqNorm]
      field_simp
      ring
    have hsum : k + j = (δ / c.length) • u := by dsimp only [k]; abel
    have hmom : bump 0 (sq_pos_of_pos hδ) (‖c.length • (k+j)‖ ^ 2) =
        unitCutoff (‖u‖ ^ 2) := by
      rw [hsum, smul_smul, show c.length * (δ / c.length) = δ by field_simp,
        rescale_bump, sub_zero, norm_smul, Real.norm_of_nonneg hδ.le, mul_pow,
        mul_comm (δ^2), mul_div_cancel_right₀ _ (pow_ne_zero 2 hδ.ne')]
    have hphase := paired_phase_identity P u x hm (norm_pos_iff.mp hPn)
      (w := δ) (d₀ := d₀) (β := b.b)
    have hpos : c.length * ⟪k,x⟫_ℝ = ⟪x,m • P + δ • u⟫_ℝ := by
      rw [← hk, real_inner_smul_right, real_inner_comm x]
    have htot : frequency c k + S = d₀ + (‖m • P + δ • u‖ - m * ‖P‖) := by
      rw [hfk, heqNorm]
      dsimp [d₀]
      ring
    have harg : c.length * ⟪k,x⟫_ℝ + b.b * (frequency c k + S) ^ 2 / 2 =
        (⟪x,m • P⟫_ℝ + b.b * d₀ ^ 2 / 2) +
          L * (⟪a,u⟫_ℝ + B * (d * radialDifference P z u + z / 2 * radialDifference P z u ^ 2)) := by
      rw [hpos, htot]
      have he : _ = _ := sub_eq_iff_eq_add.mp hphase
      rw [he, add_comm]
    change physicalLeg c b x j S he hδ k = _
    rw [physicalLeg, hleg, hmom, harg, cis_add]
    unfold scaledIntegrand scaledBumps C₀
    ring
  rw [affine_integral _ (-j) hv]
  simp_rw [hexact, integral_const_mul, norm_smul, norm_mul, C₀, cis,
    Complex.norm_exp_I_mul_ofReal, one_mul, Real.norm_of_nonneg (pow_nonneg hv.le _)]
  exact (mul_le_mul_of_nonneg_left hvol (pow_nonneg hv.le _)).trans_eq (by ring)


private theorem splice_energy (c : Constants) (i : Fin 8) (k : Space3) (q : Shell 7) :
    Body.energy c (splice i (k,q)) = frequency c k + ∑ j, frequency c (q j) := by
  unfold Body.energy
  rw [Fin.sum_univ_succAbove _ i]
  simp only [splice_same, splice_succAbove]

private theorem splice_momentum (c : Constants) (i : Fin 8) (k : Space3) (q : Shell 7) :
    Body.momentum c (splice i (k,q)) = c.length • (k + ∑ j, q j) := by
  unfold Body.momentum
  rw [Fin.sum_univ_succAbove _ i]
  simp only [splice_same, splice_succAbove]

/-- The unnormalized partial wave of either exact-mean window. -/
theorem raw_collar_bound (c : Constants) (b : Radius) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    ∃ ζ > 0, ∃ C ≥ 0, ∀ {m e δ : ℝ} (_hm : 0 < m) (he : 0 < e) (hδ : 0 < δ),
      δ / m ≤ ζ → |e - m| ≤ δ →
      ∀ i x q, η ≤ |‖x‖ / m - b.b| →
        ‖partialWave c i (ReferenceShell.coefficient c b (raw c he hδ)) x q‖ ≤
          C * (δ / c.length) ^ 3 / (δ * (m + ‖x‖)) ^ n := by
  have hb : 0 < b.b := (by norm_num : (0 : ℝ) < 0.5364).trans_le b.shot.1.1.1
  have hc := length_pos c
  obtain ⟨ζ, hζ, C, hC, hosc⟩ := physical_leg_bound c b hη n
  refine ⟨min ζ (min (1/64) (η/(5*b.b))), lt_min hζ (lt_min (by norm_num) (by positivity)), C, hC, ?_⟩
  intro m e δ hm he hδ hsmall hcenter i x q hout
  have hz : |δ / m| ≤ ζ := by
    rw [abs_of_pos (div_pos hδ hm)]
    exact hsmall.trans (min_le_left ..)
  have hw : δ ≤ m/64 := by
    have h := (div_le_iff₀ hm).mp (hsmall.trans ((min_le_right ..).trans (min_le_left ..)))
    linarith only [h]
  let j : Space3 := ∑ v, q v
  let S : ℝ := ∑ v, frequency c (q v)
  by_cases hsection : ∃ k, raw c he hδ (splice i (k,q)) ≠ 0
  · obtain ⟨k, hk⟩ := hsection
    obtain ⟨hlegs, hmom⟩ := raw_pointwise c hk
    have henergy := energy_bound c hlegs
    rw [splice_momentum, norm_smul, Real.norm_of_nonneg hc.le] at hmom
    rw [splice_energy] at henergy
    have hbase : |frequency c j - frequency c k| ≤ δ := by
      have h := frequency_difference c (-j) k
      rw [show -j - k = -(k + j) by abel, norm_neg, frequency, norm_neg, ← frequency] at h
      exact h.trans hmom
    have hrad : |frequency c j - e/8| ≤ 17*δ/16 := by
      have h := hlegs i
      rw [splice_same] at h
      calc
        _ = |(frequency c j - frequency c k) + (frequency c k - e/8)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hbase,h])
    have hnear : |frequency c j + S - m| ≤ 5*δ/2 := by
      calc
        _ = |(frequency c j - frequency c k) + ((frequency c k + S - e) + (e - m))| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by
          have h := abs_add_le (frequency c k + S - e) (e-m)
          linarith only [hbase,henergy,hcenter,h])
    have hpos (k : Space3) : 0 ≤ frequency c k := mul_nonneg hc.le (norm_nonneg _)
    have hS : 0 ≤ frequency c j + S := add_nonneg (hpos j) (Finset.sum_nonneg fun _ _ => hpos _)
    have hcap : frequency c j + S ≤ 2*m := by linarith only [(abs_le.mp hnear).2, hw, hm]
    have hclose : b.b * |frequency c j + S - m| ≤ η*m/2 := by
      have h' := (le_div_iff₀ (show 0 < 5*b.b by positivity)).mp
        (show (δ/m) ≤ η/(5*b.b) from hsmall.trans ((min_le_right ..).trans (min_le_right ..)))
      have hl := mul_le_mul_of_nonneg_right h' hm.le
      have hr := mul_le_mul_of_nonneg_left hnear hb.le
      have heq : δ / m * (5*b.b) * m = 5*b.b*δ := by field_simp
      rw [heq] at hl
      linarith only [hr, hl]
    have hP : ‖-(m⁻¹ • (c.length • j))‖ ∈ Icc (1/32 : ℝ) 1 := by
      rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le),
        Real.norm_of_nonneg hc.le, ← frequency, ← div_eq_inv_mul]
      exact ⟨(le_div_iff₀ hm).mpr (by linarith only [(abs_le.mp hrad).1, (abs_le.mp hcenter).1, hw, hm]),
        (div_le_iff₀ hm).mpr (by linarith only [(abs_le.mp hrad).2, (abs_le.mp hcenter).2, hw, hm])⟩
    have hR : 0 < (e/8)*(δ/16) := by positivity
    have hzsum : 0 ≤ frequency c j + e/8 := add_nonneg (hpos j) (by positivity)
    have hcoeff : ( ((frequency c j)^2 - (e/8)^2) / ((e/8)*(δ/16)),
        m * δ / ((e/8)*(δ/16)) ) ∈ coefficientBox := by
      constructor
      · apply abs_le.mp
        rw [abs_div, abs_of_pos hR, div_le_iff₀ hR,
          show frequency c j ^ 2 - (e/8)^2 =
            (frequency c j - e/8) * (frequency c j + e/8) by ring,
          abs_mul, abs_of_nonneg hzsum]
        have hsum : frequency c j + e/8 ≤ e/3 := by
          linarith only [(abs_le.mp hrad).2, (abs_le.mp hcenter).1, hw, hm]
        exact (mul_le_mul hrad hsum hzsum (by positivity)).trans
          (by nlinarith only [mul_nonneg he.le hδ.le])
      · refine ⟨by positivity, (div_le_iff₀ hR).mpr ?_⟩
        have h := mul_le_mul_of_nonneg_right
          (show m ≤ 16*e by linarith only [(abs_le.mp hcenter).1, hw, hm]) hδ.le
        nlinarith only [h]
    let T : ℝ := ∏ v, leg c he hδ (q v)
    have hT : T ∈ Icc (0 : ℝ) 1 := by
      refine ⟨Finset.prod_nonneg (fun v _ => ContDiffBump.nonneg _),
        Finset.prod_le_one₀ (fun v _ => ContDiffBump.nonneg _) (fun v _ => ContDiffBump.le_one _)⟩
    have hfactor (p : Space3) :
        cis (c.length * ⟪p,x⟫_ℝ) * ReferenceShell.coefficient c b (raw c he hδ) (splice i (p,q)) =
          (T : ℂ) * physicalLeg c b x j S he hδ p := by
      unfold ReferenceShell.coefficient raw physicalLeg
      rw [splice_energy, splice_momentum, Fin.prod_univ_succAbove _ i]
      simp only [splice_same, splice_succAbove, Complex.ofReal_mul, cis_add, T, j, S]
      ring
    simp_rw [partialWave, hfactor, integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hT.2).trans
      (hosc hm he hδ hz hP hcoeff hS hcap hclose hout)
  · have hzero : partialWave c i (ReferenceShell.coefficient c b (raw c he hδ)) x q = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with k
      have hz : raw c he hδ (splice i (k,q)) = 0 := not_ne_iff.mp (fun hn => hsection ⟨k,hn⟩)
      simp [ReferenceShell.coefficient, hz]
    rw [hzero, norm_zero]
    positivity

end QG.Scalar.Microscopic.PhysicalHardShellSections
