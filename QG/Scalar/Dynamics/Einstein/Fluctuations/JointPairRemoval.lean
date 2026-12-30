import QG.Scalar.Dynamics.Einstein.Fluctuations.JointPairRatio
import QG.Boson.Removal.Realizes

/-! Bounded normal forms for up to two active legs on the joint graph. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Removal
open QG.Scalar.Measurements.Laboratory
open private J_meas J_pos firstEnergy secondEnergy regularized conjugated
  raw_inverse_ae pow_mul_inv_pow from QG.Boson.Removal.GraphBounds

private abbrev JointModes (d e n : ℕ) := (Modes d × Modes e) × Modes n

/-- Bounds for a regularized normal form, its conjugation, and the
regularized commutator. Only the energy-ratio majorant changes from
`normal_bounds`. -/
theorem joint_pair_normal_bounds {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 ≤ h)
    (G : ℕ → Op H) (hG : ∀ m, IsSelfAdjoint (G m)) (hw : InverseWaves S (leg h 1) G) (m : ℕ) :
    ∃ C > 0, ∀ {d e : ℕ}, d + e ≤ 2 → ∀ (K : Modes d × Modes e → ℂ),
      MemLp K 2 ((dm d).prod (dm e)) → MemLp (jointCostly (m + 1) K) 2 ((dm d).prod (dm e)) →
      let B := C * Real.sqrt (∫ p, ‖jointCostly (m + 1) K p‖ ^ 2 ∂(dm d).prod (dm e))
      ∃ T U Q : Op H, ‖T‖ ≤ B ∧ ‖U‖ ≤ B ∧ ‖Q‖ ≤ B ∧
        (∀ v w, ⟪v,T w⟫_ℂ = normal S K v (G 1 w)) ∧
        (∀ v, T (G m v) = G m (U v)) ∧
        (∀ v, T (G m v) - G m (T v) = G m (Q (G 1 v))) := by
  obtain ⟨C, hC, hRatios⟩ := joint_pair_ratio_bounds hh m
  refine ⟨9 * C, by positivity, ?_⟩
  intro d e hde K hK hWeighted
  dsimp only
  have hd : d ≤ 2 := by omega
  have he : e ≤ 2 := by omega
  let ω := leg h 1
  have hω (k : Space3) : 0 ≤ ω k := zero_le_one.trans (jointLeg_ge_one hh k)
  have hm : Measurable ω := (measurable_const.mul measurable_norm).add measurable_const
  have hA {n : ℕ} (p : JointModes d e n) : 0 < firstEnergy ω p := J_pos hω _
  have hB {n : ℕ} (p : JointModes d e n) : 0 < secondEnergy ω p := J_pos hω _
  let D (p : Modes d × Modes e) : ℂ := (C : ℂ) * jointCostly (m + 1) K p
  have hD : MemLp D 2 ((dm d).prod (dm e)) := hWeighted.const_mul (C : ℂ)
  have hAm (n : ℕ) : Measurable (@firstEnergy ω d e n) := by
    have hj : Measurable ((J ω : Modes (d + n) → ℝ) ∘ Function.uncurry (@join d n)) :=
      (J_meas hm (d + n)).comp (join_preserving d n).measurable
    have hp : Measurable (fun p : JointModes d e n => (p.1.1, p.2)) :=
      (triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).measurable
    have hc := hj.comp hp
    exact hc
  have hBm (n : ℕ) : Measurable (@secondEnergy ω d e n) := by
    have hj : Measurable ((J ω : Modes (e + n) → ℝ) ∘ Function.uncurry (@join e n)) :=
      (J_meas hm (e + n)).comp (join_preserving e n).measurable
    have hp : Measurable (fun p : JointModes d e n => (p.1.2, p.2)) :=
      (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).measurable
    have hc := hj.comp hp
    exact hc
  let R {n : ℕ} (p : JointModes d e n) : ℝ :=
    C * jointCost (m + 1) p.1.1 * jointCost (m + 1) p.1.2 * weight ω p.1.1 p.2 * weight ω p.1.2 p.2
  have control (r : ∀ n, JointModes d e n → ℝ) (hr : ∀ n, Measurable (r n))
      (hb : ∀ n p, |r n p| ≤ R p) :
      (∀ n, AEStronglyMeasurable (fun p : JointModes d e n => K p.1 * (r n p : ℂ))
        (((dm d).prod (dm e)).prod (dm n))) ∧
      (∀ n, ∀ᵐ p ∂((dm d).prod (dm e)).prod (dm n),
        ‖K p.1 * (r n p : ℂ)‖ ≤ ‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2) := by
    refine ⟨fun n => hK.aestronglyMeasurable.comp_fst.mul
      (hr n).complex_ofReal.aestronglyMeasurable, fun n => ae_of_all _ ?_⟩
    intro p
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hb n p) (norm_nonneg _)).trans_eq ?_
    simp only [D, jointCostly, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hC, abs_of_pos (jointCost_pos _ _)]
    unfold R
    ring
  have bounded (r : ∀ n, JointModes d e n → ℝ) (hr : ∀ n, Measurable (r n))
      (hb : ∀ n p, |r n p| ≤ R p) :
      ∃ V : Op H, ‖V‖ ≤ 9 * C * Real.sqrt (∫ p, ‖jointCostly (m + 1) K p‖ ^ 2 ∂(dm d).prod (dm e)) ∧
        ∀ v w, ⟪v,V w⟫_ℂ = Removal.form S (fun n p => K p.1 * (r n p : ℂ)) v w := by
    obtain ⟨hMeas, hBound⟩ := control r hr hb
    obtain ⟨V, hNorm, hForm⟩ := bounded_form S hd he hω hm hD hMeas hBound
    refine ⟨V, hNorm.trans_eq ?_, hForm⟩
    simp only [D, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC.le, mul_pow,
      integral_const_mul, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le]
    ring
  let rT (n : ℕ) (p : JointModes d e n) := 1 / secondEnergy ω p
  have hrT (n : ℕ) : Measurable (rT n) := measurable_const.div (hBm n)
  have hbT (n : ℕ) (p : JointModes d e n) : |rT n p| ≤ R p := by
    dsimp only [rT]
    rw [abs_of_nonneg (div_nonneg zero_le_one (hB p).le)]
    exact (hRatios hde p.1.1 p.1.2 p.2).1
  obtain ⟨T, ht, hT⟩ := bounded rT hrT hbT
  obtain ⟨U, hu, hU⟩ := bounded (fun _ p => firstEnergy ω p ^ m / secondEnergy ω p ^ (m + 1))
    (fun n => ((hAm n).pow_const m).div ((hBm n).pow_const (m + 1))) (fun _ p => by
      rw [abs_of_nonneg (div_nonneg (pow_nonneg (hA p).le _) (pow_nonneg (hB p).le _))]
      exact (hRatios hde p.1.1 p.1.2 p.2).2.1)
  obtain ⟨Q, hq, hQ⟩ := bounded (fun _ p => firstEnergy ω p ^ m / secondEnergy ω p ^ m - 1)
    (fun n => (((hAm n).pow_const m).div ((hBm n).pow_const m)).sub measurable_const)
    (fun _ p => (hRatios hde p.1.1 p.1.2 p.2).2.2)
  change ∀ v w, ⟪v,T w⟫_ℂ = Removal.form S (regularized ω K) v w at hT
  change ∀ v w, ⟪v,U w⟫_ℂ = Removal.form S (conjugated ω m K) v w at hU
  have hAdj (z v : H.E) : ⟪z,G m v⟫_ℂ = ⟪G m z,v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, (hG m).adjoint_eq]
  refine ⟨T, U, Q, ht, hu, hq, ?_, ?_, ?_⟩
  · intro v w
    rw [hT, Removal.form, normal]
    apply tsum_congr
    intro n
    apply integral_congr_ae
    filter_upwards [(triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae (raw_inverse_ae hw 1 e n w)] with p hp
    simp only [entry, regularized, hp, pow_one, one_div, Complex.ofReal_inv, secondEnergy]
    ring
  · intro v
    apply ext_inner_left ℂ
    intro z
    rw [hAdj, hT, hU]
    unfold Removal.form
    apply tsum_congr
    intro n
    apply integral_congr_ae
    filter_upwards [(triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae (raw_inverse_ae hw m d n z),
      (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae (raw_inverse_ae hw m e n v)] with p hp hq
    simp only [regularized, conjugated, hp, hq, map_mul, map_inv₀, map_pow, Complex.conj_ofReal, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_mul, pow_succ, firstEnergy, secondEnergy]
    field_simp [(Complex.ofReal_ne_zero.mpr (hA p).ne'), (Complex.ofReal_ne_zero.mpr (hB p).ne')]
    ring_nf
    rw [mul_assoc _ (↑(J (leg h 1) (join p.1.1 p.2)) ^ m : ℂ)]
    rw [pow_mul_inv_pow (J (leg h 1) (join p.1.1 p.2))
      (Complex.ofReal_ne_zero.mpr (hA p).ne') m, mul_one]
  · intro v
    apply ext_inner_left ℂ
    intro z
    rw [inner_sub_right, hAdj z (T v), hAdj z (Q (G 1 v)), hT, hT, hQ]
    obtain ⟨hMeas, hBound⟩ := control rT hrT hbT
    have hl := form_integrable_summable (M := regularized ω K) S hd he hω hm hD hMeas hBound z (G m v)
    have hr := form_integrable_summable (M := regularized ω K) S hd he hω hm hD hMeas hBound (G m z) v
    unfold Removal.form
    rw [← hl.2.of_norm.tsum_sub hr.2.of_norm]
    apply tsum_congr
    intro n
    rw [← integral_sub (hl.1 n) (hr.1 n)]
    apply integral_congr_ae
    filter_upwards [(triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae (raw_inverse_ae hw m d n z),
      (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae (raw_inverse_ae hw m e n v),
      (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae (raw_inverse_ae hw 1 e n v)] with p hp hq hr
    simp only [regularized, hp, hq, hr, map_mul, map_inv₀, map_pow, Complex.conj_ofReal, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_sub, pow_one, firstEnergy, secondEnergy]
    dsimp only [ω]
    simp only [← inv_pow]
    have ha : (↑(J (leg h 1) (Removal.join p.1.1 p.2)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hA p).ne'
    have hb : (↑(J (leg h 1) (Removal.join p.1.2 p.2)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hB p).ne'
    field_simp [ha, hb]
    let k := K p.1 * conj (raw (S.wave (d + n) z) p.1.1 p.2) *
      raw (S.wave (e + n) v) p.1.2 p.2
    linear_combination k * pow_mul_inv_pow _ hb m - k * pow_mul_inv_pow _ ha m

private theorem joint_pair_realizes_kernel {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 ≤ h)
    (G : ℕ → Op H) (hG : ∀ m, IsSelfAdjoint (G m)) (hw : InverseWaves S (leg h 1) G) (m : ℕ) :
    ∃ C > 0, ∀ {d e : ℕ}, d + e ≤ 2 → ∀ (K : Modes d × Modes e → ℂ) {B : ℝ}, 0 ≤ B →
      MemLp K 2 ((dm d).prod (dm e)) → MemLp (jointCostly (m + 1) K) 2 ((dm d).prod (dm e)) →
      (∫ p, ‖jointCostly (m + 1) K p‖ ^ 2 ∂(dm d).prod (dm e)) ≤ B ^ 2 →
      Realizes S G m (fun u v => symbol K (configuration u) (configuration v)) (C * B) := by
  obtain ⟨C, hC, hbounds⟩ := joint_pair_normal_bounds S hh G hG hw m
  refine ⟨C, hC, ?_⟩
  intro d e hde K B hB hK hcK hnorm
  obtain ⟨T, U, Q, ht, hu, hq, hpair, hU, hQ⟩ := hbounds hde K hK hcK
  have hnorm' : C * Real.sqrt (∫ p, ‖jointCostly (m + 1) K p‖ ^ 2 ∂(dm d).prod (dm e)) ≤
      C * B :=
    mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hnorm).trans_eq (Real.sqrt_sq hB)) hC.le
  refine ⟨T, U, Q, ht.trans hnorm', hu.trans hnorm', hq.trans hnorm', ?_, hU, hQ⟩
  intro u v w hv
  rw [hpair, hv, normal_coherent S hK (config_valid u) (config_valid v)]
  rfl

end QG.Scalar.Dynamics.Einstein
