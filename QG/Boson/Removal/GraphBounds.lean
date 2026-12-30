import QG.Boson.Removal.Bounded
import QG.Boson.Removal.Ratio

/-! Normal forms regularized by inverse powers of the sector energy. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace QG.Boson.Removal
open ScalarModel

/-- The inverse graph powers act by the corresponding reciprocal sector multipliers. -/
def InverseWaves {H : Hilbert} (S : Sectors H) (ω : Space3 → ℝ) (G : ℕ → Op H) : Prop :=
  ∀ m n (v : H.E), ∀ᵐ k ∂volume,
    S.wave n (G m v) k = (((1 + ∑ i, ω (k i)) ^ m : ℝ) : ℂ)⁻¹ • S.wave n v k

private abbrev JointModes (d e n : ℕ) := (Modes d × Modes e) × Modes n
private abbrev jointMeasure (d e n : ℕ) := ((dm d).prod (dm e)).prod (dm n)

private theorem cost_pos (r : ℕ) {d : ℕ} (a : Modes d) : 0 < cost r a := by
  unfold cost
  refine Finset.prod_pos fun i _ => mul_pos (by positivity) ?_
  unfold removalWeight
  positivity

private theorem cost_le {r s : ℕ} (hrs : r ≤ s) {d : ℕ} (a : Modes d) :
    cost r a ≤ cost s a := by
  unfold cost
  apply Finset.prod_le_prod₀
  · exact fun i _ => mul_nonneg (by positivity) (removalWeight_nonneg _)
  · intro i _
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hrs)
      (removalWeight_nonneg _)

private theorem cost_measurable (r d : ℕ) : Measurable (cost r : Modes d → ℝ) := by
  unfold cost
  refine Finset.measurable_prod _ fun i _ => ?_
  have hi : Measurable (fun a : Modes d => a.1 i) := (measurable_pi_apply i).comp measurable_fst
  exact ((measurable_const.add hi.norm).pow_const r).mul (measurable_removalWeight.comp hi)

private theorem kernel_measurable {d e r : ℕ} {K : Modes d × Modes e → ℂ}
    (hK : MemLp (costly r K) 2 ((dm d).prod (dm e))) :
    AEStronglyMeasurable K ((dm d).prod (dm e)) := by
  have hleft : Measurable (fun p : Modes d × Modes e => (cost r p.1 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((cost_measurable r d).comp measurable_fst)
  have hright : Measurable (fun p : Modes d × Modes e => (cost r p.2 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((cost_measurable r e).comp measurable_snd)
  refine (hK.aestronglyMeasurable.aemeasurable.div
    (hleft.mul hright).aemeasurable).aestronglyMeasurable.congr
    (ae_of_all _ fun p => ?_)
  change costly r K p / ((cost r p.1 : ℂ) * (cost r p.2 : ℂ)) = K p
  rw [costly, mul_assoc, mul_div_cancel_right₀]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (cost_pos r p.1).ne')
    (Complex.ofReal_ne_zero.mpr (cost_pos r p.2).ne')

private theorem J_meas {ω : Space3 → ℝ} (hm : Measurable ω) (n : ℕ) :
    Measurable (J ω : Modes n → ℝ) := by
  unfold J
  exact measurable_const.add (Finset.measurable_sum _ fun i _ =>
    hm.comp ((measurable_pi_apply i).comp measurable_fst))

private theorem J_pos {ω : Space3 → ℝ} (hω : ∀ k, 0 ≤ ω k) {n : ℕ} (x : Modes n) :
    0 < J ω x :=
  zero_lt_one.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hω (x.1 i)))

private theorem raw_inverse_ae {H : Hilbert} {S : Sectors H} {ω : Space3 → ℝ} {G : ℕ → Op H}
    (hw : InverseWaves S ω G) (m d n : ℕ) (v : H.E) :
    ∀ᵐ p ∂(dm d).prod (dm n),
      raw (S.wave (d + n) (G m v)) p.1 p.2 =
        ((J ω (join p.1 p.2) ^ m : ℝ) : ℂ)⁻¹ * raw (S.wave (d + n) v) p.1 p.2 := by
  filter_upwards [ae_join (d := d) (n := n) (hw m (d + n) v)] with p hp
  simp only [raw, hp, Pi.smul_apply, smul_eq_mul, J]
  ring

private def firstEnergy (ω : Space3 → ℝ) {d e n : ℕ} (p : JointModes d e n) : ℝ :=
  J ω (join p.1.1 p.2)

private def secondEnergy (ω : Space3 → ℝ) {d e n : ℕ} (p : JointModes d e n) : ℝ :=
  J ω (join p.1.2 p.2)

private def regularized (ω : Space3 → ℝ) {d e : ℕ} (K : Modes d × Modes e → ℂ) :
    Kernel d e := fun _ p => K p.1 * ((1 / secondEnergy ω p : ℝ) : ℂ)

private def conjugated (ω : Space3 → ℝ) (m : ℕ) {d e : ℕ} (K : Modes d × Modes e → ℂ) :
    Kernel d e := fun _ p =>
  K p.1 * ((firstEnergy ω p ^ m / secondEnergy ω p ^ (m + 1) : ℝ) : ℂ)

private def commutator (ω : Space3 → ℝ) (m : ℕ) {d e : ℕ} (K : Modes d × Modes e → ℂ) :
    Kernel d e := fun _ p =>
  K p.1 * ((firstEnergy ω p ^ m / secondEnergy ω p ^ m - 1 : ℝ) : ℂ)

private def majorant (C : ℝ) (m : ℕ) {d e : ℕ} (K : Modes d × Modes e → ℂ)
    (p : Modes d × Modes e) : ℂ := (C : ℂ) * costly (m + 1) K p

private structure KernelMajorant (ω : Space3 → ℝ) {d e : ℕ} (D : Modes d × Modes e → ℂ)
    (M : Kernel d e) : Prop where
  measurable : ∀ n, AEStronglyMeasurable (M n) (jointMeasure d e n)
  bound : ∀ n, ∀ᵐ p ∂jointMeasure d e n,
    ‖M n p‖ ≤ ‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2

private theorem scaled_kernel_measurable {d e n r : ℕ} {K : Modes d × Modes e → ℂ}
    (hK : MemLp (costly r K) 2 ((dm d).prod (dm e))) {f : JointModes d e n → ℝ}
    (hf : Measurable f) :
    AEStronglyMeasurable (fun p : JointModes d e n => K p.1 * (f p : ℂ)) (jointMeasure d e n) := by
  have hk : AEStronglyMeasurable (fun p : JointModes d e n => K p.1) (jointMeasure d e n) :=
    (kernel_measurable hK).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := (dm d).prod (dm e)) (ν := dm n))
  have hc : AEStronglyMeasurable (fun p : JointModes d e n => (f p : ℂ)) (jointMeasure d e n) :=
    (Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable
  exact hk.mul hc

private theorem ratio_majorants {h s : ℝ} (hh : 0 < h) (hs : 0 ≤ s) (m : ℕ) :
    ∃ C > 0, ∀ {d e : ℕ}, d + e ≤ 2 → ∀ K : Modes d × Modes e → ℂ,
      MemLp (costly (m + 1) K) 2 ((dm d).prod (dm e)) →
      let ω := leg h s
      let D := majorant C m K
      KernelMajorant ω D (regularized ω K) ∧ KernelMajorant ω D (conjugated ω m K) ∧
        KernelMajorant ω D (commutator ω m K) := by
  obtain ⟨C₀, hC₀, hb₀⟩ := ratio_bounds hh hs 0
  obtain ⟨Cₘ, _, hbₘ⟩ := ratio_bounds hh hs m
  let C := max C₀ Cₘ
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro d e hde K hK
  let ω := leg h s
  have hω (k : Space3) : 0 ≤ ω k := add_nonneg (mul_nonneg hh.le (norm_nonneg _)) hs
  have hm : Measurable ω := (measurable_const.mul measurable_norm).add measurable_const
  let A (n : ℕ) := @firstEnergy ω d e n
  let B (n : ℕ) := @secondEnergy ω d e n
  have hA {n : ℕ} (p : JointModes d e n) : 0 < A n p := J_pos hω _
  have hB {n : ℕ} (p : JointModes d e n) : 0 < B n p := J_pos hω _
  let MT := regularized ω K
  let MU := conjugated ω m K
  let MQ := commutator ω m K
  let D := majorant C m K
  have hAm (n : ℕ) : Measurable (A n) := by
    have hj : Measurable ((J ω : Modes (d + n) → ℝ) ∘ Function.uncurry (@join d n)) :=
      (J_meas hm (d + n)).comp (join_preserving d n).measurable
    have hp : Measurable (fun p : JointModes d e n => (p.1.1, p.2)) :=
      (triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).measurable
    have h := hj.comp hp
    exact h
  have hBm (n : ℕ) : Measurable (B n) := by
    have hj : Measurable ((J ω : Modes (e + n) → ℝ) ∘ Function.uncurry (@join e n)) :=
      (J_meas hm (e + n)).comp (join_preserving e n).measurable
    have hp : Measurable (fun p : JointModes d e n => (p.1.2, p.2)) :=
      (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).measurable
    have h := hj.comp hp
    exact h
  have hMT (n : ℕ) : AEStronglyMeasurable (MT n) (jointMeasure d e n) :=
    scaled_kernel_measurable hK (n := n) (f := fun p => 1 / B n p) (measurable_const.div (hBm n))
  have hMU (n : ℕ) : AEStronglyMeasurable (MU n) (jointMeasure d e n) :=
    scaled_kernel_measurable hK (n := n) (f := fun p => A n p ^ m / B n p ^ (m + 1))
      (((hAm n).pow_const m).div ((hBm n).pow_const (m + 1)))
  have hMQ (n : ℕ) : AEStronglyMeasurable (MQ n) (jointMeasure d e n) :=
    scaled_kernel_measurable hK (n := n) (f := fun p => A n p ^ m / B n p ^ m - 1)
      ((((hAm n).pow_const m).div ((hBm n).pow_const m)).sub measurable_const)
  have hfactor (n : ℕ) (p : JointModes d e n) (r : ℝ)
      (hr : |r| ≤ C * cost (m + 1) p.1.1 * cost (m + 1) p.1.2 *
        weight ω p.1.1 p.2 * weight ω p.1.2 p.2) :
      ‖K p.1 * (r : ℂ)‖ ≤ ‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans_eq ?_
    simp only [D, majorant, costly, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hC, abs_of_pos (cost_pos (m + 1) p.1.1),
      abs_of_pos (cost_pos (m + 1) p.1.2)]
    ring
  have hratios (n : ℕ) : ∀ᵐ p ∂jointMeasure d e n,
      ‖MT n p‖ ≤ ‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2 ∧
      ‖MU n p‖ ≤ ‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2 ∧
      ‖MQ n p‖ ≤ ‖D p.1‖ * weight ω p.1.1 p.2 * weight ω p.1.2 p.2 := by
    have ha := (triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := dm d) (ν := dm n)).ae (ae_nonzero_momenta d))
    have hb := (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := dm e) (ν := dm n)).ae (ae_nonzero_momenta e))
    filter_upwards [ha, hb] with p hp hq
    have h₀ := (hb₀ d e n hde p.1.1 p.1.2 p.2 hp hq).1
    have hm := hbₘ d e n hde p.1.1 p.1.2 p.2 hp hq
    have h₀' : 1 / B n p ≤ C₀ * cost 1 p.1.1 * cost 1 p.1.2 *
        weight ω p.1.1 p.2 * weight ω p.1.2 p.2 := by
      simpa only [pow_zero, Nat.zero_add, pow_one, B, secondEnergy, ω] using h₀
    have hweight {r q : ℝ} (hle : r ≤ q) :
        r * weight ω p.1.1 p.2 * weight ω p.1.2 p.2 ≤
          q * weight ω p.1.1 p.2 * weight ω p.1.2 p.2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    have hcmp := hweight (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C₀ Cₘ) (cost_pos (m + 1) p.1.1).le)
      (cost_pos (m + 1) p.1.2).le)
    refine ⟨hfactor n p (1 / B n p) ?_, hfactor n p (A n p ^ m / B n p ^ (m + 1)) ?_,
      hfactor n p _ (hm.2.trans hcmp)⟩
    · rw [abs_of_nonneg (div_nonneg zero_le_one (hB p).le)]
      refine h₀'.trans (hweight ?_)
      exact mul_le_mul
        (mul_le_mul (le_max_left C₀ Cₘ) (cost_le (by omega) p.1.1) (cost_pos 1 p.1.1).le hC.le)
        (cost_le (by omega) p.1.2) (cost_pos 1 p.1.2).le
        (mul_nonneg hC.le (cost_pos (m + 1) p.1.1).le)
    · rw [abs_of_nonneg (div_nonneg (pow_nonneg (hA p).le _) (pow_nonneg (hB p).le _))]
      exact hm.1.trans hcmp
  exact ⟨⟨hMT, fun n => (hratios n).mono fun _ hp => hp.1⟩,
    ⟨hMU, fun n => (hratios n).mono fun _ hp => hp.2.1⟩,
    ⟨hMQ, fun n => (hratios n).mono fun _ hp => hp.2.2⟩⟩

private theorem pow_mul_inv_pow (a : ℂ) (ha : a ≠ 0) (m : ℕ) :
    a ^ m * a⁻¹ ^ m = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ ha, one_pow]

/-- The regularized normal form, its conjugation by an inverse graph power, and the
regularized commutator all have bounds uniform over the removal bidegree. -/
theorem normal_bounds {H : Hilbert} (S : Sectors H) {h s : ℝ} (hh : 0 < h) (hs : 0 ≤ s)
    (G : ℕ → Op H) (hG : ∀ m, IsSelfAdjoint (G m)) (hw : InverseWaves S (leg h s) G) (m : ℕ) :
    ∃ C > 0, ∀ {d e : ℕ}, d + e ≤ 2 → ∀ (K : Modes d × Modes e → ℂ),
      MemLp (costly (m + 1) K) 2 ((dm d).prod (dm e)) →
      let B := C * Real.sqrt (∫ p, ‖costly (m + 1) K p‖ ^ 2 ∂(dm d).prod (dm e))
      ∃ T U Q : Op H, ‖T‖ ≤ B ∧ ‖U‖ ≤ B ∧ ‖Q‖ ≤ B ∧
        (∀ v w, ⟪v,T w⟫_ℂ = normal S K v (G 1 w)) ∧
        (∀ v, T (G m v) = G m (U v)) ∧
        (∀ v, T (G m v) - G m (T v) = G m (Q (G 1 v))) := by
  obtain ⟨C, hC, hBounds⟩ := ratio_majorants hh hs m
  refine ⟨9 * C, by positivity, ?_⟩
  intro d e hde K hK
  dsimp only
  have hd : d ≤ 2 := by omega
  have he : e ≤ 2 := by omega
  let ω := leg h s
  have hω (k : Space3) : 0 ≤ ω k := add_nonneg (mul_nonneg hh.le (norm_nonneg _)) hs
  have hm : Measurable ω := (measurable_const.mul measurable_norm).add measurable_const
  have hA {n : ℕ} (p : JointModes d e n) : 0 < firstEnergy ω p := J_pos hω _
  have hB {n : ℕ} (p : JointModes d e n) : 0 < secondEnergy ω p := J_pos hω _
  let D := majorant C m K
  have hD : MemLp D 2 ((dm d).prod (dm e)) := hK.const_mul (C : ℂ)
  obtain ⟨hMT, hMU, hMQ⟩ := hBounds hde K hK
  obtain ⟨T, ht, hT⟩ := bounded_form S hd he hω hm hD hMT.measurable hMT.bound
  obtain ⟨U, hu, hU⟩ := bounded_form S hd he hω hm hD hMU.measurable hMU.bound
  obtain ⟨Q, hq, hQ⟩ := bounded_form S hd he hω hm hD hMQ.measurable hMQ.bound
  have hnorm : 9 * Real.sqrt (∫ p, ‖D p‖ ^ 2 ∂(dm d).prod (dm e)) =
      (9 * C) * Real.sqrt (∫ p, ‖costly (m + 1) K p‖ ^ 2 ∂(dm d).prod (dm e)) := by
    simp only [D, majorant, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC, mul_pow]
    rw [integral_const_mul, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le, mul_assoc]
  have hAdj (z v : H.E) : ⟪z,G m v⟫_ℂ = ⟪G m z,v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, (hG m).adjoint_eq]
  refine ⟨T, U, Q, ht.trans_eq hnorm, hu.trans_eq hnorm, hq.trans_eq hnorm, ?_, ?_, ?_⟩
  · intro v w
    rw [hT, form, normal]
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
    unfold form
    apply tsum_congr
    intro n
    apply integral_congr_ae
    filter_upwards [(triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae (raw_inverse_ae hw m d n z),
      (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae (raw_inverse_ae hw m e n v)] with p hp hq
    simp only [regularized, conjugated, hp, hq, map_mul, map_inv₀, map_pow, Complex.conj_ofReal, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_mul, pow_succ, firstEnergy, secondEnergy]
    field_simp [(Complex.ofReal_ne_zero.mpr (hA p).ne'), (Complex.ofReal_ne_zero.mpr (hB p).ne')]
    ring_nf
    rw [mul_assoc _ (↑(J (leg h s) (join p.1.1 p.2)) ^ m : ℂ)]
    rw [pow_mul_inv_pow (J (leg h s) (join p.1.1 p.2))
      (Complex.ofReal_ne_zero.mpr (hA p).ne') m, mul_one]
  · intro v
    apply ext_inner_left ℂ
    intro z
    rw [inner_sub_right, hAdj z (T v), hAdj z (Q (G 1 v)), hT, hT, hQ]
    have hl := form_integrable_summable S hd he hω hm hD hMT.measurable hMT.bound z (G m v)
    have hr := form_integrable_summable S hd he hω hm hD hMT.measurable hMT.bound (G m z) v
    unfold form
    rw [← hl.2.of_norm.tsum_sub hr.2.of_norm]
    apply tsum_congr
    intro n
    rw [← integral_sub (hl.1 n) (hr.1 n)]
    apply integral_congr_ae
    filter_upwards [(triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae (raw_inverse_ae hw m d n z),
      (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae (raw_inverse_ae hw m e n v),
      (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae (raw_inverse_ae hw 1 e n v)] with p hp hq hr
    simp only [regularized, commutator, hp, hq, hr, map_mul, map_inv₀, map_pow, Complex.conj_ofReal, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_sub, pow_one, firstEnergy, secondEnergy]
    field_simp [(Complex.ofReal_ne_zero.mpr (hA p).ne'), (Complex.ofReal_ne_zero.mpr (hB p).ne')]
    ring_nf
    rw [mul_assoc _ (↑(J (leg h s) (join p.1.1 p.2)) ^ m : ℂ)]
    rw [pow_mul_inv_pow (J (leg h s) (join p.1.1 p.2))
      (Complex.ofReal_ne_zero.mpr (hA p).ne') m, mul_one]

end QG.Boson.Removal
