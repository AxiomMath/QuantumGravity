import QG.Scalar.Fields.SplitStress.LabSplitHigherNormal
import QG.Scalar.Fields.SplitStress.LabSplitWeightedTriple

/-! A Schur bound for finite-degree normal kernels on the third joint energy graph. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal QG.Spectral
open private kernelMeasure integrand term sectorMass raw_measurable form_bound sesquilinearForm
  from QG.Boson.Removal.Bounded
open private J_meas J_pos secondEnergy raw_inverse_ae from QG.Boson.Removal.GraphBounds
open private inverse_cube_le_joint_weights from QG.Scalar.Fields.SplitStress.LabSplitHigherNormal
open private Sectors.inverse_waves from QG.Boson.Scale

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {d e : ℕ}

private theorem higher_schur_term_bound (S : Sectors H) {ω : Space3 → ℝ}
    {M : Removal.Kernel d e} {D E : Modes d × Modes e → ℝ} {B : ℝ}
    (hω : ∀ k, 0 ≤ ω k) (hm : Measurable ω)
    (hD : Measurable D) (hD₀ : ∀ p, 0 ≤ D p) (hE : Measurable E) (hE₀ : ∀ p, 0 ≤ E p) (hB : 0 ≤ B)
    (hRow : ∀ a, Integrable (fun b => D (a, b)) (dm e) ∧ (∫ b, D (a, b) ∂dm e) ≤ B)
    (hCol : ∀ b, Integrable (fun a => E (a, b)) (dm d) ∧ (∫ a, E (a, b) ∂dm d) ≤ B)
    (hM : ∀ n, AEStronglyMeasurable (M n) (kernelMeasure d e n))
    (hb : ∀ n, ∀ᵐ p ∂kernelMeasure d e n,
      ‖M n p‖ ≤ Real.sqrt (D p.1) * Real.sqrt (E p.1) * weight ω p.1.1 p.2 * weight ω p.1.2 p.2)
    (v w : H.E) (n : ℕ) :
    Integrable (integrand S M v w n) (kernelMeasure d e n) ∧
      ‖term S M v w n‖ ≤ (movingRemovalConstant d * movingRemovalConstant e * B) *
        (Real.sqrt (sectorMass S v (d+n)) * Real.sqrt (sectorMass S w (e+n))) := by
  have hg := weighted_removal_memLp hω hm (S.valid (d+n) v)
  have hh := weighted_removal_memLp hω hm (S.valid (e+n) w)
  have hgv := weighted_removal_integral_sq hω hm (S.valid (d+n) v)
  have hhw := weighted_removal_integral_sq hω hm (S.valid (e+n) w)
  have hLeft := (raw_measurable (S.valid (d+n) v)).comp_quasiMeasurePreserving
    (triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n))
  have hRight := (raw_measurable (S.valid (e+n) w)).comp_quasiMeasurePreserving
    (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n))
  have hz : AEStronglyMeasurable (integrand S M v w n) (kernelMeasure d e n) :=
    ((hM n).mul (Complex.continuous_conj.comp_aestronglyMeasurable hLeft)).mul hRight
  obtain ⟨hi, hle⟩ := labSplitWeightedTriple_bound hg hh hD hD₀ hE hE₀ hRow hCol hz (by
    filter_upwards [hb n] with p hp
    have ha : 0 ≤ weight ω p.1.1 p.2 := Real.sqrt_nonneg _
    have hb' : 0 ≤ weight ω p.1.2 p.2 := Real.sqrt_nonneg _
    simp only [integrand, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb']
    calc
      _ ≤ (Real.sqrt (D p.1) * Real.sqrt (E p.1) * weight ω p.1.1 p.2 * weight ω p.1.2 p.2) *
          ‖raw (S.wave (d+n) v) p.1.1 p.2‖ * ‖raw (S.wave (e+n) w) p.1.2 p.2‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring)
  refine ⟨hi, hle.trans ?_⟩
  calc
    _ ≤ Real.sqrt (B * (((d : ℝ)+1)^d * sectorMass S v (d+n))) *
        Real.sqrt (B * (((e : ℝ)+1)^e * sectorMass S w (e+n))) := by
      gcongr
      · exact hgv
      · exact hhw
    _ = _ := by
      rw [Real.sqrt_mul hB, Real.sqrt_mul hB,
        Real.sqrt_mul (by positivity : 0 ≤ ((d : ℝ)+1)^d),
        Real.sqrt_mul (by positivity : 0 ≤ ((e : ℝ)+1)^e)]
      calc
        _ = (Real.sqrt B)^2 * (movingRemovalConstant d * movingRemovalConstant e) *
            (Real.sqrt (sectorMass S v (d+n)) * Real.sqrt (sectorMass S w (e+n))) := by
          unfold movingRemovalConstant
          ring
        _ = _ := by rw [Real.sq_sqrt hB]; ring

set_option maxHeartbeats 600000 in
/-- A finite-degree kernel dominated in squared norm by separate row and
column envelopes is bounded after three inverse joint energy powers. -/
theorem labSplitHigherWeightedSchur_jointEnergy (S : Sectors H) {h : ℝ} (hh : 0 < h) (hde : d + e ≤ 4)
    {K : Modes d × Modes e → ℂ} {D E : Modes d × Modes e → ℝ} {B : ℝ}
    (hK : Measurable K) (hD : Measurable D) (hD₀ : ∀ p, 0 ≤ D p)
    (hE : Measurable E) (hE₀ : ∀ p, 0 ≤ E p)
    (hKD : ∀ p, ‖K p‖ ^ 2 ≤ D p * E p) (hB : 0 ≤ B)
    (hRow : ∀ a, Integrable (fun b => D (a, b)) (dm e) ∧ (∫ b, D (a, b) ∂dm e) ≤ B)
    (hCol : ∀ b, Integrable (fun a => E (a, b)) (dm d) ∧ (∫ a, E (a, b) ∂dm d) ≤ B) :
    ∃ T : Op H, ‖T‖ ≤ movingRemovalConstant d * movingRemovalConstant e * B ∧
      ∀ v w, ⟪v,T w⟫_ℂ = normal S K v (graphInverse (S.jointEnergy h 1) 3 w) := by
  let Jspec := S.jointEnergy h 1
  let ω := leg h 1
  let M : Removal.Kernel d e := fun _ p => K p.1 * ((1 / secondEnergy ω p ^ 3 : ℝ) : ℂ)
  let C := movingRemovalConstant d * movingRemovalConstant e * B
  have hC : 0 ≤ C := by dsimp only [C, movingRemovalConstant]; positivity
  have hw : InverseWaves S ω (graphInverse Jspec) := by
    apply Sectors.inverse_waves S (S.joint_nonnegative hh (by norm_num)) hh (by norm_num)
    intro m v w hg
    exact ((shellEnergy h 1).spectral_graph S (powerMeas m) v w).mp hg
  have hω (k : Space3) : 1 ≤ ω k := by
    dsimp only [ω, leg]
    exact le_add_of_nonneg_left (mul_nonneg hh.le (norm_nonneg _))
  have hNon (k : Space3) : 0 ≤ ω k := zero_le_one.trans (hω k)
  have hm : Measurable ω := (measurable_const.mul measurable_norm).add measurable_const
  have hM (n : ℕ) : AEStronglyMeasurable (M n) (kernelMeasure d e n) := by
    have hSecond : Measurable (fun p : (Modes d × Modes e) × Modes n => secondEnergy ω p) := by
      change Measurable (fun p : (Modes d × Modes e) × Modes n => J ω (join p.1.2 p.2))
      have hJoin : Measurable (Function.uncurry (@join e n)) := (join_preserving e n).measurable
      exact (J_meas hm (e+n)).comp
        (hJoin.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact ((hK.comp measurable_fst).mul
      (measurable_const.div (hSecond.pow_const (3 : ℕ))).complex_ofReal).aestronglyMeasurable
  have hKernel (p : Modes d × Modes e) : ‖K p‖ ≤ Real.sqrt (D p) * Real.sqrt (E p) := by
    rw [← Real.sqrt_mul (hD₀ p)]
    exact (Real.sqrt_sq (norm_nonneg (K p))).symm.le.trans (Real.sqrt_le_sqrt (hKD p))
  have hb (n : ℕ) : ∀ᵐ p ∂kernelMeasure d e n,
      ‖M n p‖ ≤ Real.sqrt (D p.1) * Real.sqrt (E p.1) * weight ω p.1.1 p.2 * weight ω p.1.2 p.2 := by
    refine ae_of_all _ fun p => ?_
    have hInv : 0 ≤ 1 / secondEnergy ω p ^ 3 :=
      div_nonneg zero_le_one (pow_nonneg (J_pos hNon (join p.1.2 p.2)).le _)
    simp only [M, norm_mul, Complex.norm_real, Real.norm_of_nonneg hInv]
    exact (mul_le_mul (hKernel p.1) (inverse_cube_le_joint_weights hω hde p.1.1 p.1.2 p.2)
      hInv (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq (mul_assoc _ _ _).symm
  have hn := higher_schur_term_bound S hNon hm hD hD₀ hE hE₀ hB hRow hCol hM hb
  have hf := form_bound (M := M) S C hC (fun v w n => (hn v w n).2)
  let F := sesquilinearForm S (fun v w n => (hn v w n).1) (fun v w => (hf v w).1.of_norm)
  let A := InnerProductSpace.continuousLinearMapOfBilin
    (F.mkContinuous₂ C (fun v w => (hf v w).2))
  let T := ContinuousLinearMap.adjoint A
  have hT (v w : H.E) : ⟪v,T w⟫_ℂ = Removal.form S M v w := by
    change ⟪v, ContinuousLinearMap.adjoint A w⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact InnerProductSpace.continuousLinearMapOfBilin_apply _ v w
  refine ⟨T, T.opNorm_le_bound hC ?_, ?_⟩
  · intro w
    by_cases hv : T w = 0
    · rw [hv, norm_zero]
      exact mul_nonneg hC (norm_nonneg _)
    · have hbnd := (hf (T w) w).2
      rw [← hT, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), pow_two, mul_right_comm] at hbnd
      exact le_of_mul_le_mul_right hbnd (norm_pos_iff.mpr hv)
  · intro v w
    change ⟪v,T w⟫_ℂ = normal S K v (graphInverse Jspec 3 w)
    rw [hT, Removal.form, normal]
    apply tsum_congr
    intro n
    apply integral_congr_ae
    filter_upwards [(triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
      (raw_inverse_ae hw 3 e n w)] with p hp
    simp only [entry, M, hp, one_div, Complex.ofReal_inv, secondEnergy]
    ring

/-- A finite-degree kernel with a common bound on both Schur marginals
represents a bounded operator after three inverse joint energy powers. -/
theorem labSplitHigherSchur_jointEnergy (S : Sectors H) {h : ℝ} (hh : 0 < h) (hde : d + e ≤ 4)
    {K : Modes d × Modes e → ℂ} {D : Modes d × Modes e → ℝ} {B : ℝ}
    (hK : Measurable K) (hD : Measurable D) (hD₀ : ∀ p, 0 ≤ D p)
    (hKD : ∀ p, ‖K p‖ ≤ D p) (hB : 0 ≤ B)
    (hRow : ∀ a, Integrable (fun b => D (a, b)) (dm e) ∧ (∫ b, D (a, b) ∂dm e) ≤ B)
    (hCol : ∀ b, Integrable (fun a => D (a, b)) (dm d) ∧ (∫ a, D (a, b) ∂dm d) ≤ B) :
    ∃ T : Op H, ‖T‖ ≤ movingRemovalConstant d * movingRemovalConstant e * B ∧
      ∀ v w, ⟪v,T w⟫_ℂ = normal S K v (graphInverse (S.jointEnergy h 1) 3 w) :=
  labSplitHigherWeightedSchur_jointEnergy S hh hde hK hD hD₀ hD hD₀
    (fun p => (pow_le_pow_left₀ (norm_nonneg _) (hKD p) 2).trans_eq (pow_two _)) hB hRow hCol

end QG.Scalar.Fields
