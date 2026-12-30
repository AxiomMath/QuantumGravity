import QG.Scalar.Fields.SplitStress.LabSplitTriple
import QG.Boson.Removal.Bounded

/-! Bounded mixed removal and strong convergence on the original Hilbert space with all
spectator occupations. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.Removal
open private kernelMeasure integrand term sectorMass sectorMass_nonneg sum_sectorMass_le
  raw_measurable form_bound form_eq_tsum sesquilinearForm from QG.Boson.Removal.Bounded
open private schur_weight_left schur_weight_right from QG.Scalar.Fields.SplitStress.LabSplitTriple
open private weight_measurable from QG.Boson.Removal
open private integral_mul_le_sqrt from QG.Boson.TripleBound

set_option autoImplicit false

private abbrev KernelPoint (n : ℕ) := (Modes 1 × Modes 1) × Modes n

variable {H : Hilbert} (S : Sectors H) {ω : Space3 → ℝ}
variable {D : Modes 1 × Modes 1 → ℝ} {C : ℝ}

private def weightedRaw (ω : Space3 → ℝ) (v : H.E) (n : ℕ) (q : Modes 1 × Modes n) : ℂ :=
  (weight ω q.1 q.2 : ℂ) * raw (S.wave (1 + n) v) q.1 q.2

private theorem weightedRaw_sq (hω : ∀ k, 0 ≤ ω k) (hm : Measurable ω)
    (v : H.E) (n : ℕ) :
    (∫ q, ‖weightedRaw S ω v n q‖ ^ 2 ∂(dm 1).prod (dm n)) ≤ 2 * sectorMass S v (1 + n) := by
  simpa only [weightedRaw, sectorMass, Nat.cast_one, one_add_one_eq_two, pow_one] using
    (weighted_removal_integral_sq (d := 1) hω hm (S.valid (1 + n) v))

private theorem integrand_measurable {M : Removal.Kernel 1 1}
    (v w : H.E) (n : ℕ) (hM : AEStronglyMeasurable (M n) (kernelMeasure 1 1 n)) :
    AEStronglyMeasurable (integrand S M v w n) (kernelMeasure 1 1 n) := by
  have hl := (raw_measurable (S.valid (1 + n) v)).comp_quasiMeasurePreserving
    (triple_fst_quasiMeasurePreserving (ν := dm 1))
  have hr := (raw_measurable (S.valid (1 + n) w)).comp_quasiMeasurePreserving
    (triple_snd_quasiMeasurePreserving (μ := dm 1))
  exact (hM.mul (Complex.continuous_conj.comp_aestronglyMeasurable hl)).mul hr

private theorem integrand_le {M : Removal.Kernel 1 1}
    (v w : H.E) {n : ℕ} {p : KernelPoint n} {d : ℝ}
    (hb : ‖M n p‖ ≤ d * weight ω p.1.1 p.2 * weight ω p.1.2 p.2) :
    ‖integrand S M v w n p‖ ≤
      d * ‖weightedRaw S ω v n (p.1.1, p.2)‖ * ‖weightedRaw S ω w n (p.1.2, p.2)‖ := by
  have ha : 0 ≤ weight ω p.1.1 p.2 := Real.sqrt_nonneg _
  have hb' : 0 ≤ weight ω p.1.2 p.2 := Real.sqrt_nonneg _
  simp only [integrand, weightedRaw, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb']
  calc
    _ ≤ (d * weight ω p.1.1 p.2 * weight ω p.1.2 p.2) *
        ‖raw (S.wave (1 + n) v) p.1.1 p.2‖ * ‖raw (S.wave (1 + n) w) p.1.2 p.2‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

private theorem schur_term_bound {M : Removal.Kernel 1 1}
    (hω : ∀ k, 0 ≤ ω k) (hm : Measurable ω) (hD : Measurable D) (hD₀ : ∀ p, 0 ≤ D p)
    (hC : 0 ≤ C)
    (hRow : ∀ a, Integrable (fun b => D (a,b)) (dm 1) ∧ (∫ b, D (a,b) ∂dm 1) ≤ C)
    (hCol : ∀ b, Integrable (fun a => D (a,b)) (dm 1) ∧ (∫ a, D (a,b) ∂dm 1) ≤ C)
    (hM : ∀ n, AEStronglyMeasurable (M n) (kernelMeasure 1 1 n))
    (hb : ∀ n, ∀ᵐ p ∂kernelMeasure 1 1 n,
      ‖M n p‖ ≤ D p.1 * weight ω p.1.1 p.2 * weight ω p.1.2 p.2)
    (v w : H.E) (n : ℕ) :
    Integrable (integrand S M v w n) (kernelMeasure 1 1 n) ∧
      ‖term S M v w n‖ ≤ (2 * C) *
        (Real.sqrt (sectorMass S v (1 + n)) * Real.sqrt (sectorMass S w (1 + n))) := by
  obtain ⟨hi, hle, _, hright⟩ := labSplitTriple_bound
    (weighted_removal_memLp hω hm (S.valid (1 + n) v))
    (weighted_removal_memLp hω hm (S.valid (1 + n) w)) hD hD₀ hRow hCol
    (integrand_measurable S v w n (hM n)) ((hb n).mono fun p hp => integrand_le S v w hp)
  refine ⟨hi, hle.trans ?_⟩
  calc
    _ ≤ Real.sqrt (C * (2 * sectorMass S v (1 + n))) *
        Real.sqrt (C * (2 * sectorMass S w (1 + n))) := by
      gcongr
      · exact weightedRaw_sq S hω hm v n
      · exact hright.trans (mul_le_mul_of_nonneg_left (weightedRaw_sq S hω hm w n) hC)
    _ = _ := by
      have hfactor (x : ℝ) : C * (2 * x) = (2 * C) * x := by ring
      simp only [hfactor]
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * C), Real.sqrt_mul (by positivity : 0 ≤ 2 * C)]
      calc
        _ = (Real.sqrt (2 * C)) ^ 2 *
          (Real.sqrt (sectorMass S v (1 + n)) * Real.sqrt (sectorMass S w (1 + n))) := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * C)]

private theorem schur_nonneg (hD₀ : ∀ p, 0 ≤ D p)
    (hRow : ∀ a, Integrable (fun b => D (a,b)) (dm 1) ∧ (∫ b, D (a,b) ∂dm 1) ≤ C) : 0 ≤ C :=
  (integral_nonneg fun b => hD₀ (Classical.choice (inferInstance : Nonempty (Modes 1)), b)).trans
    (hRow _).2

/-- A common active Schur envelope with both marginals bounded by `C` gives
the paired one-leg removal form a bounded operator of norm at most `2 * C`. -/
theorem labSplitSchur_bounded_form {M : Removal.Kernel 1 1}
    (hω : ∀ k, 0 ≤ ω k) (hm : Measurable ω) (hD : Measurable D) (hD₀ : ∀ p, 0 ≤ D p)
    (hRow : ∀ a, Integrable (fun b => D (a,b)) (dm 1) ∧ (∫ b, D (a,b) ∂dm 1) ≤ C)
    (hCol : ∀ b, Integrable (fun a => D (a,b)) (dm 1) ∧ (∫ a, D (a,b) ∂dm 1) ≤ C)
    (hM : ∀ n, AEStronglyMeasurable (M n) (((dm 1).prod (dm 1)).prod (dm n)))
    (hb : ∀ n, ∀ᵐ p ∂((dm 1).prod (dm 1)).prod (dm n),
      ‖M n p‖ ≤ D p.1 * weight ω p.1.1 p.2 * weight ω p.1.2 p.2) :
    ∃ T : Op H, ‖T‖ ≤ 2 * C ∧ ∀ v w, ⟪v,T w⟫_ℂ = Removal.form S M v w := by
  have hC := schur_nonneg hD₀ hRow
  have hC₂ : 0 ≤ 2 * C := by positivity
  have hn := schur_term_bound S hω hm hD hD₀ hC hRow hCol hM hb
  have hf := form_bound (M := M) S (2 * C) hC₂ (fun v w n => (hn v w n).2)
  let B := sesquilinearForm S (fun v w n => (hn v w n).1) (fun v w => (hf v w).1.of_norm)
  let A := InnerProductSpace.continuousLinearMapOfBilin
    (B.mkContinuous₂ (2 * C) (fun v w => (hf v w).2))
  let T := ContinuousLinearMap.adjoint A
  have hT (v w : H.E) : ⟪v,T w⟫_ℂ = Removal.form S M v w := by
    change ⟪v, ContinuousLinearMap.adjoint A w⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact InnerProductSpace.continuousLinearMapOfBilin_apply _ v w
  refine ⟨T, T.opNorm_le_bound hC₂ ?_, hT⟩
  intro w
  by_cases hv : T w = 0
  · rw [hv, norm_zero]
    exact mul_nonneg hC₂ (norm_nonneg _)
  · have hbnd := (hf (T w) w).2
    rw [← hT, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), pow_two, mul_right_comm] at hbnd
    exact le_of_mul_le_mul_right hbnd (norm_pos_iff.mpr hv)

private theorem schur_error_term {n : ℕ} {g h : Modes 1 × Modes n → ℂ}
    {E : KernelPoint n → ℝ} {z : KernelPoint n → ℂ}
    (hg : MemLp g 2 ((dm 1).prod (dm n))) (hh : MemLp h 2 ((dm 1).prod (dm n)))
    (hD : Measurable D) (hD₀ : ∀ p, 0 ≤ D p)
    (hRow : ∀ a, Integrable (fun b => D (a,b)) (dm 1) ∧ (∫ b, D (a,b) ∂dm 1) ≤ C)
    (hE : AEStronglyMeasurable E (kernelMeasure 1 1 n)) (hE₀ : ∀ p, 0 ≤ E p)
    (hED : ∀ᵐ p ∂kernelMeasure 1 1 n, E p ≤ D p.1)
    (hVi : Integrable (fun p => E p * ‖h (p.1.2, p.2)‖ ^ 2) (kernelMeasure 1 1 n))
    (hz : Integrable z (kernelMeasure 1 1 n))
    (hb : ∀ᵐ p ∂kernelMeasure 1 1 n, ‖z p‖ ≤ E p * ‖g (p.1.1,p.2)‖ * ‖h (p.1.2,p.2)‖) :
    ‖∫ p, z p ∂kernelMeasure 1 1 n‖ ≤
      Real.sqrt (C * ∫ q, ‖g q‖ ^ 2 ∂(dm 1).prod (dm n)) *
        Real.sqrt (∫ p, E p * ‖h (p.1.2, p.2)‖ ^ 2 ∂kernelMeasure 1 1 n) := by
  let U (p : KernelPoint n) := Real.sqrt (D p.1) * ‖g (p.1.1,p.2)‖
  let V (p : KernelPoint n) := Real.sqrt (E p) * ‖h (p.1.2,p.2)‖
  have hU₀ (p : KernelPoint n) : 0 ≤ U p := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hV₀ (p : KernelPoint n) : 0 ≤ V p := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hUSq (p : KernelPoint n) : U p ^ 2 = D p.1 * ‖g (p.1.1,p.2)‖ ^ 2 := by
    rw [show U p = _ from rfl, mul_pow, Real.sq_sqrt (hD₀ p.1)]
  have hVSq (p : KernelPoint n) : V p ^ 2 = E p * ‖h (p.1.2,p.2)‖ ^ 2 := by
    rw [show V p = _ from rfl, mul_pow, Real.sq_sqrt (hE₀ p)]
  obtain ⟨hUi, hUb⟩ := schur_weight_left hD hD₀
    (hg.integrable_norm_pow (by decide)) (fun _ => sq_nonneg _) hRow
  have hU : MemLp U 2 (kernelMeasure 1 1 n) := by
    have hUm : AEStronglyMeasurable U (kernelMeasure 1 1 n) :=
      (hD.comp measurable_fst).sqrt.aestronglyMeasurable.mul
        (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
          (triple_fst_quasiMeasurePreserving (ν := dm 1))).norm
    exact (memLp_two_iff_integrable_sq hUm).2 (hUi.congr (ae_of_all _ fun p => (hUSq p).symm))
  have hV : MemLp V 2 (kernelMeasure 1 1 n) := by
    have hVm : AEStronglyMeasurable V (kernelMeasure 1 1 n) :=
      (Real.continuous_sqrt.comp_aestronglyMeasurable hE).mul
        (hh.aestronglyMeasurable.comp_quasiMeasurePreserving
          (triple_snd_quasiMeasurePreserving (μ := dm 1))).norm
    exact (memLp_two_iff_integrable_sq hVm).2 (hVi.congr (ae_of_all _ fun p => (hVSq p).symm))
  have hBound : ∀ᵐ p ∂kernelMeasure 1 1 n, ‖z p‖ ≤ U p * V p := by
    filter_upwards [hb, hED] with p hp hle
    refine hp.trans ?_
    calc
      _ = (Real.sqrt (E p) * ‖g (p.1.1,p.2)‖) * V p := by
        dsimp only [V]
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (hE₀ p), ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (norm_nonneg _)) (hV₀ p)
  calc
    _ ≤ ∫ p, ‖z p‖ ∂kernelMeasure 1 1 n := norm_integral_le_integral_norm z
    _ ≤ ∫ p, U p * V p ∂kernelMeasure 1 1 n := integral_mono_ae hz.norm (hU.integrable_mul hV) hBound
    _ ≤ Real.sqrt (∫ p, U p ^ 2 ∂kernelMeasure 1 1 n) *
        Real.sqrt (∫ p, V p ^ 2 ∂kernelMeasure 1 1 n) :=
      integral_mul_le_sqrt hU hV hU₀ hV₀
    _ ≤ _ := by
      simp_rw [hUSq, hVSq]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hUb) (Real.sqrt_nonneg _)

private theorem sum_schur_error {u : ℕ → ℂ} {I : ℕ → ℝ} {K : ℝ}
    (v : H.E) (hK : 0 ≤ K) (hI₀ : ∀ n, 0 ≤ I n) (hI : Summable I)
    (hu : ∀ n, ‖u n‖ ≤ K * (Real.sqrt (sectorMass S v (1 + n)) * Real.sqrt (I n))) :
    ‖∑' n, u n‖ ≤ K * ‖v‖ * Real.sqrt (∑' n, I n) := by
  have hs (s : Finset ℕ) : ∑ n ∈ s, ‖u n‖ ≤ K * ‖v‖ * Real.sqrt (∑' n, I n) := by
    calc
      _ ≤ ∑ n ∈ s, K * (Real.sqrt (sectorMass S v (1 + n)) * Real.sqrt (I n)) :=
        Finset.sum_le_sum fun n _ => hu n
      _ ≤ K * (Real.sqrt (∑ n ∈ s, sectorMass S v (1 + n)) * Real.sqrt (∑ n ∈ s, I n)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Real.sum_sqrt_mul_sqrt_le s (fun n => sectorMass_nonneg S v (1 + n)) hI₀) hK
      _ ≤ K * (Real.sqrt (‖v‖ ^ 2) * Real.sqrt (∑' n, I n)) := by
        gcongr
        · exact sum_sectorMass_le S v 1 s
        · exact hI.sum_le_tsum _ (fun n _ => hI₀ n)
      _ = _ := by rw [Real.sqrt_sq (norm_nonneg v), mul_assoc]
  have hu' := summable_of_sum_le (fun n => norm_nonneg (u n)) hs
  exact (norm_tsum_le_tsum_norm hu').trans (hu'.tsum_le_of_sum_le hs)

/-- Sectorwise almost-everywhere convergence under a shared Schur envelope gives
strong convergence of the representing operators on the entire Hilbert space. -/
theorem labSplitSchur_tendsto {M : ℕ → Removal.Kernel 1 1} {N : Removal.Kernel 1 1}
    {T : ℕ → Op H} {L : Op H}
    (hω : ∀ k, 0 ≤ ω k) (hm : Measurable ω) (hD : Measurable D) (hD₀ : ∀ p, 0 ≤ D p)
    (hRow : ∀ a, Integrable (fun b => D (a,b)) (dm 1) ∧ (∫ b, D (a,b) ∂dm 1) ≤ C)
    (hCol : ∀ b, Integrable (fun a => D (a,b)) (dm 1) ∧ (∫ a, D (a,b) ∂dm 1) ≤ C)
    (hM : ∀ j n, AEStronglyMeasurable (M j n) (((dm 1).prod (dm 1)).prod (dm n)))
    (hN : ∀ n, AEStronglyMeasurable (N n) (((dm 1).prod (dm 1)).prod (dm n)))
    (hbM : ∀ j n, ∀ᵐ p ∂((dm 1).prod (dm 1)).prod (dm n),
      ‖M j n p‖ ≤ D p.1 * weight ω p.1.1 p.2 * weight ω p.1.2 p.2)
    (hbN : ∀ n, ∀ᵐ p ∂((dm 1).prod (dm 1)).prod (dm n),
      ‖N n p‖ ≤ D p.1 * weight ω p.1.1 p.2 * weight ω p.1.2 p.2)
    (hlim : ∀ n, ∀ᵐ p ∂((dm 1).prod (dm 1)).prod (dm n), Tendsto (fun j => M j n p) atTop (𝓝 (N n p)))
    (hT : ∀ j v w, ⟪v,T j w⟫_ℂ = Removal.form S (M j) v w)
    (hL : ∀ v w, ⟪v,L w⟫_ℂ = Removal.form S N v w) (w : H.E) :
    Tendsto (fun j => T j w) atTop (𝓝 (L w)) := by
  have hC := schur_nonneg hD₀ hRow
  let D₂ (p : Modes 1 × Modes 1) := 2 * D p
  have hD₂ : Measurable D₂ := measurable_const.mul hD
  have hD₂₀ (p : Modes 1 × Modes 1) : 0 ≤ D₂ p := mul_nonneg (by norm_num) (hD₀ p)
  have hRow₂ (a : Modes 1) :
      Integrable (fun b => D₂ (a,b)) (dm 1) ∧ (∫ b, D₂ (a,b) ∂dm 1) ≤ 2 * C := by
    refine ⟨(hRow a).1.const_mul 2, ?_⟩
    simpa only [D₂, integral_const_mul] using mul_le_mul_of_nonneg_left (hRow a).2
      (show (0 : ℝ) ≤ 2 by norm_num)
  have hCol₂ (b : Modes 1) :
      Integrable (fun a => D₂ (a,b)) (dm 1) ∧ (∫ a, D₂ (a,b) ∂dm 1) ≤ 2 * C := by
    refine ⟨(hCol b).1.const_mul 2, ?_⟩
    simpa only [D₂, integral_const_mul] using mul_le_mul_of_nonneg_left (hCol b).2
      (show (0 : ℝ) ≤ 2 by norm_num)
  let Δ (j : ℕ) : Removal.Kernel 1 1 := fun n p => M j n p - N n p
  let W {n : ℕ} (p : KernelPoint n) := weight ω p.1.1 p.2 * weight ω p.1.2 p.2
  -- The envelope forces the difference to vanish where the weight product is zero.
  let E (j n : ℕ) (p : KernelPoint n) := ‖Δ j n p‖ / W p
  have hW₀ {n : ℕ} (p : KernelPoint n) : 0 ≤ W p :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hE₀ (j n : ℕ) (p : KernelPoint n) : 0 ≤ E j n p := div_nonneg (norm_nonneg _) (hW₀ p)
  have hE (j n : ℕ) : AEStronglyMeasurable (E j n) (kernelMeasure 1 1 n) := by
    have hW : Measurable (W (n := n)) :=
      ((weight_measurable hm).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        ((weight_measurable hm).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact (((hM j n).sub (hN n)).norm.aemeasurable.div hW.aemeasurable).aestronglyMeasurable
  have hΔ (j n : ℕ) : ∀ᵐ p ∂kernelMeasure 1 1 n, ‖Δ j n p‖ ≤ D₂ p.1 * W p := by
    filter_upwards [hbM j n, hbN n] with p hp hq
    have h := (norm_sub_le (M j n p) (N n p)).trans (add_le_add hp hq)
    refine h.trans_eq ?_
    dsimp only [D₂, W]
    ring
  have hED (j n : ℕ) : ∀ᵐ p ∂kernelMeasure 1 1 n, E j n p ≤ D₂ p.1 := by
    filter_upwards [hΔ j n] with p hp
    rcases (hW₀ p).eq_or_lt with hz | hpos
    · simpa only [E, ← hz, div_zero] using hD₂₀ p.1
    · exact (div_le_iff₀ hpos).2 hp
  have hEΔ (j n : ℕ) : ∀ᵐ p ∂kernelMeasure 1 1 n,
      ‖Δ j n p‖ ≤ E j n p * weight ω p.1.1 p.2 * weight ω p.1.2 p.2 := by
    filter_upwards [hΔ j n] with p hp
    rw [mul_assoc]
    change ‖Δ j n p‖ ≤ (‖Δ j n p‖ / W p) * W p
    rcases (hW₀ p).eq_or_lt with hz | hpos
    · simpa only [← hz, mul_zero] using hp
    · rw [div_mul_cancel₀ _ hpos.ne']
  -- Keep the right weighted square for dominated convergence before summing sectors.
  let R (n : ℕ) (p : KernelPoint n) := ‖weightedRaw S ω w n (p.1.2,p.2)‖ ^ 2
  let I (j n : ℕ) := ∫ p, E j n p * R n p ∂kernelMeasure 1 1 n
  have hI₀ (j n : ℕ) : 0 ≤ I j n := integral_nonneg fun p => mul_nonneg (hE₀ j n p) (sq_nonneg _)
  have hR (n : ℕ) : AEStronglyMeasurable (R n) (kernelMeasure 1 1 n) :=
    (((weighted_removal_memLp hω hm (S.valid (1 + n) w)).aestronglyMeasurable.comp_quasiMeasurePreserving
      (triple_snd_quasiMeasurePreserving (μ := dm 1))).norm).pow 2
  have hmajor (n : ℕ) : Integrable (fun p => D₂ p.1 * R n p) (kernelMeasure 1 1 n) ∧
      (∫ p, D₂ p.1 * R n p ∂kernelMeasure 1 1 n) ≤ 2 * C * (2 * sectorMass S w (1 + n)) := by
    obtain ⟨hi, hle⟩ := schur_weight_right hD₂ hD₂₀
      ((weighted_removal_memLp hω hm (S.valid (1 + n) w)).integrable_norm_pow (by decide))
      (fun _ => sq_nonneg _) hCol₂
    exact ⟨hi, hle.trans (mul_le_mul_of_nonneg_left (weightedRaw_sq S hω hm w n) (by positivity))⟩
  have hiDom (j n : ℕ) : ∀ᵐ p ∂kernelMeasure 1 1 n, ‖E j n p * R n p‖ ≤ D₂ p.1 * R n p :=
    (hED j n).mono fun p hp => by
      rw [Real.norm_of_nonneg (mul_nonneg (hE₀ j n p) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
  have hi (j n : ℕ) : Integrable (fun p => E j n p * R n p) (kernelMeasure 1 1 n) :=
    (hmajor n).1.mono' ((hE j n).mul (hR n)) (hiDom j n)
  have hIle (j n : ℕ) : ‖I j n‖ ≤ 2 * C * (2 * sectorMass S w (1 + n)) := by
    rw [Real.norm_of_nonneg (hI₀ j n)]
    exact (integral_mono_ae (hi j n) (hmajor n).1
      ((hED j n).mono fun p hp => mul_le_mul_of_nonneg_right hp (sq_nonneg _))).trans
      (hmajor n).2
  have hIlim (n : ℕ) : Tendsto (fun j => I j n) atTop (𝓝 0) := by
    have hpoint : ∀ᵐ p ∂kernelMeasure 1 1 n, Tendsto (fun j => E j n p * R n p) atTop (𝓝 0) := by
      filter_upwards [hlim n] with p hp
      have hd := ((hp.sub_const (N n p)).norm.div_const (W p)).mul_const (R n p)
      simpa only [E, Δ, sub_self, norm_zero, zero_div, zero_mul] using hd
    simpa only [I, Pi.mul_apply, integral_zero] using
      (tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
        (fun p => D₂ p.1 * R n p) (fun j => (hE j n).mul (hR n)) (hmajor n).1 (fun j => hiDom j n) hpoint)
  have hmass : Summable (fun n => sectorMass S w (1 + n)) :=
    summable_of_sum_le (fun n => sectorMass_nonneg S w (1 + n)) (sum_sectorMass_le S w 1)
  have hmajSum : Summable (fun n => 2 * C * (2 * sectorMass S w (1 + n))) :=
    (hmass.mul_left 2).mul_left (2 * C)
  have hIsum (j : ℕ) : Summable (I j) :=
    Summable.of_norm_bounded hmajSum (hIle j)
  have hSumLim : Tendsto (fun j => ∑' n, I j n) atTop (𝓝 0) := by
    simpa only [tsum_zero] using
      (tendsto_tsum_of_dominated_convergence hmajSum hIlim (Eventually.of_forall hIle))
  have hpair (j : ℕ) (v : H.E) : ‖⟪v,T j w - L w⟫_ℂ‖ ≤
      Real.sqrt (2 * C * 2) * ‖v‖ * Real.sqrt (∑' n, I j n) := by
    let boundM := schur_term_bound S hω hm hD hD₀ hC hRow hCol (hM j) (hbM j)
    let boundN := schur_term_bound S hω hm hD hD₀ hC hRow hCol hN hbN
    have hdiff (n : ℕ) :
        integrand S (Δ j) v w n = integrand S (M j) v w n - integrand S N v w n := by
      funext p
      simp only [Pi.sub_apply, integrand, Δ, sub_mul]
    have hterm (n : ℕ) : term S (Δ j) v w n = term S (M j) v w n - term S N v w n := by
      unfold term
      rw [hdiff n]
      exact integral_sub (boundM v w n).1 (boundN v w n).1
    have hib (n : ℕ) : Integrable (integrand S (Δ j) v w n) (kernelMeasure 1 1 n) := by
      rw [hdiff n]
      exact (boundM v w n).1.sub (boundN v w n).1
    have hterms (n : ℕ) : ‖term S (Δ j) v w n‖ ≤ Real.sqrt (2 * C * 2) *
        (Real.sqrt (sectorMass S v (1 + n)) * Real.sqrt (I j n)) := by
      have hle := schur_error_term
        (weighted_removal_memLp hω hm (S.valid (1 + n) v))
        (weighted_removal_memLp hω hm (S.valid (1 + n) w)) hD₂ hD₂₀ hRow₂
        (hE j n) (hE₀ j n) (hED j n) (hi j n) (hib n)
        ((hEΔ j n).mono fun p hp => integrand_le S v w hp)
      change ‖term S (Δ j) v w n‖ ≤
        Real.sqrt (2 * C * ∫ q, ‖weightedRaw S ω v n q‖ ^ 2 ∂(dm 1).prod (dm n)) *
          Real.sqrt (I j n) at hle
      refine hle.trans ?_
      calc
        _ ≤ Real.sqrt (2 * C * (2 * sectorMass S v (1 + n))) * Real.sqrt (I j n) := by
          gcongr
          exact weightedRaw_sq S hω hm v n
        _ = _ := by
          rw [← mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ 2 * C * 2), mul_assoc]
    have hSn := sum_schur_error S v (Real.sqrt_nonneg _) (hI₀ j) (hIsum j) hterms
    have hsumM := (form_bound S (2 * C) (by positivity) (fun v' w' n => (boundM v' w' n).2) v w).1.of_norm
    have hsumN := (form_bound S (2 * C) (by positivity) (fun v' w' n => (boundN v' w' n).2) v w).1.of_norm
    rw [inner_sub_right, hT, hL, form_eq_tsum, form_eq_tsum, ← hsumM.tsum_sub hsumN]
    simpa only [hterm] using hSn
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (g := fun j => Real.sqrt (2 * C * 2) * Real.sqrt (∑' n, I j n))
    (fun _ => norm_nonneg _) (fun j => ?_) ?_
  · by_cases hz : T j w - L w = 0
    · rw [hz, norm_zero]
      positivity
    · have hv := hpair j (T j w - L w)
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), pow_two, mul_right_comm] at hv
      exact le_of_mul_le_mul_right hv (norm_pos_iff.mpr hz)
  · simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hSumLim).const_mul (Real.sqrt (2 * C * 2))

end QG.Scalar.Fields
