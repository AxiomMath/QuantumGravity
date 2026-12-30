import QG.Scalar.Fields.SplitStress.LabSplitOrdinaryKernels
import QG.Scalar.Fields.SplitStress.LabSplitMixedLimit

/-! Strong mixed and norm-convergent same-sign ordinary split rows. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab

set_option autoImplicit false

private theorem normalization_nonneg : 0 ≤ labSplitFourierNormalization := by
  unfold labSplitFourierNormalization
  positivity

private theorem multiplierLimit {Pn : ℕ → Space3 → Space3 → ℂ} {P : Space3 → Space3 → ℂ}
    (hMeas : ∀ n, Measurable (fun p : Space3 × Space3 => Pn n p.1 p.2))
    (hNorm : ∀ n k l, ‖Pn n k l‖ ≤ 1)
    (hConv : ∀ k l, Tendsto (fun n => Pn n k l) atTop (𝓝 (P k l))) :
    Measurable (fun p : Space3 × Space3 => P p.1 p.2) ∧ ∀ k l, ‖P k l‖ ≤ 1 :=
  ⟨measurable_of_tendsto_metrizable hMeas (tendsto_pi_nhds.2 fun p => hConv p.1 p.2),
    fun k l => le_of_tendsto (hConv k l).norm (Eventually.of_forall fun n => hNorm n k l)⟩

theorem labSplitMixedMultiplierLimit_bounds (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (r : Space3) :
    Measurable (fun p : Space3 × Space3 => labSplitMixedMultiplierLimit R ρ r p.1 p.2) ∧
      ∀ k l, ‖labSplitMixedMultiplierLimit R ρ r k l‖ ≤ 1 :=
  multiplierLimit (labSplitMixedMultiplier_measurable R hρ r)
    (labSplitMixedMultiplier_norm_le R hρ r) (labSplitMixedMultiplier_tendsto R ρ r)

theorem labSplitPureMultiplierLimit_bounds (R : Smoothing) (ρ : ℝ) (r : Space3) :
    Measurable (fun p : Space3 × Space3 => labSplitPureMultiplierLimit R ρ r p.1 p.2) ∧
      ∀ k l, ‖labSplitPureMultiplierLimit R ρ r k l‖ ≤ 1 :=
  multiplierLimit (labSplitPureMultiplier_measurable R ρ r)
    (labSplitPureMultiplier_norm_le R ρ r) (labSplitPureMultiplier_tendsto R ρ r)

theorem labSplitAnnihilationMultiplierLimit_bounds (R : Smoothing) (ρ : ℝ) (r : Space3) :
    Measurable (fun p : Space3 × Space3 => conj (labSplitPureMultiplierLimit R ρ r p.1 p.2)) ∧
      ∀ k l, ‖conj (labSplitPureMultiplierLimit R ρ r k l)‖ ≤ 1 :=
  multiplierLimit (fun n => (labSplitAnnihilationMultiplier R ρ r n).1)
    (fun n => (labSplitAnnihilationMultiplier R ρ r n).2)
    (labSplitAnnihilationMultiplier_tendsto R ρ r)

section Mixed

variable (c : Constants) (R : Smoothing) (h : Mat3) (j j' : Index) (i i' : Component)
variable {ρ : ℝ} (hρ : 0 < ρ) (r : Space3)
variable (hh : h.PosDef) (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16)

/-- The weighted mixed ordinary operator with the Fourier normalization of the amplitude integral. -/
def labSplitOrdinaryMixedOperator (n : ℕ) :
    Lp ℂ 2 (volume : Measure Space3) →L[ℂ] Lp ℂ 2 (volume : Measure Space3) :=
  (labSplitFourierNormalization : ℂ) •
    labSplitMixedOperator c R h j j' i i' ρ (labSplitMixedMultiplier R ρ r n)
      (labSplitMixedMultiplier_measurable R hρ r n) hh hclose
      (labSplitMixedMultiplier_norm_le R hρ r n) hρ

def labSplitOrdinaryMixedOperatorLimit :
    Lp ℂ 2 (volume : Measure Space3) →L[ℂ] Lp ℂ 2 (volume : Measure Space3) :=
  (labSplitFourierNormalization : ℂ) •
    labSplitMixedOperator c R h j j' i i' ρ (labSplitMixedMultiplierLimit R ρ r)
      (labSplitMixedMultiplierLimit_bounds R hρ r).1 hh hclose
      (labSplitMixedMultiplierLimit_bounds R hρ r).2 hρ

theorem labSplitOrdinaryMixedOperator_ae_eq (n : ℕ) (u : Lp ℂ 2 (volume : Measure Space3)) :
    labSplitOrdinaryMixedOperator c R h j j' i i' hρ r hh hclose n u =ᵐ[volume]
      fun k => ∫ l, labSplitOrdinaryMixed c R h j j' i i' ρ r n k l * u l := by
  let P := labSplitMixedMultiplier R ρ r n
  let K := labSplitMixedKernel c R h j j' i i' ρ P
  let v := labSplitMixedOperator c R h j j' i i' ρ P
      (labSplitMixedMultiplier_measurable R hρ r n) hh hclose
      (labSplitMixedMultiplier_norm_le R hρ r n) hρ u
  change ((labSplitFourierNormalization : ℂ) • v : Lp ℂ 2 (volume : Measure Space3)) =ᵐ[volume] _
  have hv : v =ᵐ[volume] fun k => ∫ l, K k l * u l :=
    labSplitMixedOperator_ae_eq c R h j j' i i' ρ P
      (labSplitMixedMultiplier_measurable R hρ r n) hh hclose
      (labSplitMixedMultiplier_norm_le R hρ r n) hρ u
  filter_upwards [Lp.coeFn_smul (labSplitFourierNormalization : ℂ) v, hv] with k hsmul hk
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hk, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun l => by
    simp only [labSplitOrdinaryMixed_eq_kernel c R h j j' i i' ρ r n hρ, K, P, mul_assoc]

/-- Strong convergence of the actual mixed operators on all weighted L² inputs. -/
theorem labSplitOrdinaryMixedOperator_tendsto (u : Lp ℂ 2 (volume : Measure Space3)) :
    Tendsto (fun n => labSplitOrdinaryMixedOperator c R h j j' i i' hρ r hh hclose n u) atTop
      (𝓝 (labSplitOrdinaryMixedOperatorLimit c R h j j' i i' hρ r hh hclose u)) := by
  have hConv := labSplitMixedOperator_tendsto c R h j j' i i' hρ hh hclose
    (labSplitMixedMultiplier_measurable R hρ r) (labSplitMixedMultiplierLimit_bounds R hρ r).1
    (labSplitMixedMultiplier_norm_le R hρ r) (labSplitMixedMultiplierLimit_bounds R hρ r).2
    (labSplitMixedMultiplier_tendsto R ρ r) u
  simpa only [labSplitOrdinaryMixedOperator, labSplitOrdinaryMixedOperatorLimit,
    smul_apply] using hConv.const_smul (labSplitFourierNormalization : ℂ)

/-- The operator bound includes the normalization and holds for the stage and its strong limit. -/
theorem labSplitOrdinaryMixedOperator_norm_le :
    (∀ n, ‖labSplitOrdinaryMixedOperator c R h j j' i i' hρ r hh hclose n‖ ≤
      labSplitFourierNormalization * (labSplitMixedConstant c R * max 1 ρ⁻¹ / ρ ^ 3)) ∧
    ‖labSplitOrdinaryMixedOperatorLimit c R h j j' i i' hρ r hh hclose‖ ≤
      labSplitFourierNormalization * (labSplitMixedConstant c R * max 1 ρ⁻¹ / ρ ^ 3) := by
  simp only [labSplitOrdinaryMixedOperator, labSplitOrdinaryMixedOperatorLimit, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg normalization_nonneg]
  exact ⟨fun n => mul_le_mul_of_nonneg_left (labSplitMixedOperator_norm_le c R h j j' i i' ρ
      (labSplitMixedMultiplier R ρ r n) (labSplitMixedMultiplier_measurable R hρ r n)
      hh hclose (labSplitMixedMultiplier_norm_le R hρ r n) hρ) normalization_nonneg,
    mul_le_mul_of_nonneg_left (labSplitMixedOperator_norm_le c R h j j' i i' ρ
      (labSplitMixedMultiplierLimit R ρ r) (labSplitMixedMultiplierLimit_bounds R hρ r).1
      hh hclose (labSplitMixedMultiplierLimit_bounds R hρ r).2 hρ) normalization_nonneg⟩

end Mixed

private theorem scaledPure_tendsto {c : Constants} {R : Smoothing} {h : Mat3}
    {j j' : Index} {i i' : Component} {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : σ = 1 ∨ σ = -1)
    (hh : h.PosDef) (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16)
    {Pn : ℕ → Space3 → Space3 → ℂ} {P : Space3 → Space3 → ℂ}
    (hPn : ∀ n, Measurable (fun p : Space3 × Space3 => Pn n p.1 p.2))
    (hP : Measurable (fun p : Space3 × Space3 => P p.1 p.2))
    (hPn_le : ∀ n k l, ‖Pn n k l‖ ≤ 1) (hP_le : ∀ k l, ‖P k l‖ ≤ 1)
    (hConv : ∀ k l, Tendsto (fun n => Pn n k l) atTop (𝓝 (P k l)))
    {raw : ℕ → Space3 × Space3 → ℂ}
    (hRaw : ∀ n, raw n = (labSplitFourierNormalization : ℂ) ^ 2 •
      labSplitTimePureKernel c R h j j' i i' ρ σ (Pn n)) :
    ∃ (hn : ∀ n, MemLp (raw n) 2 volume)
      (hf : MemLp ((labSplitFourierNormalization : ℂ) ^ 2 •
        labSplitTimePureKernel c R h j j' i i' ρ σ P) 2 volume),
      Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hf.toLp _)) ∧
        (∀ n, ‖(hn n).toLp (raw n)‖ ≤
          labSplitFourierNormalization ^ 2 * (labSplitTimePureConstant c R / ρ ^ 4)) ∧
        ‖hf.toLp _‖ ≤ labSplitFourierNormalization ^ 2 * (labSplitTimePureConstant c R / ρ ^ 4) := by
  obtain ⟨hn, hf, ht⟩ := labSplitTimePureKernel_tendsto (c := c) (R := R) (j := j) (j' := j')
    (i := i) (i' := i') hρ hσ hh hclose hPn hP hPn_le hP_le hConv
  let K := labSplitTimePureKernel c R h j j' i i' ρ σ
  have hNorm {Q : Space3 → Space3 → ℂ} (hQ : Measurable (fun p : Space3 × Space3 => Q p.1 p.2))
      (hQ_le : ∀ k l, ‖Q k l‖ ≤ 1) (hm : MemLp (K Q) 2 volume) :
      ‖hm.toLp (K Q)‖ ≤ labSplitTimePureConstant c R / ρ ^ 4 := by
    obtain ⟨_, hnorm⟩ := labSplitTimePure_estimate (c := c) (R := R) (j := j) (j' := j')
      (i := i) (i' := i') hρ hσ hh hclose hQ hQ_le
    exact hnorm
  let a : ℂ := (labSplitFourierNormalization : ℂ) ^ 2
  have hStage (n : ℕ) : MemLp (raw n) 2 volume := hRaw n ▸ (hn n).const_smul a
  have hStageLp (n : ℕ) : (hStage n).toLp (raw n) = a • (hn n).toLp (K (Pn n)) := by
    exact ((hStage n).toLp_congr ((hn n).const_smul a) (ae_of_all _ (congrFun (hRaw n)))).trans
      (MemLp.toLp_const_smul a (hn n))
  have ha : ‖a‖ = labSplitFourierNormalization ^ 2 := by
    simp only [a, norm_pow, Complex.norm_real, Real.norm_of_nonneg normalization_nonneg]
  refine ⟨hStage, hf.const_smul a, ?_, ?_, ?_⟩
  · simp only [hStageLp]
    exact ht.const_smul a
  · intro n
    rw [hStageLp, norm_smul, ha]
    exact mul_le_mul_of_nonneg_left (hNorm (hPn n) (hPn_le n) (hn n)) (sq_nonneg _)
  · rw [MemLp.toLp_const_smul a hf, norm_smul, ha]
    exact mul_le_mul_of_nonneg_left (hNorm hP hP_le hf) (sq_nonneg _)

section Pure

variable (c : Constants) (R : Smoothing) (h : Mat3) (j j' : Index) (i i' : Component)
variable {ρ : ℝ} (hρ : 0 < ρ) (r : Space3)
variable (hh : h.PosDef) (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16)

include hρ hh hclose in
/-- The raw two-creation amplitudes converge in product L², with a common bound on their norms. -/
theorem labSplitOrdinaryCreation_tendsto :
    ∃ (hn : ∀ n, MemLp (labSplitOrdinaryCreation c R h j j' i i' ρ r n) 2 volume)
      (hf : MemLp ((labSplitFourierNormalization : ℂ) ^ 2 •
        labSplitTimePureKernel c R h j j' i i' ρ 1 (labSplitPureMultiplierLimit R ρ r)) 2 volume),
      Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hf.toLp _)) ∧
        (∀ n, ‖(hn n).toLp _‖ ≤
          labSplitFourierNormalization ^ 2 * (labSplitTimePureConstant c R / ρ ^ 4)) ∧
        ‖hf.toLp _‖ ≤ labSplitFourierNormalization ^ 2 * (labSplitTimePureConstant c R / ρ ^ 4) :=
  scaledPure_tendsto hρ (Or.inl rfl) hh hclose
    (labSplitPureMultiplier_measurable R ρ r) (labSplitPureMultiplierLimit_bounds R ρ r).1
    (labSplitPureMultiplier_norm_le R ρ r) (labSplitPureMultiplierLimit_bounds R ρ r).2
    (labSplitPureMultiplier_tendsto R ρ r)
    (fun n => funext (labSplitOrdinaryCreation_eq_kernel c R h j j' i i' ρ r n hρ))

include hρ hh hclose in
/-- The raw two-annihilation amplitudes use the negative frequency and the conjugate multiplier. -/
theorem labSplitOrdinaryAnnihilation_tendsto :
    ∃ (hn : ∀ n, MemLp (labSplitOrdinaryAnnihilation c R h j j' i i' ρ r n) 2 volume)
      (hf : MemLp ((labSplitFourierNormalization : ℂ) ^ 2 •
        labSplitTimePureKernel c R h j j' i i' ρ (-1)
          (fun k l => conj (labSplitPureMultiplierLimit R ρ r k l))) 2 volume),
      Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hf.toLp _)) ∧
        (∀ n, ‖(hn n).toLp _‖ ≤
          labSplitFourierNormalization ^ 2 * (labSplitTimePureConstant c R / ρ ^ 4)) ∧
        ‖hf.toLp _‖ ≤ labSplitFourierNormalization ^ 2 * (labSplitTimePureConstant c R / ρ ^ 4) :=
  scaledPure_tendsto hρ (Or.inr rfl) hh hclose
    (fun n => (labSplitAnnihilationMultiplier R ρ r n).1)
    (labSplitAnnihilationMultiplierLimit_bounds R ρ r).1
    (fun n => (labSplitAnnihilationMultiplier R ρ r n).2)
    (labSplitAnnihilationMultiplierLimit_bounds R ρ r).2
    (labSplitAnnihilationMultiplier_tendsto R ρ r)
    (fun n => funext (labSplitOrdinaryAnnihilation_eq_kernel c R h j j' i i' ρ r n hρ))

end Pure

end QG.Scalar.Fields
