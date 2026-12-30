import QG.Scalar.Fields.SplitStress.LabSplitOrdinary
import QG.Boson.Removal.Pair.Plane

/-! Theorem 6 · Removal-weighted ordinary same-sign kernels. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Boson.Removal
open private dominatedL2_tendsto from QG.Scalar.Fields.SplitStress.LabSplitMixedLimit
open private pure_norm_sq_eq_integral from QG.Scalar.Fields.SplitStress.LabSplitPure

set_option autoImplicit false

private theorem sqrt_mul_removalWeight_le (k : Space3) :
    Real.sqrt ‖k‖ * removalWeight k ≤ 2 * (1 + ‖k‖) := by
  by_cases hk : k = 0
  · simp [hk]
  have hs := Real.sqrt_pos.mpr (norm_pos_iff.mpr hk)
  rw [removalWeight, mul_add, mul_one, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
    Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow, mul_inv_cancel₀ hs.ne']
  nlinarith [Real.sq_sqrt (norm_nonneg k), sq_nonneg (Real.sqrt ‖k‖ - 1)]

private def removalLeg (k : Space3) : ℝ := ((1 + ‖k‖) ^ 2)⁻¹

private theorem removalLeg_sq_integrable : Integrable (fun k => removalLeg k ^ 2) := by
  have h := integrable_one_add_norm (μ := (volume : Measure Space3)) (r := 4)
    (by norm_num [Space3, finrank_euclideanSpace_fin])
  refine h.congr (ae_of_all _ fun k => ?_)
  change (1 + ‖k‖) ^ (-(4 : ℝ)) = removalLeg k ^ 2
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖k‖), Real.rpow_ofNat, removalLeg, inv_pow, ← pow_mul]

private theorem removal_time_envelope {ρ : ℝ} (hρ : 0 < ρ) (k l : Space3) :
    (1 + ‖k‖) * (1 + ‖l‖) / (1 + ρ * (‖k‖ + ‖l‖)) ^ 6 ≤
      (1 / (min 1 ρ) ^ 6) * (removalLeg k * removalLeg l) := by
  let m := min 1 ρ
  have hm : 0 < m := lt_min zero_lt_one hρ
  have hScale (q : Space3) : m * (1 + ‖q‖) ≤ 1 + ρ * ‖q‖ := by
    rw [mul_add, mul_one]
    exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  have hk : m * (1 + ‖k‖) ≤ 1 + ρ * (‖k‖ + ‖l‖) :=
    (hScale k).trans (by
      rw [mul_add, ← add_assoc]
      exact le_add_of_nonneg_right (mul_nonneg hρ.le (norm_nonneg _)))
  have hl : m * (1 + ‖l‖) ≤ 1 + ρ * (‖k‖ + ‖l‖) :=
    (hScale l).trans (by
      rw [add_comm ‖k‖, mul_add, ← add_assoc]
      exact le_add_of_nonneg_right (mul_nonneg hρ.le (norm_nonneg _)))
  have hden : m ^ 6 * ((1 + ‖k‖) ^ 3 * (1 + ‖l‖) ^ 3) ≤ (1 + ρ * (‖k‖ + ‖l‖)) ^ 6 := by
    calc
      _ = (m * (1 + ‖k‖)) ^ 3 * (m * (1 + ‖l‖)) ^ 3 := by ring
      _ ≤ (1 + ρ * (‖k‖ + ‖l‖)) ^ 3 * (1 + ρ * (‖k‖ + ‖l‖)) ^ 3 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hk _) (pow_le_pow_left₀ (by positivity) hl _)
          (by positivity) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (1 + ‖k‖) * (1 + ‖l‖) / (m ^ 6 * ((1 + ‖k‖) ^ 3 * (1 + ‖l‖) ^ 3)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by
      change _ = (1 / m ^ 6) * (removalLeg k * removalLeg l)
      have hk₀ : 0 < 1 + ‖k‖ := by positivity
      have hl₀ : 0 < 1 + ‖l‖ := by positivity
      unfold removalLeg
      field_simp [hm.ne', hk₀.ne', hl₀.ne']

private def removalPrefactor (c : Constants) (R : Smoothing) : ℝ :=
  4 * labSplitFourierNormalization ^ 2 * (labSplitY_norm_le c).choose ^ 2 * labSplitTimeDecayConstant R

private theorem removalPrefactor_nonneg (c : Constants) (R : Smoothing) :
    0 ≤ removalPrefactor c R := by
  unfold removalPrefactor
  positivity [labSplitTimeDecayConstant_nonneg R]

/-- The common removal-weighted L² bound depends only on the constants,
the smoothing profile and the fixed positive width. -/
def labSplitPureRemovalConstant (c : Constants) (R : Smoothing) (ρ : ℝ) : ℝ :=
  (removalPrefactor c R / (min 1 ρ) ^ 6) * ∫ k, removalLeg k ^ 2

theorem labSplitPureRemovalConstant_nonneg (c : Constants) (R : Smoothing) (ρ : ℝ) :
    0 ≤ labSplitPureRemovalConstant c R ρ :=
  mul_nonneg (div_nonneg (removalPrefactor_nonneg c R) (by positivity))
    (integral_nonneg fun _ => sq_nonneg _)

private theorem weightedPure_norm_le {c : Constants} {R : Smoothing} {h : Mat3}
    {j j' : Index} {i i' : Component} {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : σ = 1 ∨ σ = -1)
    (hh : h.PosDef) (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16)
    {Q : Space3 → Space3 → ℂ} (hQ : ∀ k l, ‖Q k l‖ ≤ 1) (p : Space3 × Space3) :
    ‖weightedPlane ((labSplitFourierNormalization : ℂ) ^ 2 •
      labSplitTimePureKernel c R h j j' i i' ρ σ Q) p‖ ≤
      (removalPrefactor c R / (min 1 ρ) ^ 6) * (removalLeg p.1 * removalLeg p.2) := by
  let B := (labSplitY_norm_le c).choose
  let a := labSplitFourierNormalization ^ 2
  let ω := σ * (‖p.1‖ + ‖p.2‖)
  let W (s : Index) (k : Space3) (b : Component) := ‖labSplitY c h s k b‖ * removalWeight k
  have hB : 0 ≤ B := (labSplitY_norm_le c).choose_spec.1
  have hW₀ (s : Index) (k : Space3) (b : Component) : 0 ≤ W s k b :=
    mul_nonneg (norm_nonneg _) (removalWeight_nonneg _)
  have hW (s : Index) (k : Space3) (b : Component) : W s k b ≤ 2 * B * (1 + ‖k‖) := by
    calc
      _ ≤ (B * Real.sqrt ‖k‖) * removalWeight k := mul_le_mul_of_nonneg_right
        ((labSplitY_norm_le c).choose_spec.2 h hh hclose s k b) (removalWeight_nonneg k)
      _ = B * (Real.sqrt ‖k‖ * removalWeight k) := by ring
      _ ≤ B * (2 * (1 + ‖k‖)) := mul_le_mul_of_nonneg_left (sqrt_mul_removalWeight_le k) hB
      _ = _ := by ring
  have hσ' : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hω : ‖ω‖ = ‖p.1‖ + ‖p.2‖ := by
    change ‖σ * (‖p.1‖ + ‖p.2‖)‖ = _
    rw [norm_mul, hσ', one_mul, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hT := labSplitTimeFactor_decay R hρ ω
  rw [hω] at hT
  have hκ : 0 ≤ labSplitFourierNormalization := by unfold labSplitFourierNormalization; positivity
  calc
    _ = a * (W j p.1 i * W j' p.2 i' * ‖labSplitTimeFactor R ρ ω‖) * ‖Q p.1 p.2‖ := by
      simp only [weightedPlane, Pi.smul_apply, smul_eq_mul, labSplitTimePureKernel, norm_mul,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg (removalWeight_nonneg _),
        Real.norm_of_nonneg hκ, a, W, ω]
      ring
    _ ≤ a * (W j p.1 i * W j' p.2 i' * ‖labSplitTimeFactor R ρ ω‖) :=
      mul_le_of_le_one_right (mul_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg (hW₀ j p.1 i) (hW₀ j' p.2 i')) (norm_nonneg _))) (hQ p.1 p.2)
    _ ≤ a * ((2 * B * (1 + ‖p.1‖)) * (2 * B * (1 + ‖p.2‖)) *
        (labSplitTimeDecayConstant R / (1 + ρ * (‖p.1‖ + ‖p.2‖)) ^ 6)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul (hW j p.1 i) (hW j' p.2 i')
          (hW₀ j' p.2 i') (by positivity))
          hT (norm_nonneg _) (by positivity)) (sq_nonneg _)
    _ = removalPrefactor c R *
        ((1 + ‖p.1‖) * (1 + ‖p.2‖) / (1 + ρ * (‖p.1‖ + ‖p.2‖)) ^ 6) := by
      unfold removalPrefactor a B
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (removal_time_envelope hρ p.1 p.2)
      (removalPrefactor_nonneg c R)).trans_eq (by ring)

private theorem weightedPure_tendsto {c : Constants} {R : Smoothing} {h : Mat3}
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
    ∃ (hn : ∀ n, MemLp (weightedPlane (raw n)) 2 volume)
      (hf : MemLp (weightedPlane ((labSplitFourierNormalization : ℂ) ^ 2 •
        labSplitTimePureKernel c R h j j' i i' ρ σ P)) 2 volume),
      Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hf.toLp _)) ∧
      (∀ n, ‖(hn n).toLp _‖ ≤ labSplitPureRemovalConstant c R ρ) ∧
      ‖hf.toLp _‖ ≤ labSplitPureRemovalConstant c R ρ := by
  let K (Q : Space3 → Space3 → ℂ) := weightedPlane ((labSplitFourierNormalization : ℂ) ^ 2 •
    labSplitTimePureKernel c R h j j' i i' ρ σ Q)
  let A := removalPrefactor c R / (min 1 ρ) ^ 6
  let D (p : Space3 × Space3) := A * (removalLeg p.1 * removalLeg p.2)
  have hD : Integrable (fun p => D p ^ 2) := by
    change Integrable (fun p => D p ^ 2) ((volume : Measure Space3).prod volume)
    simpa only [D, mul_pow] using (removalLeg_sq_integrable.mul_prod removalLeg_sq_integrable).const_mul (A ^ 2)
  have hDom {Q : Space3 → Space3 → ℂ} (hQ : ∀ k l, ‖Q k l‖ ≤ 1) (p : Space3 × Space3) :
      ‖K Q p‖ ≤ D p :=
    weightedPure_norm_le (h := h) (j := j) (j' := j') (i := i) (i' := i') hρ hσ hh hclose hQ p
  have hFit (U : Space3 × Space3 → ℂ) (hm : Measurable U) (hb : ∀ p, ‖U p‖ ≤ D p) :
      ∃ hu : MemLp U 2 volume, ‖hu.toLp U‖ ≤ labSplitPureRemovalConstant c R ρ := by
    have hSq : ∀ᵐ p ∂volume, ‖U p‖ ^ 2 ≤ D p ^ 2 :=
      ae_of_all _ fun p => pow_le_pow_left₀ (norm_nonneg _) (hb p) 2
    have hInt : Integrable (fun p => ‖U p‖ ^ 2) := hD.mono' (hm.aestronglyMeasurable.norm.pow 2)
      (by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hSq)
    let hu := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hInt
    refine ⟨hu, le_of_pow_le_pow_left₀ two_ne_zero (labSplitPureRemovalConstant_nonneg c R ρ) ?_⟩
    rw [pure_norm_sq_eq_integral]
    calc
      _ = ∫ p, ‖U p‖ ^ 2 := integral_congr_ae (hu.coeFn_toLp.mono fun p hp => by rw [hp])
      _ ≤ ∫ p, D p ^ 2 := integral_mono_ae hInt hD hSq
      _ = _ := by
        change (∫ p, D p ^ 2 ∂(volume : Measure Space3).prod volume) = _
        simp only [D, mul_pow, integral_const_mul]
        rw [integral_prod_mul (fun k => removalLeg k ^ 2) (fun l => removalLeg l ^ 2)]
        unfold labSplitPureRemovalConstant A
        ring
  have hKMeas {Q : Space3 → Space3 → ℂ} (hQ : Measurable (fun p : Space3 × Space3 => Q p.1 p.2)) :
      Measurable (K Q) := by
    have hRawM : Measurable (labSplitTimePureKernel c R h j j' i i' ρ σ Q) :=
      labSplitTimePureKernel_measurable hρ hQ
    change Measurable (fun p => ((labSplitFourierNormalization : ℂ) ^ 2 *
      labSplitTimePureKernel c R h j j' i i' ρ σ Q p) *
      (removalWeight p.1 : ℂ) * (removalWeight p.2 : ℂ))
    exact ((measurable_const.mul hRawM).mul
      (measurable_removalWeight.comp measurable_fst).complex_ofReal).mul
      (measurable_removalWeight.comp measurable_snd).complex_ofReal
  have hStage (n : ℕ) : weightedPlane (raw n) = K (Pn n) := by rw [hRaw n]
  have hStageFit (n : ℕ) : ∃ hu : MemLp (weightedPlane (raw n)) 2 volume,
      ‖hu.toLp _‖ ≤ labSplitPureRemovalConstant c R ρ := by
    rw [hStage n]
    exact hFit _ (hKMeas (hPn n)) (hDom (hPn_le n))
  choose hn hNorm using hStageFit
  obtain ⟨hf, hNormf⟩ := hFit _ (hKMeas hP) (hDom hP_le)
  have hFactor (Q : Space3 → Space3 → ℂ) (p : Space3 × Space3) :
      K Q p = K (fun _ _ => 1) p * Q p.1 p.2 := by
    simp only [K, weightedPlane, Pi.smul_apply, smul_eq_mul, labSplitTimePureKernel, mul_one]
    ring
  have hDiff : Integrable (fun p => (2 * D p) ^ 2) := by
    simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hD.const_mul (4 : ℝ)
  refine ⟨hn, hf, dominatedL2_tendsto hDiff (fun n => ?_) ?_, hNorm, hNormf⟩
  · filter_upwards [(hn n).coeFn_toLp, hf.coeFn_toLp] with p hp hq
    rw [hp, hq, hStage n, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hDom (hPn_le n) p) (hDom hP_le p))
  · filter_upwards [ae_all_iff.2 (fun n => (hn n).coeFn_toLp), hf.coeFn_toLp] with p hp hq
    rw [hq, hFactor P p]
    exact ((hConv p.1 p.2).const_mul (K (fun _ _ => 1) p)).congr fun n =>
      by rw [hp n, hStage n, hFactor (Pn n) p]

/-- The actual two-creation kernel converges in removal-weighted product L². -/
theorem labSplitOrdinaryCreation_weightedPlane_tendsto (c : Constants) (R : Smoothing) (h : Mat3)
    (j j' : Index) (i i' : Component) {ρ : ℝ} (hρ : 0 < ρ) (r : Space3)
    (hh : h.PosDef) (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16) :
    ∃ (hn : ∀ n, MemLp (weightedPlane (labSplitOrdinaryCreation c R h j j' i i' ρ r n)) 2 volume)
      (hf : MemLp (weightedPlane ((labSplitFourierNormalization : ℂ) ^ 2 •
        labSplitTimePureKernel c R h j j' i i' ρ 1 (labSplitPureMultiplierLimit R ρ r))) 2 volume),
      Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hf.toLp _)) ∧
      (∀ n, ‖(hn n).toLp _‖ ≤ labSplitPureRemovalConstant c R ρ) ∧
      ‖hf.toLp _‖ ≤ labSplitPureRemovalConstant c R ρ :=
  weightedPure_tendsto hρ (Or.inl rfl) hh hclose
    (labSplitPureMultiplier_measurable R ρ r) (labSplitPureMultiplierLimit_bounds R ρ r).1
    (labSplitPureMultiplier_norm_le R ρ r) (labSplitPureMultiplierLimit_bounds R ρ r).2
    (labSplitPureMultiplier_tendsto R ρ r)
    (fun n => funext (labSplitOrdinaryCreation_eq_kernel c R h j j' i i' ρ r n hρ))

/-- The actual two-annihilation kernel has the same bound and converges in
the same weighted space with the negative time frequency. -/
theorem labSplitOrdinaryAnnihilation_weightedPlane_tendsto (c : Constants) (R : Smoothing) (h : Mat3)
    (j j' : Index) (i i' : Component) {ρ : ℝ} (hρ : 0 < ρ) (r : Space3)
    (hh : h.PosDef) (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3 / 16) :
    ∃ (hn : ∀ n, MemLp (weightedPlane (labSplitOrdinaryAnnihilation c R h j j' i i' ρ r n)) 2 volume)
      (hf : MemLp (weightedPlane ((labSplitFourierNormalization : ℂ) ^ 2 •
        labSplitTimePureKernel c R h j j' i i' ρ (-1)
          (fun k l => conj (labSplitPureMultiplierLimit R ρ r k l)))) 2 volume),
      Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hf.toLp _)) ∧
      (∀ n, ‖(hn n).toLp _‖ ≤ labSplitPureRemovalConstant c R ρ) ∧
      ‖hf.toLp _‖ ≤ labSplitPureRemovalConstant c R ρ :=
  weightedPure_tendsto hρ (Or.inr rfl) hh hclose
    (fun n => (labSplitAnnihilationMultiplier R ρ r n).1)
    (labSplitAnnihilationMultiplierLimit_bounds R ρ r).1
    (fun n => (labSplitAnnihilationMultiplier R ρ r n).2)
    (labSplitAnnihilationMultiplierLimit_bounds R ρ r).2
    (labSplitAnnihilationMultiplier_tendsto R ρ r)
    (fun n => funext (labSplitOrdinaryAnnihilation_eq_kernel c R h j j' i i' ρ r n hρ))

end QG.Scalar.Fields
