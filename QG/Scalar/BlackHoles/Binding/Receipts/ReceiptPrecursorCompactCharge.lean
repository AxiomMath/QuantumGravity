import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorChargeRate
import QG.Scalar.Integration.Calibration.PhysicalWeylPolynomial

/-! Shifted second moments for the compact receipt precursor. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Recognition QG.Spectral
open QG.Boson QG.Boson.LabelBounds QG.Scalar.Laboratory QG.Scalar.Integration QG.Scalar.Fields
open QG.Approximation QG.Oscillator QG.Witness

namespace QG.Scalar.Binding.ReceiptPrecursorCompactCharge

open ReceiptPrecursorSwapComparison ReceiptPrecursorExchangeKernel
open ReceiptPrecursorCompactPair (canonical_shift exchange rawPairing weylScale)
open ReceiptPrecursorWeylRate (compactPositionAmp)
open ReceiptPrecursorChargeRate (CarrierPowerTwo)
open private integral_graphBound graphBound_smul total_power_two fock_transport axisBudget axis_weight
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorChargeRate
open private matrixLift matrixLift_error matrixLift_sum oscillatorDifference columnDifference_eq
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorSwapComparison
open private ket_norm from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorExchangeKernel
open private compactMomentumAmp compactAmp compactAmp_valid compactAction_apply ordinary_sectors_eq
  abs_fst_le abs_snd_le real_smul_amp compact_shift datedAmp two_axis_difference
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorWeylRate
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

variable {K : Hilbert} {c : Constants}

/-- Fixed Gaussian moment for a translated compact graph estimate of
exponential-linear growth in phase space. -/
def gaussianGraphMass (a : ℝ) : ℝ :=
  ‖(gVolume 1 (1 + 0))⁻¹‖ * (Real.exp (2 * a) *
    ∫ z : PhaseSpace (1 + 0), weightG 1 z * Real.exp (a * ‖z‖))

private theorem gaussianGraphMass_nonneg (a : ℝ) : 0 ≤ gaussianGraphMass a := by
  unfold gaussianGraphMass
  exact mul_nonneg (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _)
    (integral_nonneg fun z => mul_nonneg (weightG_pos _ _).le (Real.exp_nonneg _)))

private theorem gaussian_translate_graph (E : Spectrum K) (A : PlaneAction K (1 + 0))
    (v : K.E) {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hA : ∀ t, E.graphBound 2 (A.W t v) (M * Real.exp (a * ‖t‖)))
    (s t : PhaseSpace (1 + 0)) (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    E.graphBound 2 (A.W s (vacuumProjection A (A.W t v))) (gaussianGraphMass a * M) := by
  let k (z : PhaseSpace (1 + 0)) :=
    (weightG 1 z : ℂ) * phase 1 ⟪quarter z, t⟫_ℝ * phase 1 ⟪quarter s, z + t⟫_ℝ
  let f (z : PhaseSpace (1 + 0)) := k z • A.W (s + (z + t)) v
  have hk (z : PhaseSpace (1 + 0)) : ‖k z‖ = weightG 1 z := by
    simp [k, phase_temp, Complex.norm_exp, Complex.mul_re, (weightG_pos 1 z).le]
  have hkc : Continuous k := by
    unfold k
    simp_rw [phase_temp]
    have hgauss := weightG_continuous (n := 1 + 0) 1
    let T : PhaseSpace (1 + 0) →L[ℝ] PhaseSpace (1 + 0) :=
      (quarter : PhaseSpace (1 + 0) →ₗ[ℝ] PhaseSpace (1 + 0)).mkContinuous 1 (fun z => by simp)
    have hquarter : Continuous (quarter : PhaseSpace (1 + 0) →ₗ[ℝ] PhaseSpace (1 + 0)) :=
      T.continuous
    fun_prop
  have hf : Integrable f := by
    apply ((weightG_int (n := 1 + 0) one_pos).mul_const ‖v‖).mono'
      (hkc.smul ((A.cont v).comp (by fun_prop))).aestronglyMeasurable
    exact ae_of_all _ fun z => by
      change ‖k z • A.W (s + (z + t)) v‖ ≤ weightG 1 z * ‖v‖
      rw [norm_smul, (A.W _).norm_map, hk]
  rw [translatedVacuum_apply, gaussianGraphMass]
  change E.graphBound 2 (_ • ∫ z, f z) _
  rw [mul_assoc, mul_right_comm (Real.exp (2 * a)) _ M, ← integral_const_mul]
  apply graphBound_smul
  apply integral_graphBound E 2 hf ((exp_weight_int (n := 1 + 0) one_pos a).const_mul _)
  intro z
  obtain ⟨y, hy, hyb⟩ := graphBound_smul (k z) (hA (s + (z + t)))
  refine ⟨y, hy, hyb.trans ?_⟩
  have hnorm : ‖s + (z + t)‖ ≤ 2 + ‖z‖ := by
    linarith [norm_add_le s (z + t), norm_add_le z t]
  rw [hk]
  calc
    _ ≤ weightG 1 z * (M * Real.exp (a * (2 + ‖z‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnorm ha)) hM) (weightG_pos 1 z).le
    _ = _ := by rw [mul_add, Real.exp_add, mul_comm a 2]; ring

/-- The fixed-radius coherent approximants transfer the integrated graph
bound to the exact signed exchange. -/
private theorem signed_exchange_graph {O : Hilbert} (B : Resolution 1 0)
    (J : O.E ≃ₗᵢ[ℂ] Osc (1 + 0)) (ht : Total (ket one_pos B J))
    (E : Spectrum K) (A : PlaneAction K (1 + 0)) (U : Unitary K K)
    (hU : ∀ i v, U ((A.columns B J ht).V i v) =
      exchangeSign (-1) i • (A.columns B J ht).V (exchange i) v)
    {v z : K.E} (hv : Graph (E.power 2) v z) {M : ℝ}
    (htranslate : ∀ s t : PhaseSpace (1 + 0), ‖s‖ ≤ 1 → ‖t‖ ≤ 1 →
      E.graphBound 2 (A.W s (vacuumProjection A (A.W t v))) M) :
    E.graphBound 2 (U v) (‖z‖ + (1 + atomScale) ^ 2 * M) := by
  let d := oscillatorDifference J (-1)
  let D := 1 + atomScale
  let P := ‖z‖ + D ^ 2 * M
  let L := (‖d‖ + D) * ‖v‖
  have hD : 0 ≤ D := by dsimp [D, atomScale]; positivity
  have hL : 0 ≤ L := mul_nonneg (add_nonneg (norm_nonneg _) hD) (norm_nonneg _)
  have he : U v = v - matrixLift B J ht A d d v := by
    have h := DFunLike.congr_fun (exchange_eq_columnDifference _ _ (Or.inr rfl) hU) v
    rw [columnDifference_eq B J ht A (-1)] at h
    exact h
  let V := {v : K.E | E.graphBound 2 v P}
  have hV : IsClosed V := by
    have hvEq : V = ⋂ n : ℕ, {v : K.E | ‖E.bounded (cut (powerSymbol 2) n) v‖ ≤ P} := by
      ext v
      rw [mem_iInter]
      exact sharpCutBound E (powerMeas 2) v P
    rw [hvEq]
    exact isClosed_iInter fun n => isClosed_le ((E.bounded _).continuous.norm) continuous_const
  suffices hh : U v ∈ closure V by
    rw [hV.closure_eq] at hh
    exact hh
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ := ε / (L + 1)
  obtain ⟨ι, hι, a, b, hb, ha, hnear⟩ :=
    exists_signed_approximation B J (show 0 < δ from div_pos hε (by linarith))
  let := hι
  let q := ∑ i, a i • ket one_pos B J (b i)
  have hq : ‖q‖ ≤ D := by
    calc
      _ ≤ ∑ i, ‖a i • ket one_pos B J (b i)‖ := norm_sum_le _ _
      _ = D := by simpa only [norm_smul, ket_norm B J, mul_one, D] using ha
  have hnear' : ‖d - q‖ < δ := by
    simpa [d, oscillatorDifference, q, sub_eq_add_neg] using hnear
  let v' := v - matrixLift B J ht A q q v
  refine ⟨v', (sharpCutBound E (powerMeas 2) v' P).mpr ?_, ?_⟩
  · intro n
    let T := E.bounded (cut (powerSymbol 2) n)
    change ‖T v'‖ ≤ P
    rw [show v' = v - matrixLift B J ht A q q v from rfl, map_sub]
    refine (norm_sub_le _ _).trans (add_le_add
      ((sharpCutBound E (powerMeas 2) v ‖z‖).mp ⟨z, hv, le_rfl⟩ n) ?_)
    change ‖T (matrixLift B J ht A (∑ i, a i • ket one_pos B J (b i))
      (∑ i, a i • ket one_pos B J (b i)) v)‖ ≤ _
    rw [matrixLift_sum B J ht A Finset.univ a b v]
    simp only [map_sum, map_smul]
    calc
      _ ≤ ∑ i, ∑ j, ‖a i * conj (a j)‖ * M := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_smul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (sharpCutBound E (powerMeas 2) _ M).mp
          (htranslate (PlaneAction.point B (b i)) (-PlaneAction.point B (b j))
            (hb i) (by simpa only [norm_neg] using hb j)) n
      _ = _ := by simp only [norm_mul, Complex.norm_conj, mul_assoc, ← Finset.mul_sum,
        ← Finset.sum_mul, ha, D, pow_two]
  · rw [dist_eq_norm, he]
    change ‖(v - matrixLift B J ht A d d v) - (v - matrixLift B J ht A q q v)‖ < ε
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
    calc
      _ ≤ (‖d‖ + ‖q‖) * ‖d - q‖ * ‖v‖ := matrixLift_error B J ht A d q v
      _ ≤ L * δ := by dsimp only [L]; rw [mul_right_comm]; gcongr
      _ < ε := by
        dsimp [δ]
        rw [← mul_div_assoc]
        exact (div_lt_iff₀ (show 0 < L + 1 by linarith)).mpr (by nlinarith)

open private weightAmp_axial from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorWeylRate

private theorem compact_weighted_amplitude (c : Constants) (H : Harmonics)
    {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) (t : PhaseSpace (1 + 0)) :
    let f := compactPositionAmp c H hθ hR
    let g := compactMomentumAmp c H hθ hR
    let B := normAmp (weightAmp (labelWeight 4) f) + normAmp (weightAmp (labelWeight 4) g)
    Amplitude (weightAmp (labelWeight 4) (compactAmp (c := c) H hθ hR t)) ∧
      normAmp (weightAmp (labelWeight 4) (compactAmp (c := c) H hθ hR t)) ≤ B * ‖t‖ := by
  dsimp only
  let f := weightAmp (labelWeight 4) (compactPositionAmp c H hθ hR)
  let g := weightAmp (labelWeight 4) (compactMomentumAmp c H hθ hR)
  have hf : Amplitude f := weighted_amplitude_valid 4 c.quantum _
  have hg : Amplitude g := weighted_amplitude_valid 4 c.quantum _
  let a : ℂ := t.fst 0
  let b : ℂ := t.snd 0
  have h := amplitude_add (amplitude_smul a hf) (amplitude_smul b hg)
  have he : weightAmp (labelWeight 4) (compactAmp (c := c) H hθ hR t) = a • f + b • g := by
    rw [compactAmp, weightAmp_axial, real_smul_amp, real_smul_amp]
  rw [he]
  refine ⟨h, ?_⟩
  rw [← ampLp_norm h, ampLp_add (amplitude_smul a hf) (amplitude_smul b hg),
    ampLp_smul _ hf, ampLp_smul _ hg]
  calc
    _ ≤ ‖a • ampLp f‖ + ‖b • ampLp g‖ := norm_add_le _ _
    _ ≤ ‖t‖ * normAmp f + ‖t‖ * normAmp g := by
      rw [norm_smul, norm_smul, ampLp_norm hf, ampLp_norm hg]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (by simpa [a] using abs_fst_le t) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_right (by simpa [b] using abs_snd_le t) (Real.sqrt_nonneg _))
    _ = _ := by dsimp only [f, g]; ring

open ReceiptPrecursorCarrierChart
open private swapBasis swap_price_nonnegative from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFreeCharge

private theorem compact_weighted_amplitude_large (c : Constants) (H : Harmonics)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ B ≥ (0 : ℝ), ∀ R : ℝ, ∀ hR : 0 < R, 1 ≤ R → (4 / θ) ^ 5 ≤ R →
      (1 / 2 : ℝ) ≤ rawPairing c H hθ hR → ∀ t : PhaseSpace (1 + 0),
      let g := weightAmp (labelWeight 4) (compactAmp (c := c) H hθ hR t)
      Amplitude g ∧ normAmp g ≤ B * R * ‖t‖ := by
  obtain ⟨D, hD, hRate⟩ := ReceiptPrecursorInfrared.canonical_labelWeight_rapid c H hθ 4 0
  have hL : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  refine ⟨axisBudget c + 2 * D, by unfold axisBudget; positivity, ?_⟩
  intro R hR hR₁ hmesh hpair t
  let d := weightAmp (labelWeight 4) (datedAmp (c := c) H hR t)
  let e := weightAmp (labelWeight 4)
    (compactAmp (c := c) H hθ hR t - datedAmp (c := c) H hR t)
  obtain ⟨hd, hdB⟩ : Amplitude d ∧ normAmp d ≤ axisBudget c * R * ‖t‖ :=
    axis_weight hR hR₁ c H t
  have hE : Amplitude e ∧ normAmp e ≤ 2 * D * ‖t‖ := by
    let eQ := weightAmp (labelWeight 4) (weylScale • ReceiptPrecursorAxis.datedAxis c H hR -
      compactPositionAmp c H hθ hR)
    let eP := weightAmp (labelWeight 4)
      (weylScale • (Complex.I • ReceiptPrecursorAxis.datedAxis c H hR) - compactMomentumAmp c H hθ hR)
    obtain ⟨⟨hq, hnq⟩, ⟨hp, hnp⟩⟩ : (Amplitude eQ ∧ normAmp eQ ≤ D) ∧
        (Amplitude eP ∧ normAmp eP ≤ D) := by
      simpa only [eQ, eP, compactPositionAmp, compactMomentumAmp, pow_zero, div_one] using
        hRate R hR hR₁ hmesh hpair
    unfold e
    rw [two_axis_difference, weightAmp_axial, real_smul_amp (-t.fst 0), real_smul_amp (-t.snd 0)]
    let hq' := amplitude_smul ((-t.fst 0 : ℝ) : ℂ) hq
    let hp' := amplitude_smul ((-t.snd 0 : ℝ) : ℂ) hp
    refine ⟨amplitude_add hq' hp', ?_⟩
    rw [← ampLp_norm (amplitude_add hq' hp'), ampLp_add hq' hp', ampLp_smul _ hq, ampLp_smul _ hp]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, ampLp_norm hq, ampLp_norm hp]
    calc
      _ ≤ ‖t‖ * D + ‖t‖ * D := add_le_add
        (mul_le_mul (abs_fst_le t) hnq (Real.sqrt_nonneg _) (norm_nonneg _))
        (mul_le_mul (abs_snd_le t) hnp (Real.sqrt_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  dsimp only
  rw [← show d + e = weightAmp (labelWeight 4) (compactAmp (c := c) H hθ hR t) by
    dsimp only [d, e]
    rw [← weighted_amp_add]
    congr 1
    abel]
  refine ⟨amplitude_add hd hE.1, (normAmp_add_bound hd hE.1).trans ?_⟩
  calc
    _ ≤ axisBudget c * R * ‖t‖ + 2 * D * ‖t‖ := add_le_add hdB hE.2
    _ ≤ axisBudget c * R * ‖t‖ + (2 * D * R) * ‖t‖ := by
      have hScale : 2 * D ≤ 2 * D * R := le_mul_of_one_le_right (by positivity) hR₁
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hScale (norm_nonneg t))
    _ = _ := by ring

/-- The published polynomial cut-Weyl theorem applies to the actual
compact action. The exponential bounds a fixed phase-space polynomial,
so its Gaussian moment does not depend on the radius or the amplitude. -/
private theorem compact_weyl_power_two {x : Realized c} (w : Field x) (A : Shear c)
    (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = A.boundary S b) :
    ∃ C ≥ (0 : ℝ), ∀ (H : Harmonics) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R)
      (hp : rawPairing c H hθ hR ≠ 0) {B : ℝ}, 0 ≤ B →
      (∀ t, let g := weightAmp (labelWeight 4) (compactAmp (c := c) H hθ hR t)
        Amplitude g ∧ normAmp g ≤ B * ‖t‖) →
      ∀ {v z : x.H.E}, Graph ((S.fock c.hbar).energy.power 2) v z → ∀ t,
        (S.fock c.hbar).energy.graphBound 2
          (x.J.symm ((physicalPlane A S b hx w (canonical_shift c H hθ hR hp)).W t (x.J v)))
          ((C * (1 + B) ^ 14) * Real.exp (14 * ‖t‖) * ‖z‖) := by
  obtain ⟨C, hC, hBound⟩ := cutWeyl_powerPolynomial A S b 2
  refine ⟨C, hC, ?_⟩
  intro H θ R hθ hR hp B hB hAmp v z hz t
  obtain ⟨hWeight, hWeightB⟩ := hAmp t
  obtain ⟨y, hy, hyB⟩ := hBound (compactAmp_valid H hθ hR t) hWeight hz
  rw [compactAction_apply w A S b hx H hθ hR hp, x.J.symm_apply_apply, ← compact_shift, ← A.W_apply]
  refine ⟨y, hy, hyB.trans ?_⟩
  have ht : (1 + ‖t‖) ^ (14 : ℕ) ≤ Real.exp (14 * ‖t‖) := by
    change _ ≤ Real.exp (((14 : ℕ) : ℝ) * ‖t‖)
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp ‖t‖) 14
  have hN : 1 + normAmp (weightAmp (labelWeight 4) (compactAmp (c := c) H hθ hR t)) ≤
      (1 + B) * (1 + ‖t‖) := by
    calc
      _ ≤ 1 + B * ‖t‖ := add_le_add (le_refl 1) hWeightB
      _ ≤ _ := by rw [add_mul, one_mul, mul_add, mul_one]; linarith [norm_nonneg t]
  calc
    _ ≤ C * ((1 + B) * (1 + ‖t‖)) ^ (14 : ℕ) * ‖z‖ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by change 0 ≤ 1 + Real.sqrt _; positivity) hN 14) hC) (norm_nonneg _)
    _ = C * (1 + B) ^ 14 * (1 + ‖t‖) ^ 14 * ‖z‖ := by rw [mul_pow, ← mul_assoc C]
    _ ≤ _ := by gcongr

private theorem compact_receipt_power_two_of_weyl {x : Realized c}
    (S : Sectors x.H) (A : Shear c) (b : WhiteBasis) (hx : x.θ.boundary = A.boundary S b)
    {F : Barrier} {s : Span F} {R T a₁ a₂ : ℝ} {l : Catch s R T a₁ a₂}
    {H : Harmonics} (W : Swap x H l) (A₀ : PlaneAction x.H (1 + 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hWeyl : ∀ {v z : x.H.E}, Graph ((S.fock c.hbar).energy.power 2) v z → ∀ t,
      (S.fock c.hbar).energy.graphBound 2 (x.J.symm (A₀.W t (x.J v)))
        (C * Real.exp (14 * ‖t‖) * ‖z‖))
    {O : Hilbert} (B : Resolution 1 0) (J : O.E ≃ₗᵢ[ℂ] Osc (1 + 0))
    (ht : Total (ket one_pos B J)) (U : Unitary x.H x.H)
    (hU : ∀ i v, U ((A₀.columns B J ht).V i v) =
      exchangeSign (-1) i • (A₀.columns B J ht).V (exchange i) v)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hcarry : CarrierPowerTwo x M N)
    {v z : W.kit.H.E} (hz : Graph ((ReceiptFreeCharge.ofSwap W).total.power 2) v z) :
    (ReceiptFreeCharge.ofSwap W).total.graphBound 2 (W.kit.split.left.pull (unitaryOp U) v)
      (2 * (2 + (1 + atomScale) ^ 2 * gaussianGraphMass 14 * C * M * N) * ‖z‖) := by
  let P := (1 + atomScale) ^ 2 * gaussianGraphMass 14 * C * M * N
  have hP : 0 ≤ P := by have := gaussianGraphMass_nonneg 14; dsimp [P]; positivity
  have htF : Transported x.F.energy (S.fock c.hbar).energy (LinearIsometryEquiv.refl ℂ _) := by
    rw [← ordinary_sectors_eq hx]
    exact fock_transport x.F
  have hField {v z : x.H.E} (hz : Graph (x.D.energy.power 2) v z) :
      x.D.energy.graphBound 2 (U v) ((1 + P) * ‖z‖) := by
    have hA (t : PhaseSpace (1 + 0)) :
        x.D.energy.graphBound 2 (A₀.W t v) ((C * M * N * ‖z‖) * Real.exp (14 * ‖t‖)) := by
      obtain ⟨y, hy, hyb⟩ := hcarry.toFock hz
      have hy' := (transportPower htF 2 _ _).mp hy
      obtain ⟨q, hq₀, hqb⟩ := hWeyl hy' t
      have hq' := (transportPower htF 2 _ _).mpr hq₀
      obtain ⟨r, hr, hrb⟩ := hcarry.ofFock hq'
      change Graph (x.D.energy.power 2) (x.J (x.J.symm (A₀.W t (x.J (x.J.symm v))))) r at hr
      rw [x.J.apply_symm_apply, x.J.apply_symm_apply] at hr
      refine ⟨r, hr, hrb.trans ?_⟩
      calc
        _ ≤ N * (C * Real.exp (14 * ‖t‖) * (M * ‖z‖)) :=
          mul_le_mul_of_nonneg_left (hqb.trans
            (mul_le_mul_of_nonneg_left hyb (by positivity))) hN
        _ = _ := by ring
    obtain ⟨y, hy, hyb⟩ := signed_exchange_graph B J ht x.D.energy A₀ U hU hz
      (fun s t hs ht => gaussian_translate_graph x.D.energy A₀ v (by norm_num) (by positivity)
        hA s t hs ht)
    exact ⟨y, hy, hyb.trans_eq (by dsimp [P]; ring)⟩
  obtain ⟨y, hy, hyb⟩ := total_power_two W.kit.split (swapBasis W) x.D.energy x.D.positive
    (fun n => c.mass * l.charge n) (swap_price_nonnegative W) U (by positivity) hField hz
  exact ⟨y, hy, hyb.trans_eq (by dsimp [P]; ring)⟩

/-- A fixed compact plane has a finite shifted order-two receipt bound,
uniform over vectors, occupation fibres and signed exchanges of that plane.
The two transfers between the field and spectral charts act at order two. -/
theorem compact_receipt_power_two {x : Realized c} (w : Field x) (A : Shear c)
    (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = A.boundary S b)
    {F : Barrier} {s : Span F} {R T a₁ a₂ : ℝ} {l : Catch s R T a₁ a₂}
    {H : Harmonics} (W : Swap x H l) {θ : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    (hp : rawPairing c H hθ hR ≠ 0)
    {O : Hilbert} (B : Resolution 1 0) (J : O.E ≃ₗᵢ[ℂ] Osc (1 + 0))
    (ht : Total (ket one_pos B J)) :
    ∃ P ≥ (0 : ℝ),
      let A₀ := physicalPlane A S b hx w (canonical_shift c H hθ hR hp)
      ∀ (U : Unitary x.H x.H),
      (∀ i v, U ((A₀.columns B J ht).V i v) =
        exchangeSign (-1) i • (A₀.columns B J ht).V (exchange i) v) →
      ∀ {M N : ℝ}, 0 ≤ M → 0 ≤ N → CarrierPowerTwo x M N →
      ∀ {v z : W.kit.H.E}, Graph ((ReceiptFreeCharge.ofSwap W).total.power 2) v z →
        (ReceiptFreeCharge.ofSwap W).total.graphBound 2 (W.kit.split.left.pull (unitaryOp U) v)
          (2 * (2 + P * M * N) * ‖z‖) := by
  let K := normAmp (weightAmp (labelWeight 4) (compactPositionAmp c H hθ hR)) +
    normAmp (weightAmp (labelWeight 4) (compactMomentumAmp c H hθ hR))
  have hK : 0 ≤ K := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨C, hC, hWeyl⟩ := compact_weyl_power_two w A S b hx
  let D := C * (1 + K) ^ 14
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let P := (1 + atomScale) ^ 2 * gaussianGraphMass 14 * D
  have hMass := gaussianGraphMass_nonneg 14
  refine ⟨P, by dsimp [P]; positivity, ?_⟩
  dsimp only
  intro U hU M N hM hN hcarry v z hz
  exact compact_receipt_power_two_of_weyl S A b hx W _ hD
    (hWeyl H hθ hR hp hK (compact_weighted_amplitude c H hθ hR)) B J ht U hU hM hN hcarry hz

/-- A common polynomial bound over all admissible large radii and caught
receipts. At fixed harmonic family and localization fraction its coefficient
is independent of the radius, catch, equipment and input vector. -/
theorem compact_receipt_power_two_large {x : Realized c} (w : Field x) (A : Shear c)
    (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = A.boundary S b)
    (H : Harmonics) {θ : ℝ} (hθ : 0 < θ)
    {O : Hilbert} (B : Resolution 1 0) (J : O.E ≃ₗᵢ[ℂ] Osc (1 + 0))
    (ht : Total (ket one_pos B J)) :
    ∃ P ≥ (0 : ℝ), ∀ {F : Barrier} {s : Span F} {R T a₁ a₂ : ℝ} {l : Catch s R T a₁ a₂}
      (W : Swap x H l) (hR : 0 < R), 1 ≤ R → (4 / θ) ^ 5 ≤ R →
      (1 / 2 : ℝ) ≤ rawPairing c H hθ hR → ∀ (hp : rawPairing c H hθ hR ≠ 0),
      let A₀ := physicalPlane A S b hx w (canonical_shift c H hθ hR hp)
      ∀ (U : Unitary x.H x.H),
      (∀ i v, U ((A₀.columns B J ht).V i v) =
        exchangeSign (-1) i • (A₀.columns B J ht).V (exchange i) v) →
      ∀ {M N : ℝ}, 0 ≤ M → 0 ≤ N → CarrierPowerTwo x M N →
      ∀ {v z : W.kit.H.E}, Graph ((ReceiptFreeCharge.ofSwap W).total.power 2) v z →
        (ReceiptFreeCharge.ofSwap W).total.graphBound 2 (W.kit.split.left.pull (unitaryOp U) v)
          (2 * (2 + P * M * N) * R ^ 14 * ‖z‖) := by
  obtain ⟨K, hK, hAmp⟩ := compact_weighted_amplitude_large c H hθ
  obtain ⟨C, hC, hWeyl⟩ := compact_weyl_power_two w A S b hx
  let D := C * (1 + K) ^ 14
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let P := (1 + atomScale) ^ 2 * gaussianGraphMass 14 * D
  have hMass := gaussianGraphMass_nonneg 14
  refine ⟨P, by dsimp [P]; positivity, ?_⟩
  intro F s R T a₁ a₂ l W hR hR₁ hmesh hpair hp
  dsimp only
  intro U hU M N hM hN hcarry v z hz
  have hK₁ : 1 + K * R ≤ (1 + K) * R := by linarith
  have hW : ∀ {v z : x.H.E}, Graph ((S.fock c.hbar).energy.power 2) v z → ∀ t,
      (S.fock c.hbar).energy.graphBound 2
        (x.J.symm ((physicalPlane A S b hx w (canonical_shift c H hθ hR hp)).W t (x.J v)))
        ((D * R ^ 14) * Real.exp (14 * ‖t‖) * ‖z‖) := by
    intro v z hz t
    obtain ⟨y, hy, hyB⟩ := hWeyl H hθ hR hp (mul_nonneg hK hR.le) (hAmp R hR hR₁ hmesh hpair) hz t
    refine ⟨y, hy, hyB.trans ?_⟩
    dsimp [D]
    rw [show C * (1 + K) ^ 14 * R ^ 14 = C * ((1 + K) * R) ^ 14 by rw [mul_pow, mul_assoc]]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hK₁ 14) hC) (Real.exp_nonneg _)) (norm_nonneg _)
  obtain ⟨y, hy, hyB⟩ := compact_receipt_power_two_of_weyl S A b hx W _
    (show 0 ≤ D * R ^ 14 by positivity) hW B J ht U hU hM hN hcarry hz
  refine ⟨y, hy, hyB.trans ?_⟩
  have hR₁₄ : 1 ≤ R ^ (14 : ℕ) := one_le_pow₀ hR₁
  dsimp [P]
  nlinarith [mul_nonneg (sub_nonneg.mpr hR₁₄) (norm_nonneg z)]

/-- The exchange with the shifted second moment can be chosen as a local
involution with the signed-column action on the actual compact plane. -/
theorem local_signed_exchange_power_two {x : Realized c} (w : Field x) (A : Shear c)
    (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = A.boundary S b)
    {F : Barrier} {s : Span F} {R T a₁ a₂ : ℝ} {l : Catch s R T a₁ a₂}
    {H : Harmonics} (W : Swap x H l) {θ : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    (hp : rawPairing c H hθ hR ≠ 0)
    {O : Hilbert} (B : Resolution 1 0) (J : O.E ≃ₗᵢ[ℂ] Osc (1 + 0))
    (ht : Total (ket one_pos B J)) :
    ∃ P ≥ (0 : ℝ),
      let A₀ := physicalPlane A S b hx w (canonical_shift c H hθ hR hp)
      ∃ U : Unitary x.H x.H,
        unitaryOp U ∈ supportedLabels x (Metric.closedBall (0 : Space3) (θ * R * c.length / 2)) ∧
        Function.Involutive U ∧
        (∀ i v, U ((A₀.columns B J ht).V i v) =
          exchangeSign (-1) i • (A₀.columns B J ht).V (exchange i) v) ∧
        ∀ {M N : ℝ}, 0 ≤ M → 0 ≤ N → CarrierPowerTwo x M N →
        ∀ {v z : W.kit.H.E}, Graph ((ReceiptFreeCharge.ofSwap W).total.power 2) v z →
          (ReceiptFreeCharge.ofSwap W).total.graphBound 2 (W.kit.split.left.pull (unitaryOp U) v)
            (2 * (2 + P * M * N) * ‖z‖) := by
  obtain ⟨P, hP, hBound⟩ := compact_receipt_power_two w A S b hx W hθ hR hp B J ht
  obtain ⟨U, hlocal, hinvol, hU⟩ := local_signed_exchange B J ht w A S b hx H hθ hR hp
  exact ⟨P, hP, U, hlocal, hinvol, hU, hBound U hU⟩

end QG.Scalar.Binding.ReceiptPrecursorCompactCharge
