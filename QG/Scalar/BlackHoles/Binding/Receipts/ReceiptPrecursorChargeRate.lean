import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorWeylRate
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFreeCharge
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingTrueGraph
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Spectral.Cuts

/-! Second-order control of the dated precursor and interpolation in the
literal field–equipment receipt charge. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Recognition QG.Spectral
open QG.Boson QG.Boson.LabelBounds QG.Scalar.Laboratory QG.Scalar.Integration QG.Scalar.Fields
open QG.Approximation QG.Oscillator QG.Witness

namespace QG.Scalar.Binding.ReceiptPrecursorChargeRate

variable {K : Hilbert}

private theorem midpoint {E : Spectrum K} (hE : E.nonnegative) {v z : K.E}
    (hz : Graph (E.power 2) v z) :
    ∃ y, Graph (E.power 1) v y ∧ ‖y‖ ^ 2 ≤ ‖v‖ * ‖z‖ := by
  simpa only [zero_add, show (2 : ℝ) / 2 = 1 by norm_num] using
    powerMidpoint hE (show (0 : ℝ) ≤ 2 by norm_num) ((powerZero E v v).mpr rfl) hz

private theorem unshifted_le_shifted {E : Spectrum K} (hE : E.nonnegative) {v y : K.E}
    (hy : Graph (E.power 1) v y) : ‖y - v‖ ≤ ‖y‖ := by
  have hu : Graph E.operator v (y - v) := (powerOne E v _).mp (by rwa [sub_add_cancel])
  have hn := graphOfDomination freqMeas (powerMeas 1) hy zero_le_one
    ((positiveAE hE v).mono fun e he => by
      simp only [freq, powerSymbol, Real.rpow_one, Complex.norm_real,
        Real.norm_of_nonneg he, Real.norm_of_nonneg (add_nonneg zero_le_one he), one_mul]
      linarith)
  obtain ⟨z, hz, hzn⟩ := hn
  simpa only [graphUnique hz hu, one_mul] using hzn

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a₁ a₂ : ℝ} {l : Catch s R T a₁ a₂} {H : Harmonics}

/-- A Hilbert difference and the two shifted second-order moments control the
unshifted energy difference on the literal total spectrum of this swap. -/
theorem receipt_interpolate (W : Swap x H l) {v₁ v₂ z₁ z₂ : W.kit.H.E}
    (h₁ : Graph ((ReceiptFreeCharge.ofSwap W).total.power 2) v₁ z₁)
    (h₂ : Graph ((ReceiptFreeCharge.ofSwap W).total.power 2) v₂ z₂) :
    ∃ y₁ y₂, Graph (ReceiptFreeCharge.ofSwap W).total.operator v₁ y₁ ∧
      Graph (ReceiptFreeCharge.ofSwap W).total.operator v₂ y₂ ∧
      ‖y₁ - y₂‖ ^ 2 ≤ ‖v₁ - v₂‖ * ‖z₁ - z₂‖ := by
  let Q := ReceiptFreeCharge.ofSwap W
  obtain ⟨u₁, hu₁, _⟩ := midpoint Q.nonnegative h₁
  obtain ⟨u₂, hu₂, _⟩ := midpoint Q.nonnegative h₂
  obtain ⟨u, hu, hub⟩ := midpoint Q.nonnegative (graphSub h₁ h₂)
  have he : u = u₁ - u₂ := graphUnique hu (graphSub hu₁ hu₂)
  refine ⟨u₁ - v₁, u₂ - v₂, (powerOne Q.total v₁ _).mp (by rwa [sub_add_cancel]),
    (powerOne Q.total v₂ _).mp (by rwa [sub_add_cancel]), ?_⟩
  have hform : (u₁ - v₁) - (u₂ - v₂) = u - (v₁ - v₂) := by rw [he]; abel
  rw [hform]
  exact (pow_le_pow_left₀ (norm_nonneg _) (unshifted_le_shifted Q.nonnegative hu) 2).trans hub

open ReceiptPrecursorAxis ReceiptPrecursorCarrierChart ReceiptPrecursorSwapComparison
open ReceiptPrecursorExchangeKernel
open private weighted_dated_momentum scalar_amp_bound from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorInfrared
open private zeta zeta_sq from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorCarrierChart

private def axisBudget (c : Constants) : ℝ := (1 + 2 / c.length) ^ (4 : ℕ) * (2 + c.length)

private theorem axis_weight {R : ℝ} (hR : 0 < R) (hlarge : 1 ≤ R) (c : Constants)
    (H : Harmonics) (t : PhaseSpace (1 + 0)) :
    let g := zeta t • datedAxis c H hR
    Amplitude (weightAmp (labelWeight 4) g) ∧
      normAmp (weightAmp (labelWeight 4) g) ≤ axisBudget c * R * ‖t‖ := by
  let a := datedAxis c H hR
  let I := weightAmp (labelWeight 4) (Complex.I • a)
  obtain ⟨hI, hIN⟩ : Amplitude I ∧ normAmp I ≤ axisBudget c * R := by
    exact scalar_amp_bound (f := I)
      (fun k i j => by simp [I, a, weightAmp, datedAxis, axis_tensor])
      (weighted_dated_momentum c H 4 hR hlarge).1
      (weighted_dated_momentum c H 4 hR hlarge).2
  let q := -(zeta t * Complex.I)
  have he : weightAmp (labelWeight 4) (zeta t • a) = q • I := by
    funext k i
    simp only [I, q, weightAmp, Pi.smul_apply, smul_eq_mul, neg_mul]
    linear_combination (labelWeight 4 k : ℂ) * zeta t * a k i * Complex.I_mul_I
  have hq : ‖q‖ ≤ ‖t‖ := by
    simp only [q, norm_neg, norm_mul, Complex.norm_I, mul_one]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [zeta_sq]
    nlinarith [sq_nonneg ‖t‖]
  have hvalid := amplitude_smul q hI
  change Amplitude (weightAmp (labelWeight 4) (zeta t • a)) ∧
    normAmp (weightAmp (labelWeight 4) (zeta t • a)) ≤ _
  rw [he]
  refine ⟨hvalid, ?_⟩
  rw [← ampLp_norm hvalid, ampLp_smul _ hI, norm_smul, ampLp_norm hI]
  exact (mul_le_mul hq hIN (Real.sqrt_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)

private theorem fock_transport {h : ℝ} (F : Fock K h) :
    Transported F.energy (((faceFockSectors F).fock h).energy) (LinearIsometryEquiv.refl ℂ _) := by
  intro B hB v
  change F.energy.P B v = ((faceFockSectors F).fock h).energy.P B v
  rw [F.totalEnergy _ hB, ((faceFockSectors F).fock h).totalEnergy _ hB]
  exact (faceFockSectors F).ext fun n => by
    filter_upwards [F.particles _ (measurable_fst hB) n v,
      ((faceFockSectors F).fock h).particles _ (measurable_fst hB) n v] with k h₁ h₂
    exact h₁.trans h₂.symm

private theorem integral_graphBound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (E : Spectrum K) (p : ℝ) {f : Ω → K.E} (hf : Integrable f μ)
    {b : Ω → ℝ} (hb : Integrable b μ) (h : ∀ t, E.graphBound p (f t) (b t)) :
    E.graphBound p (∫ t, f t ∂μ) (∫ t, b t ∂μ) := by
  apply (sharpCutBound E (powerMeas p) _ _).mpr
  intro n
  let L := E.bounded (cut (powerSymbol p) n)
  change ‖L (∫ t, f t ∂μ)‖ ≤ _
  rw [← L.integral_comp_comm hf]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ((L.integrable_comp hf).norm) hb ?_)
  exact ae_of_all _ fun t => (sharpCutBound E (powerMeas p) _ _).mp (h t) n

private theorem dated_weyl_bound (c : Constants) (F : Fock K c.hbar) :
    ∃ D > (0 : ℝ), ∀ (H : Harmonics) (R : ℝ) (hR : 0 < R), 1 ≤ R →
      let a := datedAxis c H hR
      let ha := axis_valid H (lowerEdge_pos c hR)
      let hn := axis_unit H (lowerEdge_pos c hR)
      ∀ {v z : K.E}, Graph (F.energy.power 2) v z → ∀ t,
        F.energy.graphBound 2 ((ordinaryAction F a ha hn (LinearIsometryEquiv.refl ℂ _)).W t v)
          (D * R ^ 4 * (1 + ‖t‖) ^ 4 * ‖z‖) := by
  let S := faceFockSectors F
  obtain ⟨D, hD, hpoly⟩ := ordinaryDisplacement_powerPolynomial c.quantum S 2
  let B := axisBudget c
  have hB : 0 ≤ B := by
    have hL : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
    dsimp [B, axisBudget]
    positivity
  have hh : 0 < c.hbar := c.quantum
  refine ⟨(1 + D * B + c.hbar * B ^ 2) ^ 2, by positivity, ?_⟩
  intro H R hR hlarge
  dsimp only
  intro v z hz t
  let a := datedAxis c H hR
  let g := zeta t • a
  let N := normAmp (weightAmp (labelWeight 4) g)
  let d := R * (1 + ‖t‖)
  have hd : 1 ≤ d := one_le_mul_of_one_le_of_one_le hlarge (le_add_of_nonneg_right (norm_nonneg _))
  have hd₀ : 0 ≤ d := zero_le_one.trans hd
  have hd₂ : d ≤ d ^ 2 := by nlinarith
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hg : Amplitude g := amplitude_smul _ (axis_valid H (lowerEdge_pos c hR))
  obtain ⟨hw, hN'⟩ := axis_weight hR hlarge c H t
  have hN'' : N ≤ B * d := hN'.trans (by
    dsimp only [d]
    rw [← mul_assoc]
    gcongr
    exact le_add_of_nonneg_left zero_le_one)
  have hNt : N ^ 2 ≤ B ^ 2 * d ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hN hN'' 2
  have hbase : 1 + D * N + c.hbar * N ^ 2 ≤ (1 + D * B + c.hbar * B ^ 2) * d ^ 2 := by
    calc
      _ ≤ d ^ 2 + (D * B) * d ^ 2 + c.hbar * (B ^ 2 * d ^ 2) := by
        have hlin := mul_le_mul_of_nonneg_left (hN''.trans (mul_le_mul_of_nonneg_left hd₂ hB)) hD.le
        rw [← mul_assoc] at hlin
        exact add_le_add (add_le_add (hd.trans hd₂) hlin) (mul_le_mul_of_nonneg_left hNt c.quantum.le)
      _ = _ := by ring
  have ht := fock_transport F
  have hz' := (transportPower ht 2 v z).mp hz
  obtain ⟨y, hy, hyN⟩ := hpoly hg hw hz'
  have haction := ordinaryAction_apply F a (axis_valid H (lowerEdge_pos c hR))
    (axis_unit H (lowerEdge_pos c hR)) (LinearIsometryEquiv.refl ℂ K.E) t v
  change _ = S.displacement g v at haction
  rw [haction]
  refine ⟨y, (transportPower ht 2 _ _).mpr hy, hyN.trans ?_⟩
  calc
    _ ≤ ((1 + D * B + c.hbar * B ^ 2) * d ^ 2) ^ 2 * ‖z‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase 2) (norm_nonneg _)
    _ = _ := by dsimp only [d]; ring

private theorem graphBound_smul {E : Spectrum K} {p C : ℝ} {v : K.E} (a : ℂ)
    (hv : E.graphBound p v C) : E.graphBound p (a • v) (‖a‖ * C) := by
  obtain ⟨z, hz, hzb⟩ := hv
  exact ⟨a • z, graphMem.mpr ((E.power p).graph.smul_mem a (graphMem.mp hz)),
    norm_smul a z ▸ mul_le_mul_of_nonneg_left hzb (norm_nonneg _)⟩

private theorem gaussian_translate_bound (E : Spectrum K) (A : PlaneAction K (1 + 0))
    (v : K.E) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ t, E.graphBound 2 (A.W t v) (C * (1 + ‖t‖) ^ 4))
    (s t : PhaseSpace (1 + 0)) (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    E.graphBound 2 (A.W s (vacuumProjection A (A.W t v)))
      (‖(gVolume 1 (1 + 0))⁻¹‖ * (C * 3 ^ (4 : ℕ) * gaussianExchangeMoment 4)) := by
  let a (z : PhaseSpace (1 + 0)) :=
    (weightG 1 z : ℂ) * phase 1 ⟪quarter z, t⟫_ℝ * phase 1 ⟪quarter s, z + t⟫_ℝ
  let f (z : PhaseSpace (1 + 0)) := a z • A.W (s + (z + t)) v
  have ha (z : PhaseSpace (1 + 0)) : ‖a z‖ = weightG 1 z := by
    simp [a, phase_temp, Complex.norm_exp, Complex.mul_re, (weightG_pos 1 z).le]
  have hfa : Continuous a := by
    unfold a
    simp_rw [phase_temp]
    have hgauss := weightG_continuous (n := 1 + 0) 1
    let T : PhaseSpace (1 + 0) →L[ℝ] PhaseSpace (1 + 0) :=
      (quarter : PhaseSpace (1 + 0) →ₗ[ℝ] PhaseSpace (1 + 0)).mkContinuous 1 (fun z => by simp)
    have hquarter : Continuous (quarter : PhaseSpace (1 + 0) →ₗ[ℝ] PhaseSpace (1 + 0)) :=
      T.continuous
    fun_prop
  have hfc : Continuous f := hfa.smul ((A.cont v).comp (by fun_prop))
  have hf : Integrable f := by
    apply ((weightG_int (n := 1 + 0) one_pos).mul_const ‖v‖).mono' hfc.aestronglyMeasurable
    exact ae_of_all _ fun z => by
      change ‖a z • A.W (s + (z + t)) v‖ ≤ weightG 1 z * ‖v‖
      rw [norm_smul, (A.W _).norm_map, ha]
  rw [translatedVacuum_apply]
  change E.graphBound 2 (_ • ∫ z, f z) _
  apply graphBound_smul
  rw [gaussianExchangeMoment, ← integral_const_mul]
  apply integral_graphBound E 2 hf ((gaussianExchangeMoment_integrable 4).const_mul (C * 3 ^ (4 : ℕ)))
  intro z
  obtain ⟨y, hy, hyb⟩ := graphBound_smul (a z) (hA (s + (z + t)))
  refine ⟨y, hy, hyb.trans ?_⟩
  have hnorm : 1 + ‖s + (z + t)‖ ≤ 3 * (1 + ‖z‖) := by
    linarith [norm_add_le s (z + t), norm_add_le z t, norm_nonneg z]
  rw [ha]
  calc
    _ ≤ weightG 1 z * (C * (3 * (1 + ‖z‖)) ^ 4) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hnorm 4) hC) (weightG_pos 1 z).le
    _ = _ := by ring

open private matrixLift matrixLift_error matrixLift_sum oscillatorDifference columnDifference_eq
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorSwapComparison
open private ket_norm from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorExchangeKernel
open ReceiptPrecursorCompactPair (exchange)

private def gaussianConstant : ℝ :=
  ‖(gVolume 1 (1 + 0))⁻¹‖ * (3 : ℝ) ^ (4 : ℕ) * gaussianExchangeMoment 4

private theorem gaussianConstant_nonnegative : 0 ≤ gaussianConstant := by
  unfold gaussianConstant gaussianExchangeMoment
  exact mul_nonneg (by positivity) (integral_nonneg fun z => by positivity [weightG_pos 1 z])

private theorem signed_graphBound {O : Hilbert} (B : Resolution 1 0)
    (J : O.E ≃ₗᵢ[ℂ] Osc (1 + 0)) (ht : Total (ket one_pos B J))
    (E : Spectrum K) (A : PlaneAction K (1 + 0)) (U : Unitary K K)
    (hU : ∀ i v, U ((A.columns B J ht).V i v) =
      exchangeSign (-1) i • (A.columns B J ht).V (exchange i) v)
    {v z : K.E} (hv : Graph (E.power 2) v z) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ t, E.graphBound 2 (A.W t v) (C * (1 + ‖t‖) ^ 4)) :
    E.graphBound 2 (U v) (‖z‖ + (1 + atomScale) ^ 2 * (gaussianConstant * C)) := by
  let d := oscillatorDifference J (-1)
  let D := 1 + atomScale
  let M := (‖d‖ + D) * ‖v‖
  let L := gaussianConstant * C
  let P := ‖z‖ + D ^ 2 * L
  have hD : 0 ≤ D := by dsimp [D, atomScale]; positivity
  have hM : 0 ≤ M := mul_nonneg (add_nonneg (norm_nonneg _) hD) (norm_nonneg _)
  have hL : 0 ≤ L := mul_nonneg gaussianConstant_nonnegative hC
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
  let δ := ε / (M + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨ι, hι, a, b, hb, ha, hnear⟩ := exists_signed_approximation B J hδ
  let := hι
  let q := ∑ i, a i • ket one_pos B J (b i)
  have hq : ‖q‖ ≤ D := by
    calc
      _ ≤ ∑ i, ‖a i • ket one_pos B J (b i)‖ := norm_sum_le _ _
      _ = D := by simpa only [norm_smul, ket_norm B J, mul_one, D] using ha
  have hnear' : ‖d - q‖ < δ := by
    simpa [d, oscillatorDifference, q, sub_eq_add_neg] using hnear
  let f (i j : ι) := A.W (PlaneAction.point B (b i))
    (vacuumProjection A (A.W (-PlaneAction.point B (b j)) v))
  have hbound (i j : ι) : E.graphBound 2 (f i j) L := by
    have h := gaussian_translate_bound E A v hC hA (PlaneAction.point B (b i))
      (-PlaneAction.point B (b j)) (hb i) (by rw [norm_neg]; exact hb j)
    convert h using 1
    dsimp [L, gaussianConstant]
    ring
  choose y hy hny using hbound
  let bcoef (i j : ι) := a i * conj (a j)
  let w := ∑ i, ∑ j, bcoef i j • y i j
  have hgraph : Graph (E.power 2) (matrixLift B J ht A q q v) w := by
    change Graph (E.power 2) (matrixLift B J ht A (∑ i, a i • ket one_pos B J (b i))
      (∑ i, a i • ket one_pos B J (b i)) v) w
    rw [matrixLift_sum B J ht A Finset.univ a b v]
    apply graphMem.mpr
    change ((∑ i, ∑ j, bcoef i j • f i j), w) ∈ (E.power 2).graph
    rw [show ((∑ i, ∑ j, bcoef i j • f i j), w) =
      ∑ i, ∑ j, bcoef i j • (f i j, y i j) by ext <;> simp [w, Prod.fst_sum, Prod.snd_sum]]
    exact (E.power 2).graph.sum_mem fun i _ => (E.power 2).graph.sum_mem fun j _ =>
      (E.power 2).graph.smul_mem _ (graphMem.mp (hy i j))
  have hw : ‖w‖ ≤ D ^ 2 * L := by
    calc
      _ ≤ ∑ i, ∑ j, ‖bcoef i j‖ * L := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hny i j) (norm_nonneg _)
      _ = _ := by
        simp only [bcoef, norm_mul, Complex.norm_conj, mul_assoc, ← Finset.mul_sum,
          ← Finset.sum_mul, ha, D, pow_two]
  let v' := v - matrixLift B J ht A q q v
  refine ⟨v', ⟨z - w, graphSub hv hgraph, (norm_sub_le _ _).trans (add_le_add (le_refl _) hw)⟩, ?_⟩
  rw [dist_eq_norm, he]
  change ‖(v - matrixLift B J ht A d d v) - (v - matrixLift B J ht A q q v)‖ < ε
  rw [sub_sub_sub_cancel_left, norm_sub_rev]
  calc
    _ ≤ (‖d‖ + ‖q‖) * ‖d - q‖ * ‖v‖ := matrixLift_error B J ht A d q v
    _ ≤ M * δ := by
      dsimp only [M]
      rw [mul_right_comm]
      gcongr
    _ < ε := by
      dsimp [δ]
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ (show 0 < M + 1 by linarith)).mpr (by nlinarith)

/-- The actual ordinary dated precursor preserves the second shifted-energy
graph, with an order-four polynomial bound, uniformly over normalized dated
axes from the given harmonics family and all Fock input vectors. -/
theorem dated_fock_power_two (c : Constants) (F : Fock K c.hbar) :
    ∃ C > (0 : ℝ), ∀ (H : Harmonics) (R : ℝ) (hR : 0 < R), 1 ≤ R →
      let a := datedAxis c H hR
      let ha := axis_valid H (lowerEdge_pos c hR)
      let hn := axis_unit H (lowerEdge_pos c hR)
      ∀ {v z : K.E}, Graph (F.energy.power 2) v z →
        F.energy.graphBound 2 (ReceiptPrecursor.precursor F a ha hn v) (C * R ^ 4 * ‖z‖) := by
  obtain ⟨C, hC, hCW⟩ := dated_weyl_bound c F
  obtain ⟨n, hn⟩ := dense_axes
  let B : Resolution 1 0 := splitResolution n hn 1 0
  let J : (oscillatorSpace 1).E ≃ₗᵢ[ℂ] Osc (1 + 0) := LinearIsometryEquiv.refl ℂ _
  let ht := hermiteKet_total one_pos B J
  let D := (1 + atomScale) ^ 2 * gaussianConstant * C
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (sq_nonneg _) gaussianConstant_nonnegative) hC.le
  refine ⟨1 + D, by linarith, ?_⟩
  intro H R hR hlarge
  dsimp only
  intro v z hv
  let a := datedAxis c H hR
  let ha := axis_valid H (lowerEdge_pos c hR)
  let hn := axis_unit H (lowerEdge_pos c hR)
  let I : Unitary K K := LinearIsometryEquiv.refl ℂ _
  let A := ordinaryAction F a ha hn I
  let U := carrierPrecursor F a ha hn I
  have hW (t : PhaseSpace (1 + 0)) :
      F.energy.graphBound 2 (A.W t v) ((C * R ^ 4 * ‖z‖) * (1 + ‖t‖) ^ 4) := by
    convert hCW H R hR hlarge hv t using 1
    ring
  obtain ⟨y, hy, hyb⟩ := signed_graphBound B J ht F.energy A U
    (carrierPrecursor_signed F a ha hn I B J ht) hv (by positivity) hW
  refine ⟨y, hy, hyb.trans ?_⟩
  have hr : 1 ≤ R ^ (4 : ℕ) := one_le_pow₀ hlarge
  calc
    _ = ‖z‖ + D * (R ^ 4 * ‖z‖) := by dsimp only [D]; ring
    _ ≤ R ^ 4 * ‖z‖ + D * (R ^ 4 * ‖z‖) :=
      add_le_add (le_mul_of_one_le_left (norm_nonneg _) hr) le_rfl
    _ = _ := by ring

open ReceiptFreeCharge (coordinates coordinates_pair totalEnergy)
open SpectralBlockSum (blockSpectrum_graph)
open private jointEnergy attach attach_measurable swapBasis swap_price_nonnegative
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFreeCharge

private theorem total_graph_fibres {G L : Hilbert} {ι : Type} [Countable ι]
    (J : Split K G L) (b : HilbertBasis ι ℂ G.E) (E : Spectrum K) (price : ι → ℝ)
    (v z : L.E) :
    Graph ((totalEnergy J b E price).power 2) v z ↔
      ∀ i, Graph (E.mult (fun e => powerSymbol 2 (e + price i)))
        (coordinates J b v i) (coordinates J b z i) := by
  let f : ℝ × ℝ → ℂ := powerSymbol 2 ∘ (Prod.fst + Prod.snd)
  have hf : Measurable f := (powerMeas 2).comp (measurable_fst.add measurable_snd)
  exact (marginalGraph (jointEnergy J b E price) (measurable_fst.add measurable_snd)
    (powerMeas 2) v z).trans
    ((blockSpectrum_graph (coordinates J b) _ hf v z).trans
      (forall_congr' fun i => marginalGraph E (attach_measurable (price i)) hf _ _))

private theorem left_coordinates {G L : Hilbert} {ι : Type} [Countable ι]
    (J : Split K G L) (b : HilbertBasis ι ℂ G.E) (T : Op K) (v : L.E) (i : ι) :
    coordinates J b (J.left.pull T v) i = T (coordinates J b v i) := by
  let V := coordinates J b
  let W : Op L := V.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((amplify ι T).comp V.toLinearIsometry.toContinuousLinearMap)
  have h : J.left.pull T = W := by
    apply onTotal (pairTotal J)
    rintro ⟨v, w⟩
    rw [J.first]
    apply V.injective
    change V (J.pair (T v) w) = V (V.symm (amplify ι T (V (J.pair v w))))
    rw [V.apply_symm_apply]
    apply lp.ext
    funext i
    change coordinates J b (J.pair (T v) w) i = T (coordinates J b (J.pair v w) i)
    rw [coordinates_pair, coordinates_pair, map_smul]
  rw [h]
  change V (V.symm (amplify ι T (V v))) i = _
  rw [V.apply_symm_apply]
  rfl

private theorem lp_norm_bound {ι : Type} {f g : lp (fun _ : ι => K.E) 2} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, ‖f i‖ ≤ C * ‖g i‖) : ‖f‖ ≤ C * ‖g‖ := by
  rw [← Real.norm_of_nonneg hC, ← Complex.norm_real, ← norm_smul]
  exact lp.norm_mono (by norm_num) fun i => by
    simpa only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hC] using h i

private theorem shifted_price_transport {E : Spectrum K} (hE : E.nonnegative)
    (U : Unitary K K) {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ {v z : K.E}, Graph (E.power 2) v z → E.graphBound 2 (U v) (C * ‖z‖))
    {p : ℝ} (hp : 0 ≤ p) {v z : K.E}
    (hz : Graph (E.mult (fun e => powerSymbol 2 (e + p))) v z) :
    ∃ w, Graph (E.mult (fun e => powerSymbol 2 (e + p))) (U v) w ∧
      ‖w‖ ≤ 2 * (C + 1) * ‖z‖ := by
  let f := powerSymbol 2
  let g := fun e : ℝ => powerSymbol 2 (e + p)
  let a : ℂ := (p ^ 2 : ℝ)
  let k := fun _ : ℝ => a
  have hf : Measurable f := powerMeas 2
  have hg : Measurable g := (powerMeas 2).comp (measurable_id.add_const p)
  have hk : Measurable k := measurable_const
  have hreal (e : ℝ) : f e = (((1 + e) ^ (2 : ℕ) : ℝ) : ℂ) := by
    change (((1 + e) ^ (2 : ℝ) : ℝ) : ℂ) = _
    exact congrArg Complex.ofReal (Real.rpow_natCast (1 + e) 2)
  have hreal' (e : ℝ) : g e = (((1 + (e + p)) ^ (2 : ℕ) : ℝ) : ℂ) := hreal (e + p)
  have hconst (w : K.E) : Graph (E.mult k) w (a • w) := by
    have he : k = a • (1 : ℝ → ℂ) := by ext; simp [k]
    have hkBB : IsBoundedBorel k := ⟨hk, ‖a‖, fun _ => le_rfl⟩
    have hb := graphBounded E hkBB w
    have happly : E.bounded k w = a • w := by
      simp only [he, bounded_smul _ bbOne, boundedOne]
    rwa [happly] at hb
  have hfdom : ∀ᵐ e ∂E.law v, ‖f e‖ ≤ 1 * ‖g e‖ := (positiveAE hE v).mono fun e he => by
    rw [hreal, hreal', Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (sq_nonneg _), one_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hkdom : ∀ᵐ e ∂E.law v, ‖k e‖ ≤ 1 * ‖g e‖ := (positiveAE hE v).mono fun e he => by
    simp only [hreal', k, a, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), one_mul]
    exact pow_le_pow_left₀ hp (by linarith) 2
  obtain ⟨v', hv', hvN⟩ := graphOfDomination hf hg hz zero_le_one hfdom
  obtain ⟨w', hw', hwN⟩ := hU hv'
  obtain ⟨v₀, hv₀, hv₀N⟩ := graphOfDomination hk hg hz zero_le_one hkdom
  have hprice : ‖a • U v‖ ≤ ‖z‖ := by
    rw [← map_smul, U.norm_map, ← graphUnique hv₀ (hconst v)]
    simpa only [one_mul] using hv₀N
  have hsum := graphAdd hf hk hw' (hconst (U v))
  have hdom : ∀ᵐ e ∂E.law (U v), ‖g e‖ ≤ 2 * ‖(f + k) e‖ := by
    exact ae_of_all _ fun e => by
      rw [hreal', Pi.add_apply, hreal, show k e = ((p ^ 2 : ℝ) : ℂ) by rfl,
        ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      nlinarith [sq_nonneg (1 + e - p)]
  obtain ⟨w, hw, hwn⟩ := graphOfDomination hg (hf.add hk) hsum (by norm_num) hdom
  refine ⟨w, hw, hwn.trans ?_⟩
  calc
    _ ≤ 2 * (‖w'‖ + ‖a • U v‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ 2 * (C * ‖z‖ + ‖z‖) := by
      rw [one_mul] at hvN
      gcongr
      exact hwN.trans (mul_le_mul_of_nonneg_left hvN hC)
    _ = _ := by ring

private theorem total_power_two {G L : Hilbert} {ι : Type} [Countable ι]
    (J : Split K G L) (b : HilbertBasis ι ℂ G.E) (E : Spectrum K)
    (hE : E.nonnegative) (price : ι → ℝ) (hp : ∀ i, 0 ≤ price i)
    (U : Unitary K K) {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ {v z : K.E}, Graph (E.power 2) v z → E.graphBound 2 (U v) (C * ‖z‖))
    {v z : L.E} (hz : Graph ((totalEnergy J b E price).power 2) v z) :
    (totalEnergy J b E price).graphBound 2 (J.left.pull (unitaryOp U) v) (2 * (C + 1) * ‖z‖) := by
  let A := coordinates J b
  let D := 2 * (C + 1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have h := (total_graph_fibres J b E price v z).mp hz
  choose w hw hwb using fun i => shifted_price_transport hE U hC hU (hp i) (h i)
  have hwlp : Memℓp w 2 := ((lp.memℓp (A z)).norm.const_smul D).mono hwb
  let W : lp (fun _ : ι => K.E) 2 := ⟨w, hwlp⟩
  refine ⟨A.symm W, (total_graph_fibres J b E price _ _).mpr ?_, ?_⟩
  · intro i
    rw [left_coordinates]
    change Graph _ (U (A v i)) (A (A.symm W) i)
    rw [A.apply_symm_apply]
    exact hw i
  · rw [A.symm.norm_map, ← A.norm_map z]
    exact lp_norm_bound hD hwb

/-- Field fibres on the actual receipt occupation basis. -/
def occupationCoordinates (W : Swap x H l) :
    Unitary W.kit.H (joint x.H (Fin l.count → ℕ)) :=
  coordinates W.kit.split (swapBasis W)

/-- The supplied identification of field vectors acts in both directions
on the shifted second-order graphs with the indicated norm bounds. -/
structure CarrierPowerTwo (x : Realized c) (M N : ℝ) : Prop where
  toFock : ∀ {v z : x.H.E}, Graph (x.D.energy.power 2) v z →
    x.F.energy.graphBound 2 (x.J.symm v) (M * ‖z‖)
  ofFock : ∀ {v z : x.H.E}, Graph (x.F.energy.power 2) v z →
    x.D.energy.graphBound 2 (x.J v) (N * ‖z‖)

/-- Spectral transport by the field identification suffices for a unit-cost
transfer. The known transport by the energy identification supplies this
when the carrier maps agree in the required direction. -/
theorem carrierPowerTwo_of_energyMap (x : Realized c) (h : x.J.symm = x.energyMap) :
    CarrierPowerTwo x 1 1 := by
  have ht : Transported x.D.energy x.F.energy x.J.symm := h ▸ BindingTrueGraph.energyTransport x
  constructor
  · intro v z hz
    exact ⟨x.J.symm z, (transportPower ht 2 _ _).mp hz, by rw [x.J.symm.norm_map, one_mul]⟩
  · intro v z hz
    exact ⟨x.J z, (transportPower (transportSymm ht) 2 _ _).mp hz,
      by rw [x.J.norm_map, one_mul]⟩

/-- The dated field precursor acts on all vectors in the second-order graph
of the literal receipt charge, including entangled field–equipment inputs.
The two carrier transfer bounds and the free input moment are explicit. -/
theorem dated_receipt_power_two (x : Realized c) :
    ∃ C > (0 : ℝ), ∀ {F : Barrier} {s : Span F} {R T a₁ a₂ : ℝ}
      {l : Catch s R T a₁ a₂} {H : Harmonics} (W : Swap x H l)
      (hR : 0 < R), 1 ≤ R → ∀ {M N : ℝ}, 0 ≤ M → 0 ≤ N →
      CarrierPowerTwo x M N →
      let a := datedAxis c H hR
      let ha := axis_valid H (lowerEdge_pos c hR)
      let hn := axis_unit H (lowerEdge_pos c hR)
      ∀ {v z : W.kit.H.E}, Graph ((ReceiptFreeCharge.ofSwap W).total.power 2) v z →
        (ReceiptFreeCharge.ofSwap W).total.graphBound 2
          (W.kit.split.left.pull (unitaryOp (ReceiptPrecursor.fieldPrecursor x a ha hn)) v)
          (2 * (C * M * N + 1) * R ^ 4 * ‖z‖) := by
  obtain ⟨C, hC, hOrd⟩ := dated_fock_power_two c x.F
  refine ⟨C, hC, ?_⟩
  intro F s R T a₁ a₂ l H W hR hlarge M N hM hN hcarry
  dsimp only
  intro v z hz
  let a := datedAxis c H hR
  let ha := axis_valid H (lowerEdge_pos c hR)
  let hn := axis_unit H (lowerEdge_pos c hR)
  let U := ReceiptPrecursor.fieldPrecursor x a ha hn
  let D := C * M * N
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hfield {v z : x.H.E} (hz : Graph (x.D.energy.power 2) v z) :
      x.D.energy.graphBound 2 (U v) (D * R ^ 4 * ‖z‖) := by
    obtain ⟨a₀, h₀, h₀N⟩ := hcarry.toFock hz
    obtain ⟨a₁, h₁, h₁N⟩ := hOrd H R hR hlarge h₀
    obtain ⟨a₂, h₂, h₂N⟩ := hcarry.ofFock h₁
    refine ⟨a₂, h₂, h₂N.trans ?_⟩
    calc
      _ ≤ N * (C * R ^ 4 * (M * ‖z‖)) :=
        mul_le_mul_of_nonneg_left (h₁N.trans (mul_le_mul_of_nonneg_left h₀N (by positivity))) hN
      _ = _ := by dsimp [D]; ring
  obtain ⟨w, hw, hwb⟩ := total_power_two W.kit.split (swapBasis W) x.D.energy x.D.positive
    (fun n => c.mass * l.charge n) (swap_price_nonnegative W) U (by positivity) hfield hz
  refine ⟨w, hw, hwb.trans ?_⟩
  have hR₄ : 1 ≤ R ^ (4 : ℕ) := one_le_pow₀ hlarge
  calc
    _ ≤ 2 * (D * R ^ 4 + R ^ 4) * ‖z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (le_refl _) hR₄) (by norm_num)) (norm_nonneg _)
    _ = _ := by dsimp [D]; ring

/-- Coordinatewise Hilbert estimates with a square-summable majorant lift to
the full receipt norm, and shifted second-order output bounds then control
the unshifted endpoint graph difference. -/
theorem receipt_interpolate_fibres (W : Swap x H l) (U V : Unitary x.H x.H)
    {v : W.kit.H.E} (budget : lp (fun _ : Fin l.count → ℕ => ℝ) 2) {B₁ B₂ : ℝ}
    (h : ∀ i, ‖U (occupationCoordinates W v i) - V (occupationCoordinates W v i)‖ ≤
      ‖budget i‖)
    (h₁ : (ReceiptFreeCharge.ofSwap W).total.graphBound 2
      (W.kit.split.left.pull (unitaryOp U) v) B₁)
    (h₂ : (ReceiptFreeCharge.ofSwap W).total.graphBound 2
      (W.kit.split.left.pull (unitaryOp V) v) B₂) :
    ∃ y₁ y₂, Graph (ReceiptFreeCharge.ofSwap W).total.operator
      (W.kit.split.left.pull (unitaryOp U) v) y₁ ∧
      Graph (ReceiptFreeCharge.ofSwap W).total.operator
        (W.kit.split.left.pull (unitaryOp V) v) y₂ ∧
      ‖y₁ - y₂‖ ^ 2 ≤ ‖budget‖ * (B₁ + B₂) := by
  let A := occupationCoordinates W
  let v₁ := W.kit.split.left.pull (unitaryOp U) v
  let v₂ := W.kit.split.left.pull (unitaryOp V) v
  have hnorm : ‖v₁ - v₂‖ ≤ ‖budget‖ := by
    rw [← A.norm_map (v₁ - v₂)]
    apply lp.norm_mono (by norm_num)
    intro i
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply]
    change ‖coordinates W.kit.split (swapBasis W) (W.kit.split.left.pull (unitaryOp U) v) i -
      coordinates W.kit.split (swapBasis W) (W.kit.split.left.pull (unitaryOp V) v) i‖ ≤ _
    rw [left_coordinates, left_coordinates]
    exact h i
  obtain ⟨z₁, hz₁, hz₁N⟩ := h₁
  obtain ⟨z₂, hz₂, hz₂N⟩ := h₂
  obtain ⟨y₁, y₂, hy₁, hy₂, hy⟩ := receipt_interpolate W hz₁ hz₂
  exact ⟨y₁, y₂, hy₁, hy₂, hy.trans (mul_le_mul hnorm
    ((norm_sub_le _ _).trans (add_le_add hz₁N hz₂N)) (norm_nonneg _) (norm_nonneg _))⟩

open ReceiptPrecursorCompactPair (rawPairing)
open ReceiptPrecursorWeylRate (compactPositionAmp ShearColumnBound exchange_rate)

/-- Apply the compact-versus-dated exchange estimate to each actual
occupation fibre. The caught input supplies the ordinary first graph and
Wick bounds there, and the compact branch supplies its shifted second
moment. The output is the unshifted charge graph difference. -/
theorem receipt_exchange_rate {x : Realized c} (w : Field x) (A : Shear c) (S : Sectors x.H)
    (b : WhiteBasis) (hx : x.θ.boundary = A.boundary S b) (H : Harmonics)
    {θ : ℝ} (hθ : 0 < θ) (j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∃ P > (0 : ℝ), ∀ {F : Barrier} {s : Span F} {R T a₁ a₂ : ℝ}
      {l : Catch s R T a₁ a₂} (W : Swap x H l) (hR : 0 < R), 1 ≤ R → (4 / θ) ^ 5 ≤ R →
      (1 / 2 : ℝ) ≤ rawPairing c H hθ hR →
      ∃ U : Unitary x.H x.H,
        unitaryOp U ∈ supportedLabels x (Metric.closedBall (0 : Space3) (θ * R * c.length / 2)) ∧
        Function.Involutive U ∧
        ∀ {v z : W.kit.H.E} {M N B : ℝ} (budget : lp (fun _ : Fin l.count → ℕ => ℝ) 2),
        0 ≤ M → 0 ≤ N →
        CarrierPowerTwo x M N →
        Graph ((ReceiptFreeCharge.ofSwap W).total.power 2) v z →
        (ReceiptFreeCharge.ofSwap W).total.graphBound 2
          (W.kit.split.left.pull (unitaryOp U) v) B →
        (∀ i,
          let u := x.J.symm (occupationCoordinates W v i)
          ∃ z₁ κ, Graph ((S.fock c.hbar).energy.power 1) u z₁ ∧
            ShearColumnBound A S b (compactPositionAmp c H hθ hR) u κ ∧
            (1 + atomScale) ^ 2 * (‖(gVolume 1 (1 + 0))⁻¹‖ *
              ((C / R ^ j * (‖z₁‖ + ‖u‖) + 3 * κ) * 3 ^ (3 : ℕ)) *
              gaussianExchangeMoment 3) ≤ ‖budget i‖) →
        let a := datedAxis c H hR
        let ha := axis_valid H (lowerEdge_pos c hR)
        let hn := axis_unit H (lowerEdge_pos c hR)
        let v₁ := W.kit.split.left.pull (unitaryOp U) v
        let v₂ := W.kit.split.left.pull (unitaryOp (ReceiptPrecursor.fieldPrecursor x a ha hn)) v
        ∃ y₁ y₂, Graph (ReceiptFreeCharge.ofSwap W).total.operator v₁ y₁ ∧
          Graph (ReceiptFreeCharge.ofSwap W).total.operator v₂ y₂ ∧
          ‖y₁ - y₂‖ ^ 2 ≤ ‖budget‖ * (B + 2 * (P * M * N + 1) * R ^ 4 * ‖z‖) := by
  obtain ⟨C, hC, hWeyl⟩ := exchange_rate w A S b hx H hθ j
  obtain ⟨P, hP, hDated⟩ := dated_receipt_power_two x
  refine ⟨C, hC, P, hP, ?_⟩
  intro F s R T a₁ a₂ l W hR hlarge hmesh hp
  obtain ⟨U, hs, hi, hU⟩ := hWeyl R hR hlarge hmesh hp
  refine ⟨U, hs, hi, ?_⟩
  intro v z M N B budget hM hN hcarry hz hcompact hcolumns
  apply receipt_interpolate_fibres W U _ budget _ hcompact (hDated W hR hlarge hM hN hcarry hz)
  intro i
  obtain ⟨z₁, κ, hgraph, hwick, hbudget⟩ := hcolumns i
  have h := hU (x.J.symm (occupationCoordinates W v i)) z₁ κ hgraph hwick
  dsimp only at h
  rw [x.J.apply_symm_apply] at h
  exact h.trans hbudget

end QG.Scalar.Binding.ReceiptPrecursorChargeRate
