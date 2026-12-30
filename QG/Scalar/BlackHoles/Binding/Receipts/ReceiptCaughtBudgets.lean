import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorCommonRate
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptOccupationCovariance
import QG.Scalar.Integration.Calibration.CutWeylDriftBudget

/-! Fourth-moment and occupation-fibre budgets on the actual receipt kit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Recognition QG.Spectral
open QG.Boson QG.Approximation QG.Oscillator QG.Witness QG.Scalar.Fields

namespace QG.Scalar.Binding.ReceiptCaughtBudgets

open ReceiptPrecursorChargeRate (CarrierPowerTwo occupationCoordinates)
open ReceiptPrecursorWeylRate (ShearColumnBound compactPositionAmp)
open ReceiptWickGradient (linearPart)
open private jointEnergy jointEnergy_nonnegativeAE cut_fst cut_snd swapBasis swap_diagonal
  swap_price_nonnegative stateLaw_of_cut from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFreeCharge
open private total_graph_fibres fock_transport lp_norm_bound
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorChargeRate
open private ordinary_sectors_eq from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorWeylRate

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a₁ a₂ : ℝ} {l : Catch s R T a₁ a₂} {H : Harmonics}

private def fourth (e : ℝ) : ℝ := (1 + e) ^ 4

private theorem fourth_nonneg (e : ℝ) : 0 ≤ fourth e := by
  unfold fourth
  positivity

private theorem fourth_measurable : Measurable fourth := by
  unfold fourth
  fun_prop

private theorem fourth_add_le {e p : ℝ} (he : 0 ≤ e) (hp : 0 ≤ p) :
    fourth (e + p) ≤ 8 * (fourth e + fourth p) := by
  let a := 1 + e
  let b := 1 + p
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  calc
    fourth (e + p) ≤ (a + b) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by dsimp [a, b]; linarith) 4
    _ ≤ _ := by
      apply sub_nonneg.mp
      change 0 ≤ 8 * (a ^ 4 + b ^ 4) - (a + b) ^ 4
      rw [show 8 * (a ^ 4 + b ^ 4) - (a + b) ^ 4 =
        (a - b) ^ 2 * (7 * a ^ 2 + 10 * a * b + 7 * b ^ 2) by ring]
      positivity

private theorem pure_law {K : Hilbert} {Y : Type} [MeasurableSpace Y]
    (E : Spectral K Y) (v : K.E) (hv : ‖v‖ = 1) :
    stateLaw (Density.pure v hv) E = E.law v := by
  have hz : E.law 0 = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    exact (lawZero E .univ 0).mpr (map_zero _)
  ext D hD
  rw [stateLaw, Measure.sum_apply _ hD, tsum_eq_single 0]
  · simp [Density.pure]
  · intro n hn
    simp [Density.pure, hn, hz]

open ReceiptOccupationCovariance (occupationProb)
open ReceiptCoherentVariance (reducedLaw_eq_resolution)
open ReceiptMemoryRead (resolution_law)

/-- A summable fourth-price reading on the full occupation law is the shifted
fourth moment of the actual equipment reduction, including every spectator. -/
theorem equipment_fourth_of_occupation (W : Swap x H l) {v : W.kit.H.E}
    {σ : State W.kit.equipment} {G : ℝ} (hσ : VectorInput W.kit.split.right.pull v σ)
    (h : HasSum (fun i => (1 + c.mass * l.charge i) ^ (4 : ℕ) * occupationProb W v i) G) :
    Integrable (fun e : ℝ => (1 + e) ^ (4 : ℕ)) (stateLaw σ W.kit.A) ∧
      (∫ e, (1 + e) ^ (4 : ℕ) ∂stateLaw σ W.kit.A) = G := by
  change HasSum (fun i => fourth (c.mass * l.charge i) * occupationProb W v i) G at h
  have h₀ : ∀ i, 0 ≤ fourth (c.mass * l.charge i) * occupationProb W v i :=
    fun i => mul_nonneg (fourth_nonneg _) (sq_nonneg _)
  have hG : 0 ≤ G := by
    rw [← h.tsum_eq]
    exact tsum_nonneg h₀
  have hPos : 0 ≤ᵐ[stateLaw σ W.kit.A] fourth := ae_of_all _ fourth_nonneg
  have hRead :
      (∫⁻ e, ENNReal.ofReal (fourth e) ∂stateLaw σ W.kit.A) = ENNReal.ofReal G := by
    rw [reducedLaw_eq_resolution W hσ, resolution_law, lintegral_sum_measure, ← h.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg h₀ h.summable]
    apply tsum_congr
    intro i
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
      ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm, occupationProb]
  have hInt : Integrable fourth (stateLaw σ W.kit.A) :=
    (lintegral_ofReal_ne_top_iff_integrable fourth_measurable.aestronglyMeasurable hPos).mp
      (hRead.trans_ne ENNReal.ofReal_ne_top)
  refine ⟨hInt, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hPos] at hRead
  change (∫ e, fourth e ∂stateLaw σ W.kit.A) = G
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fourth_nonneg), ENNReal.toReal_ofReal hG]
    using congrArg ENNReal.toReal hRead

/-- The two actual reduced fourth moments give the shifted order-two graph on
the same receipt vector. The bound needs no independence of the reductions. -/
theorem input_power_two_of_reduced_fourth (W : Swap x H l)
    {v : W.kit.H.E} {ρ : State x.H} {τ : State W.kit.equipment} {D P : ℝ}
    (hρ : VectorInput W.kit.split.left.pull v ρ)
    (hτ : VectorInput W.kit.split.right.pull v τ)
    (hD : Integrable (fun e : ℝ => (1 + e) ^ (4 : ℕ)) (stateLaw ρ x.D.energy))
    (hP : Integrable (fun e : ℝ => (1 + e) ^ (4 : ℕ)) (stateLaw τ W.kit.A))
    (hDb : (∫ e, (1 + e) ^ (4 : ℕ) ∂stateLaw ρ x.D.energy) ≤ D)
    (hPb : (∫ e, (1 + e) ^ (4 : ℕ) ∂stateLaw τ W.kit.A) ≤ P) :
    ∃ z, Graph ((ReceiptFreeCharge.ofSwap W).total.power 2) v z ∧
      ‖z‖ ^ 2 ≤ 8 * (D + P) := by
  let E := jointEnergy W.kit.split (swapBasis W) x.D.energy (fun n => c.mass * l.charge n)
  let μ := E.law v
  let f : ℝ × ℝ → ℝ := Prod.fst + Prod.snd
  have hf : Measurable f := measurable_fst.add measurable_snd
  have hρ' : Reduced W.kit.split.left.pull (Density.pure v hρ.1) ρ :=
    fun A => by rw [pureRead, hρ.2]; rfl
  have hτ' : Reduced W.kit.split.right.pull (Density.pure v hρ.1) τ :=
    fun A => by rw [pureRead, hτ.2]; rfl
  have hρlaw : μ.map Prod.fst = stateLaw ρ x.D.energy := by
    rw [← stateLaw_of_cut hρ' (cut_fst W.kit.split (swapBasis W) x.D.energy
      (fun n => c.mass * l.charge n)), pure_law]
    rfl
  have hτlaw : μ.map Prod.snd = stateLaw τ W.kit.A := by
    rw [← stateLaw_of_cut hτ' (cut_snd W.kit.split (swapBasis W) x.D.energy
      (fun n => c.mass * l.charge n) (swap_diagonal W)), pure_law]
    rfl
  have hD' : Integrable (fourth ∘ Prod.fst) μ := by
    apply Integrable.comp_measurable (g := fourth) _ measurable_fst
    rwa [hρlaw]
  have hP' : Integrable (fourth ∘ Prod.snd) μ := by
    apply Integrable.comp_measurable (g := fourth) _ measurable_snd
    rwa [hτlaw]
  have hSum := (hD'.add hP').const_mul (8 : ℝ)
  have hdom : ∀ᵐ q ∂μ, fourth (f q) ≤ (8 : ℝ) * (fourth q.1 + fourth q.2) :=
    (jointEnergy_nonnegativeAE W.kit.split (swapBasis W) x.D.energy
      (fun n => c.mass * l.charge n) x.D.positive (swap_price_nonnegative W) v).mono
      fun _ h => fourth_add_le h.1 h.2
  have hTot : Integrable (fourth ∘ f) μ :=
    hSum.mono' (fourth_measurable.comp hf).aestronglyMeasurable
      (hdom.mono fun q hq => by
        change ‖fourth (f q)‖ ≤ _
        rwa [Real.norm_of_nonneg (fourth_nonneg _)])
  let Q := ReceiptFreeCharge.ofSwap W
  have hmap : Q.total.law v = μ.map f := rfl
  have hTot' : Integrable fourth (Q.total.law v) := by
    rw [hmap]
    exact (integrable_map_measure fourth_measurable.aestronglyMeasurable hf.aemeasurable).mpr hTot
  have he (e : ℝ) : (1 + e) ^ (2 * (2 : ℝ)) = fourth e := by
    rw [show 2 * (2 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    rfl
  obtain ⟨z, hz⟩ := graphExists.mp ((powerMoment Q.nonnegative 2 v).mpr
    (by simpa only [he] using hTot'))
  refine ⟨z, hz, ?_⟩
  rw [powerNorm Q.nonnegative hz, show (fun e : ℝ => (1 + e) ^ (2 * (2 : ℝ))) =
    fourth from funext he, hmap, integral_map hf.aemeasurable fourth_measurable.aestronglyMeasurable]
  calc
    _ ≤ ∫ q, 8 * (fourth q.1 + fourth q.2) ∂μ :=
      integral_mono_ae hTot hSum hdom
    _ = 8 * ((∫ e, fourth e ∂stateLaw ρ x.D.energy) +
        ∫ e, fourth e ∂stateLaw τ W.kit.A) := by
      rw [integral_const_mul]
      change 8 * (∫ q, (fourth ∘ Prod.fst) q + (fourth ∘ Prod.snd) q ∂μ) = _
      have h1 : (∫ q, (fourth ∘ Prod.fst) q ∂μ) = ∫ e, fourth e ∂stateLaw ρ x.D.energy := by
        rw [← hρlaw]
        exact (integral_map measurable_fst.aemeasurable fourth_measurable.aestronglyMeasurable).symm
      have h2 : (∫ q, (fourth ∘ Prod.snd) q ∂μ) = ∫ e, fourth e ∂stateLaw τ W.kit.A := by
        rw [← hτlaw]
        exact (integral_map measurable_snd.aemeasurable fourth_measurable.aestronglyMeasurable).symm
      rw [integral_add hD' hP', h1, h2]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hDb hPb) (by norm_num)

private theorem occupation_atoms (W : Swap x H l) {v z : W.kit.H.E}
    (hz : Graph ((ReceiptFreeCharge.ofSwap W).total.power 2) v z)
    (i : Fin l.count → ℕ) :
    x.D.energy.graphBound 2 (occupationCoordinates W v i) ‖occupationCoordinates W z i‖ := by
  let p := c.mass * l.charge i
  have hp : 0 ≤ p := swap_price_nonnegative W i
  have h₀ := (total_graph_fibres W.kit.split (swapBasis W) x.D.energy
    (fun n => c.mass * l.charge n) v z).mp hz i
  have hreal (e : ℝ) : powerSymbol 2 e = (((1 + e) ^ (2 : ℕ) : ℝ) : ℂ) := by
    exact congrArg Complex.ofReal (Real.rpow_natCast (1 + e) 2)
  have hdom : ∀ᵐ e ∂x.D.energy.law (occupationCoordinates W v i),
      ‖powerSymbol 2 e‖ ≤ 1 * ‖powerSymbol 2 (e + p)‖ :=
    (positiveAE x.D.positive (occupationCoordinates W v i)).mono fun e he => by
      rw [hreal, hreal, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (sq_nonneg _), one_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  obtain ⟨y, hy, hyb⟩ := graphOfDomination (powerMeas 2)
    ((powerMeas 2).comp (measurable_id.add_const p)) h₀ zero_le_one hdom
  exact ⟨y, hy, by simpa only [occupationCoordinates, one_mul] using hyb⟩

/-- Order one on the ordinary field has an aggregate square-summable graph
column controlled by the order-two graph on the receipt kit. -/
theorem ordinary_fibre_power_one (W : Swap x H l) (A : Shear c) (S : Sectors x.H)
    (b : WhiteBasis) (hx : x.θ.boundary = A.boundary S b)
    {v z : W.kit.H.E} {M N : ℝ} (hM : 0 ≤ M) (hcarry : CarrierPowerTwo x M N)
    (hz : Graph ((ReceiptFreeCharge.ofSwap W).total.power 2) v z) :
    ∃ y : lp (fun _ : Fin l.count → ℕ => x.H.E) 2,
      (∀ i, Graph ((S.fock c.hbar).energy.power 1)
        (x.J.symm (occupationCoordinates W v i)) (y i)) ∧ ‖y‖ ≤ M * ‖z‖ := by
  have h (i : Fin l.count → ℕ) :
      ∃ y, Graph ((S.fock c.hbar).energy.power 1) (x.J.symm (occupationCoordinates W v i)) y ∧
        ‖y‖ ≤ M * ‖occupationCoordinates W z i‖ := by
    obtain ⟨w, hw, hwb⟩ := occupation_atoms W hz i
    obtain ⟨q, hq, hqb⟩ := hcarry.toFock hw
    have hu := (transportPower (fock_transport x.F) 2 _ _).mp hq
    rw [ordinary_sectors_eq hx] at hu
    obtain ⟨y, hy, hyb⟩ := powerMono (S.energyScale c.quantum).nonnegative
      (by norm_num : (1 : ℝ) ≤ 2) hu
    exact ⟨y, hy, hyb.trans (hqb.trans (mul_le_mul_of_nonneg_left hwb hM))⟩
  choose y hy hyb using h
  let Y : lp (fun _ : Fin l.count → ℕ => x.H.E) 2 :=
    ⟨y, ((lp.memℓp (occupationCoordinates W z)).norm.const_smul M).mono hyb⟩
  refine ⟨Y, hy, ?_⟩
  rw [← (occupationCoordinates W).norm_map z]
  exact lp_norm_bound hM hyb


/-- Generator outputs on the ordinary field fibres of one actual joint input.
The graph conditions fix these outputs uniquely. -/
structure WickColumns (W : Swap x H l) (A : Shear c) (S : Sectors x.H)
    (b : WhiteBasis) (f : Amp) (v : W.kit.H.E) where
  quadratic : lp (fun _ : Fin l.count → ℕ => x.H.E) 2
  linear : lp (fun _ : Fin l.count → ℕ => x.H.E) 2
  quadratic_graph : ∀ i, Graph ((A.form (shift f)).quadraticPart.stoneSpectrum S b).operator
    (x.J.symm (occupationCoordinates W v i)) (quadratic i)
  linear_graph : ∀ i, Graph ((linearPart (A.form (shift f))).stoneSpectrum S b).operator
    (x.J.symm (occupationCoordinates W v i)) (linear i)

private theorem drift_one_weighted (A : Shear c) (f : Amp) (hf : Amplitude f) (m : ℕ) :
    Amplitude (weightAmp (labelWeight m) (configuration ((A.form (shift f)).drift 1))) := by
  obtain ⟨_, _, h⟩ := QG.Scalar.Integration.cutWeyl_drift_weightedBudget A m
  have ha := (h hf).1
  let P := A.form (shift f)
  let τ : ℝ := -1 / c.hbar
  let d := configuration (P.drift τ)
  let g := weightAmp (labelWeight m) (configuration (P.drift 1))
  have he : P.drift 1 = (-c.hbar) • P.drift τ := by
    simp only [WickForm.drift, smul_smul]
    congr 1
    dsimp [τ]
    field_simp [ne_of_gt c.quantum]
  have hg : g =ᵐ[volume] ((-c.hbar : ℝ) : ℂ) • weightAmp (labelWeight m) d := by
    filter_upwards [config_smul (-c.hbar) (P.drift τ)] with k hk
    dsimp only [g, d, weightAmp, Pi.smul_apply] at *
    rw [he, hk]
    exact smul_comm _ _ _
  have hSm := amplitude_smul ((-c.hbar : ℝ) : ℂ) ha
  refine ⟨fun i => MemLp.ae_eq (hg.mono fun k hk => (congrFun hk i).symm) (hSm.1 i), ?_⟩
  filter_upwards [hg, hSm.2] with k hk hscreen
  change Screen k (g k)
  rw [hk]
  exact hscreen

/-- The literal compact quadratic and Riesz drift have square-summable
generator outputs. The constants here use global graph control. -/
theorem compact_wick_columns (W : Swap x H l) (A : Shear c) (S : Sectors x.H)
    (b : WhiteBasis) {θ : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    let f := compactPositionAmp c H hθ hR
    ∃ Kq ≥ (0 : ℝ), ∃ Kl ≥ (0 : ℝ), ∀ {v : W.kit.H.E}
      (y : lp (fun _ : Fin l.count → ℕ => x.H.E) 2),
      (∀ i, Graph ((S.fock c.hbar).energy.power 1)
        (x.J.symm (occupationCoordinates W v i)) (y i)) →
      ∃ w : WickColumns W A S b f v, ‖w.quadratic‖ ≤ Kq * ‖y‖ ∧
        ‖w.linear‖ ≤ Kl * ‖y‖ := by
  intro f
  have hf : Amplitude f := amplitude_valid c.quantum _
  obtain ⟨Kq, hKq, hq⟩ := A.quadratic_graphControl S b (S.energyScale c.quantum)
  obtain ⟨Kl, hKl, hl⟩ := ReceiptWickGradient.linear_graphControl A S
  let Q := Kq 0 * normAmp (weightAmp (labelWeight 0) f)
  let L := Kl 0 * normAmp (weightAmp (labelWeight 1) (configuration ((A.form (shift f)).drift 1)))
  have hA := hq f hf (weighted_amplitude_valid 0 c.quantum _)
  have hB := hl b (shift f) (fun m => drift_one_weighted A f hf (m + 1))
  obtain ⟨q, _, _, hqN, _, _, hqGraph, _, _⟩ := hA 0
  obtain ⟨r, _, _, hrN, _, _, hrGraph, _, _⟩ := hB 0
  have hQ : 0 ≤ Q := hqN.trans' (norm_nonneg q)
  have hL : 0 ≤ L := hrN.trans' (norm_nonneg r)
  refine ⟨Q, hQ, L, hL, ?_⟩
  intro v y hy
  have hInv (i : Fin l.count → ℕ) := (Boson.Removal.graphInverse_iff
    (S.energyScale c.quantum).nonnegative 1 _ _).mp (by
      simpa only [Nat.cast_one] using hy i)
  have hqB (i : Fin l.count → ℕ) : ‖q (y i)‖ ≤ Q * ‖y i‖ :=
    (q.le_opNorm _).trans (mul_le_mul_of_nonneg_right hqN (norm_nonneg _))
  have hrB (i : Fin l.count → ℕ) : ‖r (y i)‖ ≤ L * ‖y i‖ :=
    (r.le_opNorm _).trans (mul_le_mul_of_nonneg_right hrN (norm_nonneg _))
  let q' : lp (fun _ : Fin l.count → ℕ => x.H.E) 2 :=
    ⟨fun i => q (y i), ((lp.memℓp y).norm.const_smul Q).mono hqB⟩
  let r' : lp (fun _ : Fin l.count → ℕ => x.H.E) 2 :=
    ⟨fun i => r (y i), ((lp.memℓp y).norm.const_smul L).mono hrB⟩
  refine ⟨⟨q', r', ?_, ?_⟩, lp_norm_bound hQ hqB, lp_norm_bound hL hrB⟩
  · intro i
    rw [hInv i]
    exact hqGraph (y i)
  · intro i
    rw [hInv i]
    exact hrGraph (y i)

open ReceiptPrecursorExchangeKernel (atomScale gaussianExchangeMoment)
open private gaussianExchangeMoment_nonneg from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorExchangeKernel

/-- The constant of the integrated polynomial Weyl bound at degree three. -/
def gaussianFactor : ℝ :=
  (1 + atomScale) ^ 2 * ‖(gVolume 1 (1 + 0))⁻¹‖ * 3 ^ (3 : ℕ) * gaussianExchangeMoment 3

private theorem gaussianFactor_nonneg : 0 ≤ gaussianFactor := by
  unfold gaussianFactor
  have := gaussianExchangeMoment_nonneg 3
  positivity

private def fibreNorms {ι : Type} {E : Type} [NormedAddCommGroup E]
    (v : lp (fun _ : ι => E) 2) : lp (fun _ : ι => ℝ) 2 :=
  ⟨fun i => ‖v i‖, (lp.memℓp v).norm⟩

private theorem fibreNorms_norm {ι : Type} {E : Type} [NormedAddCommGroup E]
    (v : lp (fun _ : ι => E) 2) : ‖fibreNorms v‖ = ‖v‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [fibreNorms, norm_norm]

/-- Assemble the actual Wick columns and ordinary energy column into the
occupation budget consumed by the common exchange estimate. -/
theorem aggregate_weyl_budget (W : Swap x H l) (A : Shear c) (S : Sectors x.H)
    (b : WhiteBasis) (f : Amp) {v : W.kit.H.E} {d : ℝ} (hd : 0 ≤ d)
    (y : lp (fun _ : Fin l.count → ℕ => x.H.E) 2)
    (hy : ∀ i, Graph ((S.fock c.hbar).energy.power 1) (x.J.symm (occupationCoordinates W v i)) (y i))
    (w : WickColumns W A S b f v) :
    let τ := (-1 : ℝ) / c.hbar
    let r := (A.form (shift f)).r
    ∃ budget : lp (fun _ : Fin l.count → ℕ => ℝ) 2,
      (∀ i, let u := x.J.symm (occupationCoordinates W v i)
        ∃ y₁ κ, Graph ((S.fock c.hbar).energy.power 1) u y₁ ∧
          ShearColumnBound A S b f u κ ∧
          (1 + atomScale) ^ 2 * (‖(gVolume 1 (1 + 0))⁻¹‖ *
            ((d * (‖y₁‖ + ‖u‖) + 3 * κ) * 3 ^ (3 : ℕ)) * gaussianExchangeMoment 3)
            ≤ ‖budget i‖) ∧
      ‖budget‖ ≤ gaussianFactor *
        (d * (‖y‖ + ‖v‖) + 3 * (|τ| * (‖w.quadratic‖ + ‖w.linear‖) + |τ * r| * ‖v‖)) := by
  intro τ r
  let V := fibreNorms (occupationCoordinates W v)
  let Y := fibreNorms y
  let Q := fibreNorms w.quadratic
  let L := fibreNorms w.linear
  let K := |τ| • (Q + L) + |τ * r| • V
  let B := gaussianFactor • (d • (Y + V) + (3 : ℝ) • K)
  have hV : ‖V‖ = ‖v‖ := (fibreNorms_norm _).trans ((occupationCoordinates W).norm_map v)
  refine ⟨B, ?_, ?_⟩
  · intro i u
    let κ := |τ| * (‖w.quadratic i‖ + ‖w.linear i‖) + |τ * r| * ‖u‖
    have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
    refine ⟨y i, κ, hy i, ⟨⟨w.quadratic i, w.quadratic_graph i, ?_⟩,
      ⟨w.linear i, w.linear_graph i, ?_⟩, ?_⟩, ?_⟩
    · dsimp only [κ]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
        (abs_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
    · dsimp only [κ]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
        (abs_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
    · exact le_add_of_nonneg_left (by positivity)
    · have hBi : B i = gaussianFactor * (d * (‖y i‖ + ‖u‖) + 3 * κ) := by
        dsimp only [B, K, Y, V, Q, L, fibreNorms, κ, lp.coeFn_smul, lp.coeFn_add,
          Pi.smul_apply, Pi.add_apply, smul_eq_mul, u]
        rw [x.J.symm.norm_map]
      rw [hBi, Real.norm_of_nonneg (mul_nonneg gaussianFactor_nonneg (by positivity))]
      unfold gaussianFactor
      exact le_of_eq (by ring)
  · have hK : ‖K‖ ≤ |τ| * (‖w.quadratic‖ + ‖w.linear‖) + |τ * r| * ‖v‖ := by
      dsimp only [K]
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (abs_nonneg _),
        Real.norm_of_nonneg (abs_nonneg _), hV]
      apply add_le_add_left
      exact mul_le_mul_of_nonneg_left ((norm_add_le Q L).trans_eq
        (congrArg₂ (· + ·) (fibreNorms_norm _) (fibreNorms_norm _))) (abs_nonneg _)
    dsimp only [B]
    rw [norm_smul, Real.norm_of_nonneg gaussianFactor_nonneg]
    apply mul_le_mul_of_nonneg_left _ gaussianFactor_nonneg
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hd, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    exact add_le_add (mul_le_mul_of_nonneg_left ((norm_add_le Y V).trans_eq
      (congrArg₂ (· + ·) (fibreNorms_norm _) hV)) hd) (mul_le_mul_of_nonneg_left hK (by norm_num))


/-- The prior field and equipment laws must be identified with reductions
of the same caught vector before their fourth moments can be used. -/
def ReachedReceiptLaws (W : Swap x H l) (v : W.kit.H.E)
    (fieldLaw equipmentLaw : Measure ℝ) : Prop :=
  ∃ (ρ : State x.H) (σ : State W.kit.equipment),
    VectorInput W.kit.split.left.pull v ρ ∧ VectorInput W.kit.split.right.pull v σ ∧
      stateLaw ρ x.D.energy = fieldLaw ∧ stateLaw σ W.kit.A = equipmentLaw

/-- The two Gaussian Wick square readings must be realized by Stone generator
outputs on the exact ordinary occupation fibres of the caught vector. -/
def WickSquareReadings (W : Swap x H l) (A : Shear c) (S : Sectors x.H)
    (b : WhiteBasis) (f : Amp) (v : W.kit.H.E) (q r : ℝ) : Prop :=
  ∃ w : WickColumns W A S b f v, ‖w.quadratic‖ ^ 2 = q ∧ ‖w.linear‖ ^ 2 = r

/-- The conditional consumer on the two selected dates. The comparison
laws and Wick square readings are supplied for this precise catch and swap,
including the realization of the prior laws and of the Wick generators. -/
theorem common_exchange_on_caught_launch {w : Field x} {f : Factors x} {J₀ : ℝ}
    (B : Canonical.BH.System w f J₀ F) (A : Shear c) (S : Sectors x.H)
    (b : WhiteBasis) (hx : x.θ.boundary = A.boundary S b)
    {θ : ℝ} (hθ : 0 < θ) (j : ℕ) {O : Hilbert} (D : Resolution 1 0)
    (J : O.E ≃ₗᵢ[ℂ] Osc (1 + 0)) (ht : Total (ket one_pos D J)) :
    ∃ C ≥ (0 : ℝ), ∃ P > (0 : ℝ), ∃ Q ≥ (0 : ℝ),
      ∀ {s : Span F} {R T a₁ a₂ : ℝ} {l : Catch s R T a₁ a₂} (W : Swap x B.H l)
        (hR : 0 < R), 1 ≤ R → (4 / θ) ^ 5 ≤ R →
        (1 / 2 : ℝ) ≤ ReceiptPrecursorCompactPair.rawPairing c B.H hθ hR →
        ∀ hp : ReceiptPrecursorCompactPair.rawPairing c B.H hθ hR ≠ 0,
        let A₀ := physicalPlane A S b hx w (ReceiptPrecursorCompactPair.canonical_shift c B.H hθ hR hp)
        ∃ U : Unitary x.H x.H,
          unitaryOp U ∈ supportedLabels x (Metric.closedBall (0 : Space3) (θ * R * c.length / 2)) ∧
          Function.Involutive U ∧
          (∀ i v, U ((A₀.columns D J ht).V i v) =
            ReceiptPrecursorSwapComparison.exchangeSign (-1) i •
              (A₀.columns D J ht).V (ReceiptPrecursorCompactPair.exchange i) v) ∧
          ∀ (physical pulse : Bool) {M N : ℝ},
            0 ≤ M → 0 ≤ N → CarrierPowerTwo x M N →
            let v := W.finish physical (Canonical.BH.actual B.pair w pulse R (T * R ^ 3))
            let f := compactPositionAmp c B.H hθ hR
            ∀ (fieldLaw equipmentLaw : Measure ℝ) {D₄ E₄ q₀ r₀ : ℝ},
              (T = 100 ∨ T = 120) →
              ((T = 100 ∨ T = 120) → ReachedReceiptLaws W v fieldLaw equipmentLaw) →
              Integrable (fun e : ℝ => (1 + e) ^ (4 : ℕ)) fieldLaw →
              Integrable (fun e : ℝ => (1 + e) ^ (4 : ℕ)) equipmentLaw →
              (∫ e, (1 + e) ^ (4 : ℕ) ∂fieldLaw) ≤ D₄ →
              (∫ e, (1 + e) ^ (4 : ℕ) ∂equipmentLaw) ≤ E₄ →
              ((T = 100 ∨ T = 120) → WickSquareReadings W A S b f v q₀ r₀) →
              let τ := (-1 : ℝ) / c.hbar
              let g := Real.sqrt (8 * (D₄ + E₄))
              let K := gaussianFactor * (C / R ^ j * (M * g + 1) +
                3 * (|τ| * (Real.sqrt q₀ + Real.sqrt r₀) + |τ * (A.form (shift f)).r|))
              let a := ReceiptPrecursorAxis.datedAxis c B.H hR
              let ha := ReceiptPrecursorAxis.axis_valid B.H (ReceiptPrecursorAxis.lowerEdge_pos c hR)
              let hn := ReceiptPrecursorAxis.axis_unit B.H (ReceiptPrecursorAxis.lowerEdge_pos c hR)
              let v₁ := W.kit.split.left.pull (unitaryOp U) v
              let v₂ := W.kit.split.left.pull (unitaryOp (ReceiptPrecursor.fieldPrecursor x a ha hn)) v
              ∃ y₁ y₂, Graph (ReceiptFreeCharge.ofSwap W).total.operator v₁ y₁ ∧
                Graph (ReceiptFreeCharge.ofSwap W).total.operator v₂ y₂ ∧
                ‖y₁ - y₂‖ ^ 2 ≤
                  K * (2 * (2 + Q * M * N) * R ^ 14 + 2 * (P * M * N + 1) * R ^ 4) * g := by
  obtain ⟨C, hC, P, hP, Q, hQ, hCommon⟩ :=
    ReceiptPrecursorCommonRate.common_receipt_exchange_rate w A S b hx B.H hθ j D J ht
  refine ⟨C, hC, P, hP, Q, hQ, ?_⟩
  intro s R T a₁ a₂ l W hR hlarge hmesh hpair hp A₀
  obtain ⟨U, hs, hi, hU, hRate⟩ := hCommon W hR hlarge hmesh hpair hp
  refine ⟨U, hs, hi, hU, ?_⟩
  intro physical pulse M N hM hN hcarry v f fieldLaw equipmentLaw D₄ E₄ q₀ r₀
    hdate hreach hD hE hDb hEb hWick τ g K a ha hn v₁ v₂
  obtain ⟨ρ, σ, hρ, hσ, hρL, hσL⟩ := hreach hdate
  obtain ⟨z, hz, hzN⟩ := input_power_two_of_reduced_fourth W (D := D₄) (P := E₄) hρ hσ
    (by rwa [hρL]) (by rwa [hσL]) (by rwa [hρL]) (by rwa [hσL])
  have hzg : ‖z‖ ≤ g := (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hzN)).mpr hzN
  obtain ⟨y, hy, hyN⟩ := ordinary_fibre_power_one W A S b hx hM hcarry hz
  obtain ⟨cols, hq, hr⟩ := hWick hdate
  have hd : 0 ≤ C / R ^ j := by positivity
  obtain ⟨budget, hcolumns, hbudget⟩ := aggregate_weyl_budget W A S b f hd y hy cols
  have hyB : ‖y‖ ≤ M * g := hyN.trans (mul_le_mul_of_nonneg_left hzg hM)
  have hqB : ‖cols.quadratic‖ = Real.sqrt q₀ := by rw [← hq, Real.sqrt_sq (norm_nonneg _)]
  have hrB : ‖cols.linear‖ = Real.sqrt r₀ := by rw [← hr, Real.sqrt_sq (norm_nonneg _)]
  have hB : ‖budget‖ ≤ K := by
    apply hbudget.trans
    dsimp only [K]
    rw [hρ.1, hqB, hrB, mul_one]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left hyB _) hd) _)
      gaussianFactor_nonneg
  obtain ⟨y₁, y₂, hy₁, hy₂, hyb⟩ := hRate budget hM hN hcarry hz hcolumns
  refine ⟨y₁, y₂, hy₁, hy₂, hyb.trans ?_⟩
  let chargeFactor := 2 * (2 + Q * M * N) * R ^ 14 + 2 * (P * M * N + 1) * R ^ 4
  have hCharge : 0 ≤ chargeFactor := by
    dsimp only [chargeFactor]
    positivity
  calc
    _ = ‖budget‖ * chargeFactor * ‖z‖ := by dsimp only [chargeFactor]; ring
    _ ≤ K * chargeFactor * g :=
      mul_le_mul (mul_le_mul_of_nonneg_right hB hCharge) hzg (norm_nonneg _)
        (mul_nonneg ((norm_nonneg _).trans hB) hCharge)

end QG.Scalar.Binding.ReceiptCaughtBudgets
