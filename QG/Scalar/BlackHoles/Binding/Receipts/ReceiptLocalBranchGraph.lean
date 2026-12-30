import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptNonradialCarrier

/-! The charge graph of the actual compact-minus-dated receipt difference. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Recognition QG.Spectral
open QG.Boson QG.Approximation QG.Oscillator QG.Witness QG.Scalar.Integration QG.Scalar.Fields

namespace QG.Scalar.Binding.ReceiptLocalBranchGraph

open ReceiptPrecursorCompactPair (exchange)
open ReceiptPrecursorSwapComparison (exchangeSign exchange_eq_columnDifference translatedVacuum_apply vacuumProjection)
open ReceiptPrecursorExchangeKernel (atomScale exists_signed_approximation gaussianExchangeMoment
  gaussianExchangeMoment_integrable)
open private gaussianExchangeMoment_nonneg ket_norm from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorExchangeKernel
open private matrixLift matrixLift_error matrixLift_sum oscillatorDifference columnDifference_eq
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorSwapComparison

variable {K : Hilbert}

/-- Apply a bounded operator to the Weyl difference before the common
Gaussian integration. The operator can be a cut of an unbounded graph. -/
private theorem observed_translated_difference (A C : PlaneAction K (1 + 0))
    (L : Op K) (s t : PhaseSpace (1 + 0)) (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (v : K.E) (m : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z, ‖L (A.W z v - C.W z v)‖ ≤ M * (1 + ‖z‖)^m) :
    ‖L (A.W s (vacuumProjection A (A.W t v)) - C.W s (vacuumProjection C (C.W t v)))‖ ≤
      ‖(gVolume 1 (1 + 0))⁻¹‖ * (M * 3^m * gaussianExchangeMoment m) := by
  let a (z : PhaseSpace (1 + 0)) :=
    (weightG 1 z : ℂ) * phase 1 ⟪quarter z, t⟫_ℝ * phase 1 ⟪quarter s, z + t⟫_ℝ
  have ha (z : PhaseSpace (1 + 0)) : ‖a z‖ = weightG 1 z := by
    simp [a, phase_temp, Complex.norm_exp, Complex.mul_re, (weightG_pos 1 z).le]
  have hac : Continuous a := by
    unfold a
    simp_rw [phase_temp]
    have hgauss := weightG_continuous (n := 1 + 0) 1
    let T : PhaseSpace (1 + 0) →L[ℝ] PhaseSpace (1 + 0) :=
      (quarter : PhaseSpace (1 + 0) →ₗ[ℝ] PhaseSpace (1 + 0)).mkContinuous 1 (fun z => by simp)
    have hquarter : Continuous (quarter : PhaseSpace (1 + 0) →ₗ[ℝ] PhaseSpace (1 + 0)) := T.continuous
    fun_prop
  have hi (P : PlaneAction K (1 + 0)) : Integrable (fun z => a z • P.W (s + (z + t)) v) := by
    apply ((weightG_int (n := 1 + 0) one_pos).mul_const ‖v‖).mono'
      (hac.smul ((P.cont v).comp (by fun_prop))).aestronglyMeasurable
    exact ae_of_all _ fun z => by
      change ‖a z • P.W (s + (z + t)) v‖ ≤ weightG 1 z * ‖v‖
      rw [norm_smul, (P.W _).norm_map, ha]
  rw [translatedVacuum_apply, translatedVacuum_apply]
  change ‖L ((gVolume 1 (1 + 0))⁻¹ • (∫ z, a z • A.W (s + (z + t)) v) -
    (gVolume 1 (1 + 0))⁻¹ • (∫ z, a z • C.W (s + (z + t)) v))‖ ≤ _
  rw [← smul_sub, map_smul, norm_smul, ← integral_sub (hi A) (hi C)]
  have hcont := L.integral_comp_comm ((hi A).sub (hi C))
  simp only [Pi.sub_apply] at hcont
  rw [← hcont]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [gaussianExchangeMoment, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((gaussianExchangeMoment_integrable m).const_mul (M * 3^m))
  apply ae_of_all
  intro z
  change ‖L (a z • A.W (s + (z + t)) v - a z • C.W (s + (z + t)) v)‖ ≤ _
  rw [← smul_sub, map_smul, norm_smul, ha]
  have hz : 1 + ‖s + (z + t)‖ ≤ 3 * (1 + ‖z‖) := by
    linarith [norm_add_le s (z + t), norm_add_le z t, norm_nonneg z]
  calc
    _ ≤ weightG 1 z * (M * (1 + ‖s + (z + t)‖)^m) :=
      mul_le_mul_of_nonneg_left (h _) (weightG_pos _ _).le
    _ ≤ weightG 1 z * (M * (3 * (1 + ‖z‖))^m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hz _) hM) (weightG_pos _ _).le
    _ = _ := by rw [mul_pow]; ring

/-- A single coefficient converts a local polynomial Weyl difference
budget into the corresponding signed-swap difference budget. -/
def exchangeGraphFactor (m : ℕ) : ℝ :=
  (1 + atomScale)^2 * (‖(gVolume 1 (1 + 0))⁻¹‖ * (3 : ℝ)^m * gaussianExchangeMoment m)

private theorem exchangeGraphFactor_nonneg (m : ℕ) : 0 ≤ exchangeGraphFactor m := by
  unfold exchangeGraphFactor
  have := gaussianExchangeMoment_nonneg m
  positivity

/-- The same fixed-radius coherent approximant is used on both planes.
The spectral cut can therefore act on their difference before taking norms. -/
theorem observed_signed_difference {O : Hilbert} (B : Resolution 1 0)
    (J : O.E ≃ₗᵢ[ℂ] Osc (1 + 0)) (ht : Total (ket one_pos B J))
    (A C : PlaneAction K (1 + 0)) (U V : Unitary K K)
    (hU : ∀ i v, U ((A.columns B J ht).V i v) = exchangeSign (-1) i • (A.columns B J ht).V (exchange i) v)
    (hV : ∀ i v, V ((C.columns B J ht).V i v) = exchangeSign (-1) i • (C.columns B J ht).V (exchange i) v)
    (L : Op K) (v : K.E) (m : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z, ‖L (A.W z v - C.W z v)‖ ≤ M * (1 + ‖z‖)^m) :
    ‖L (U v - V v)‖ ≤ exchangeGraphFactor m * M := by
  let d := oscillatorDifference J (-1)
  let F := fun P : PlaneAction K (1 + 0) => matrixLift B J ht P
  let N := 1 + atomScale
  let G := ‖(gVolume 1 (1 + 0))⁻¹‖ * (M * 3^m * gaussianExchangeMoment m)
  have hN : 0 ≤ N := by dsimp only [N, atomScale]; positivity
  have hU' : U v = v - F A d d v := by
    have h := DFunLike.congr_fun (exchange_eq_columnDifference _ _ (Or.inr rfl) hU) v
    rw [columnDifference_eq B J ht A (-1)] at h
    exact h
  have hV' : V v = v - F C d d v := by
    have h := DFunLike.congr_fun (exchange_eq_columnDifference _ _ (Or.inr rfl) hV) v
    rw [columnDifference_eq B J ht C (-1)] at h
    exact h
  let T : Set K.E := {w | ‖L w‖ ≤ exchangeGraphFactor m * M}
  have hclosed : IsClosed T := isClosed_le L.continuous.norm continuous_const
  have hc : F A d d v - F C d d v ∈ closure T := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let D := 2 * (‖d‖ + N) * ‖v‖
    have hD : 0 ≤ D := by dsimp only [D]; positivity
    let δ := ε / (D + 1)
    obtain ⟨ι, hι, a, z, hz, ha, hd⟩ :=
      exists_signed_approximation B J (show 0 < δ from div_pos hε (by positivity))
    let := hι
    let q := ∑ i, a i • ket one_pos B J (z i)
    have hq : ‖q‖ ≤ N := (norm_sum_le _ _).trans (by
      simp only [norm_smul, ket_norm, mul_one, ha, N, le_refl])
    have hd' : ‖d - q‖ < δ := by simpa [d, oscillatorDifference, q] using hd
    refine ⟨F A q q v - F C q q v, ?_, ?_⟩
    · change ‖L (F A q q v - F C q q v)‖ ≤ exchangeGraphFactor m * M
      dsimp only [F, q]
      rw [matrixLift_sum B J ht A Finset.univ a z v, matrixLift_sum B J ht C Finset.univ a z v]
      simp only [← Finset.sum_sub_distrib, ← smul_sub, map_sum, map_smul]
      calc
        _ ≤ ∑ i, ∑ j, (‖a i‖ * ‖a j‖) * G := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_smul, norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_left
            (observed_translated_difference A C L _ _ (hz i) (by simpa only [norm_neg] using hz j)
              v m hM h) (by positivity)
        _ = exchangeGraphFactor m * M := by
          simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ha]
          dsimp only [G, N, exchangeGraphFactor]
          ring
    · rw [dist_eq_norm, sub_sub_sub_comm]
      have hA := matrixLift_error B J ht A d q v
      have hC := matrixLift_error B J ht C d q v
      calc
        _ ≤ 2 * (‖d‖ + ‖q‖) * ‖d - q‖ * ‖v‖ := by
          exact (norm_sub_le _ _).trans ((add_le_add hA hC).trans_eq (by ring))
        _ ≤ D * δ := by
          calc
            _ ≤ 2 * (‖d‖ + N) * δ * ‖v‖ := by gcongr
            _ = _ := by dsimp only [D]; ring
        _ < ε := by
          dsimp only [δ]
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
          nlinarith only [hε]
  rw [hclosed.closure_eq] at hc
  rw [hU', hV', sub_sub_sub_cancel_left, map_sub, norm_sub_rev, ← map_sub]
  exact hc

/-- The graph test is on the paired Weyl vectors in the chosen coordinates.
Using the same observable for both phases preserves their cancellation. -/
theorem signed_difference_graph {O : Hilbert} (B : Resolution 1 0)
    (J : O.E ≃ₗᵢ[ℂ] Osc (1 + 0)) (ht : Total (ket one_pos B J))
    (A C : PlaneAction K (1 + 0)) (U V Q : Unitary K K)
    (hU : ∀ i v, U ((A.columns B J ht).V i v) = exchangeSign (-1) i • (A.columns B J ht).V (exchange i) v)
    (hV : ∀ i v, V ((C.columns B J ht).V i v) = exchangeSign (-1) i • (C.columns B J ht).V (exchange i) v)
    (E : Spectrum K) (p : ℝ) (v : K.E) (m : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t, E.graphBound p (Q (A.W t v - C.W t v)) (M * (1 + ‖t‖)^m)) :
    E.graphBound p (Q (U v - V v)) (exchangeGraphFactor m * M) := by
  apply (sharpCutBound E (powerMeas p) _ _).mpr
  intro n
  let L : Op K := (E.bounded (cut (powerSymbol p) n)).comp (unitaryOp Q)
  exact observed_signed_difference B J ht A C U V hU hV L v m hM
    (fun t => (sharpCutBound E (powerMeas p) _ _).mp (h t) n)

section Receipt

open ReceiptPrecursorAxis (datedAxis axis_valid axis_unit lowerEdge_pos)
open ReceiptPrecursorCarrierChart (datedOrdinaryAction carrierPrecursor_signed)
open ReceiptPrecursorChargeRate (occupationCoordinates)
open ReceiptNonradialCarrier (receipt_difference_power_two_iff_fibres)
open private lp_norm_bound total_graph_fibres left_coordinates from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorChargeRate
open private jointEnergy attach_measurable cut_fst swapBasis stateLaw_of_cut
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFreeCharge
open private pure_law from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptCaughtBudgets
open SpectralBlockSum (blockSpectrum_graph)

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a₁ a₂ : ℝ} {l : Catch s R T a₁ a₂} {H : Harmonics}

/-- The ordinary spectral chart with the equipment price at this exact
occupation. The field variable still has the true energy spectral law. -/
def spectralFibre (_W : Swap x H l) (i : Fin l.count → ℕ) : Spectrum x.H :=
  (marginal x.F.energy (measurable_id.add_const (c.mass * l.charge i))).spectral

/-- Transport the second-order graph only on the actual branch difference.
The common equipment price remains inside each fibre graph. -/
theorem transport_receipt_difference (W : Swap x H l) (U V : Unitary x.H x.H)
    (v : W.kit.H.E) (budget : lp (fun _ : Fin l.count → ℕ => ℝ) 2)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, let u := occupationCoordinates W v i
      (spectralFibre W i).graphBound 2 (x.energyMap (U u - V u)) (M * ‖budget i‖)) :
    (ReceiptFreeCharge.ofSwap W).total.graphBound 2
      (W.kit.split.left.pull (unitaryOp U) v - W.kit.split.left.pull (unitaryOp V) v)
      (M * ‖budget‖) := by
  apply (receipt_difference_power_two_iff_fibres W U V v _).mpr
  have hOut (i : Fin l.count → ℕ) :
      ∃ y, Graph (x.D.energy.mult (fun e => powerSymbol 2 (e + c.mass * l.charge i)))
        (U (occupationCoordinates W v i) - V (occupationCoordinates W v i)) y ∧
        ‖y‖ ≤ M * ‖budget i‖ := by
    obtain ⟨z, hz, hzb⟩ := h i
    let q := fun e : ℝ => e + c.mass * l.charge i
    have hq : Measurable q := measurable_id.add_const _
    let u := occupationCoordinates W v i
    have hz' : Graph (x.F.energy.mult (powerSymbol 2 ∘ q)) (x.energyMap (U u - V u)) z :=
      (marginalGraph x.F.energy hq (powerMeas 2) _ _).mp hz
    refine ⟨x.energyMap.symm z, ?_, by simpa only [x.energyMap.symm.norm_map] using hzb⟩
    apply (transportGraph (BindingTrueGraph.energyTransport x) ((powerMeas 2).comp hq) _ _).mpr
    simpa only [x.energyMap.apply_symm_apply] using hz'
  choose y hy hyb using hOut
  let Y : lp (fun _ : Fin l.count → ℕ => x.H.E) 2 :=
    ⟨y, ((lp.memℓp budget).norm.const_smul M).mono hyb⟩
  refine ⟨Y, hy, ?_⟩
  rw [← Real.norm_of_nonneg hM, ← norm_smul]
  apply lp.norm_mono (by norm_num)
  intro i
  simpa only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM] using hyb i

/-- On the actual caught input, a cancellation-preserving bound for the
transported compact-minus-dated Weyl vectors supplies the shifted order-two
difference graph for the same two signed exchanges. -/
theorem receipt_difference_graph_of_weyl (W : Swap x H l) (hR : 0 < R) {O : Hilbert}
    (D : Resolution 1 0) (J : O.E ≃ₗᵢ[ℂ] Osc (1 + 0)) (ht : Total (ket one_pos D J))
    (A : PlaneAction x.H (1 + 0)) (U : Unitary x.H x.H)
    (hU : ∀ i v, U ((A.columns D J ht).V i v) = exchangeSign (-1) i • (A.columns D J ht).V (exchange i) v)
    (v : W.kit.H.E) (m : ℕ) (budget : lp (fun _ : Fin l.count → ℕ => ℝ) 2)
    (h : ∀ i t, let u := occupationCoordinates W v i
      (spectralFibre W i).graphBound 2
        (x.energyMap (A.W t u - (datedOrdinaryAction x H hR).W t u))
        (‖budget i‖ * (1 + ‖t‖)^m)) :
    let a := datedAxis c H hR
    let ha := axis_valid H (lowerEdge_pos c hR)
    let hn := axis_unit H (lowerEdge_pos c hR)
    let V := ReceiptPrecursor.fieldPrecursor x a ha hn
    (ReceiptFreeCharge.ofSwap W).total.graphBound 2
      (W.kit.split.left.pull (unitaryOp U) v - W.kit.split.left.pull (unitaryOp V) v)
      (exchangeGraphFactor m * ‖budget‖) := by
  intro a ha hn V
  let C := datedOrdinaryAction x H hR
  have hV i w : V ((C.columns D J ht).V i w) =
      exchangeSign (-1) i • (C.columns D J ht).V (exchange i) w :=
    carrierPrecursor_signed x.F a ha hn x.J.symm D J ht i w
  apply transport_receipt_difference W U V v budget (exchangeGraphFactor_nonneg m)
  intro i u
  exact signed_difference_graph D J ht A C U V x.energyMap hU hV
    (spectralFibre W i) 2 u m (norm_nonneg _) (h i)

/-- Alternatively, take the ordinary graph of the paired Weyl vectors.
The return estimate is evaluated once on each completed swap difference,
rather than on the intermediate Weyl orbit or on two separate endpoints. -/
theorem receipt_difference_graph_of_ordinary_weyl_return (W : Swap x H l) (hR : 0 < R)
    {O : Hilbert} (D : Resolution 1 0) (J : O.E ≃ₗᵢ[ℂ] Osc (1 + 0))
    (ht : Total (ket one_pos D J)) (A : PlaneAction x.H (1 + 0)) (U : Unitary x.H x.H)
    (hU : ∀ i v, U ((A.columns D J ht).V i v) = exchangeSign (-1) i • (A.columns D J ht).V (exchange i) v)
    (v : W.kit.H.E) (m : ℕ) (budget : lp (fun _ : Fin l.count → ℕ => ℝ) 2)
    (h : ∀ i t, let u := occupationCoordinates W v i
      (spectralFibre W i).graphBound 2
        (x.J.symm (A.W t u - (datedOrdinaryAction x H hR).W t u))
        (‖budget i‖ * (1 + ‖t‖)^m)) :
    let a := datedAxis c H hR
    let ha := axis_valid H (lowerEdge_pos c hR)
    let hn := axis_unit H (lowerEdge_pos c hR)
    let V := ReceiptPrecursor.fieldPrecursor x a ha hn
    ∀ {N : ℝ}, 0 ≤ N →
      (∀ i w, let u := occupationCoordinates W v i
        Graph ((spectralFibre W i).power 2) (x.J.symm (U u - V u)) w →
        (spectralFibre W i).graphBound 2 (x.energyMap (U u - V u)) (N * ‖w‖)) →
      (ReceiptFreeCharge.ofSwap W).total.graphBound 2
        (W.kit.split.left.pull (unitaryOp U) v - W.kit.split.left.pull (unitaryOp V) v)
        (N * exchangeGraphFactor m * ‖budget‖) := by
  intro a ha hn V N hN hreturn
  let C := datedOrdinaryAction x H hR
  have hV i w : V ((C.columns D J ht).V i w) =
      exchangeSign (-1) i • (C.columns D J ht).V (exchange i) w :=
    carrierPrecursor_signed x.F a ha hn x.J.symm D J ht i w
  apply transport_receipt_difference W U V v budget (mul_nonneg hN (exchangeGraphFactor_nonneg m))
  intro i u
  obtain ⟨z, hz, hzb⟩ := signed_difference_graph D J ht A C U V x.J.symm hU hV
    (spectralFibre W i) 2 u m (norm_nonneg _) (h i)
  obtain ⟨w, hw, hwb⟩ := hreturn i z hz
  exact ⟨w, hw, (hwb.trans (mul_le_mul_of_nonneg_left hzb hN)).trans_eq (by rw [mul_assoc])⟩

/-- The full field marginal of the caught vector. This excludes the
equipment price from the higher input order required by the inverse map. -/
private def fieldMarginal (W : Swap x H l) : Spectrum W.kit.H :=
  (marginal (jointEnergy W.kit.split (swapBasis W) x.D.energy
    (fun i => c.mass * l.charge i)) measurable_fst).spectral

private theorem fieldMarginal_fibres (W : Swap x H l) (p : ℝ) (v z : W.kit.H.E) :
    Graph ((fieldMarginal W).power p) v z ↔
      ∀ i, Graph (x.D.energy.power p) (occupationCoordinates W v i) (occupationCoordinates W z i) := by
  let f : ℝ × ℝ → ℂ := powerSymbol p ∘ Prod.fst
  have hf : Measurable f := (powerMeas p).comp measurable_fst
  exact (marginalGraph _ measurable_fst (powerMeas p) v z).trans
    ((blockSpectrum_graph (occupationCoordinates W) _ hf v z).trans
      (forall_congr' fun i => marginalGraph x.D.energy
        (attach_measurable (c.mass * l.charge i)) hf _ _))

private theorem fieldMarginal_law (W : Swap x H l) {v : W.kit.H.E} {ρ : State x.H}
    (hρ : VectorInput W.kit.split.left.pull v ρ) :
    (fieldMarginal W).law v = stateLaw ρ x.D.energy := by
  have hρ' : Reduced W.kit.split.left.pull (Density.pure v hρ.1) ρ :=
    fun A => by rw [pureRead, hρ.2]; rfl
  rw [← stateLaw_of_cut hρ' (cut_fst W.kit.split (swapBasis W) x.D.energy
    (fun i => c.mass * l.charge i)), pure_law]
  rfl

/-- Uniform capped tests on the actual reduced field, for the cuts of
its power symbol, are equivalent to the uncapped column bound. -/
theorem caught_field_power_iff_capped (W : Swap x H l) (p : ℝ)
    {v : W.kit.H.E} {ρ : State x.H} (hρ : VectorInput W.kit.split.left.pull v ρ)
    {B : ℝ} (hB : 0 ≤ B) :
    (∃ y : lp (fun _ : Fin l.count → ℕ => x.H.E) 2,
      (∀ i, Graph (x.D.energy.power p) (occupationCoordinates W v i) (y i)) ∧ ‖y‖ ≤ B) ↔
    ∀ n : ℕ, (∫ e, ‖cut (powerSymbol p) n e‖ ^ 2 ∂stateLaw ρ x.D.energy) ≤ B^2 := by
  let D := fieldMarginal W
  let A := occupationCoordinates W
  have hc : (∃ y : lp (fun _ : Fin l.count → ℕ => x.H.E) 2,
      (∀ i, Graph (x.D.energy.power p) (occupationCoordinates W v i) (y i)) ∧ ‖y‖ ≤ B) ↔
      D.graphBound p v B := by
    constructor
    · rintro ⟨y, hy, hyb⟩
      refine ⟨A.symm y, (fieldMarginal_fibres W p v _).mpr ?_, by simpa only [A.symm.norm_map] using hyb⟩
      intro i
      change Graph _ (A v i) (A (A.symm y) i)
      rw [A.apply_symm_apply]
      exact hy i
    · rintro ⟨y, hy, hyb⟩
      exact ⟨A y, (fieldMarginal_fibres W p v y).mp hy, by simpa only [A.norm_map] using hyb⟩
  rw [hc]
  change (∃ y, Graph (D.mult (powerSymbol p)) v y ∧ ‖y‖ ≤ B) ↔ _
  rw [sharpCutBound D (powerMeas p) v B]
  apply forall_congr'
  intro n
  have hn := graphNorm D (cutBB (powerMeas p) n).1
    (graphBounded D (cutBB (powerMeas p) n) v)
  rw [fieldMarginal_law W hρ] at hn
  rw [← hn]
  exact (sq_le_sq₀ (norm_nonneg _) hB).symm

/-- A moment of the actual reduced field at exponent 2p is exactly
the squared norm of its p-order graph column on all caught occupations. -/
theorem caught_field_power_iff_moment (W : Swap x H l) (p : ℝ)
    {v : W.kit.H.E} {ρ : State x.H} (hρ : VectorInput W.kit.split.left.pull v ρ) {B : ℝ}
    (hB : 0 ≤ B) :
    (∃ y : lp (fun _ : Fin l.count → ℕ => x.H.E) 2,
      (∀ i, Graph (x.D.energy.power p) (occupationCoordinates W v i) (y i)) ∧ ‖y‖ ≤ B) ↔
    Integrable (fun e => (1 + e) ^ (2 * p)) (stateLaw ρ x.D.energy) ∧
      (∫ e, (1 + e) ^ (2 * p) ∂stateLaw ρ x.D.energy) ≤ B^2 := by
  let D := fieldMarginal W
  have hcut {S : Set ℝ} (hS : MeasurableSet S) : D.P S = W.kit.split.left.pull (x.D.energy.P S) :=
    cut_fst W.kit.split (swapBasis W) x.D.energy (fun i => c.mass * l.charge i) hS
  have hD : D.nonnegative := by
    change D.P (Iio 0) = 0
    rw [hcut measurableSet_Iio, x.D.positive, map_zero]
  have hLaw : D.law v = stateLaw ρ x.D.energy := fieldMarginal_law W hρ
  let A := occupationCoordinates W
  constructor
  · rintro ⟨y, hy, hyb⟩
    have hz : Graph (D.power p) v (A.symm y) := by
      apply (fieldMarginal_fibres W p v _).mpr
      intro i
      change Graph _ (A v i) (A (A.symm y) i)
      rw [A.apply_symm_apply]
      exact hy i
    have hMem := (powerMoment hD p v).mp hz.choose
    have hn := powerNorm hD hz
    rw [hLaw] at hn hMem
    exact ⟨hMem, hn ▸ pow_le_pow_left₀ (norm_nonneg _) (by simpa only [A.symm.norm_map] using hyb) 2⟩
  · intro h
    rw [← hLaw] at h
    obtain ⟨z, hz⟩ := graphExists.mp ((powerMoment hD p v).mpr h.1)
    refine ⟨A z, (fieldMarginal_fibres W p v z).mp hz, ?_⟩
    rw [A.norm_map]
    exact (sq_le_sq₀ (norm_nonneg _) hB).mp ((powerNorm hD hz).trans_le h.2)

/-- Convert the actual caught physical field moment of order 20/3 into
its ordinary second-order occupation column using exactly one routed
inverse transfer. Equipment needs no moment at order 20/3 here. -/
theorem finalCut_caught_ordinary_two_of_field_moment {P : WeightedAxes} {k : ℕ → ℕ}
    (F₀ : FactorFamily (elementaryBoundary c)) (p : CutPlan F₀.finalLaws P k)
    (o : OperatingData completedHilbert)
    (D : LateInverseRouting (elementaryBoundary c).boundary.fock.energy F₀.binding.map.symm
      F₀.clockRotation.map F₀.occupied.map.symm F₀.emission.map.symm)
    (principal : PowerOrderOn (elementaryBoundary c).boundary.fock.energy (principalInverse F₀)
      Set.univ (lateInverseOrder 2) (lateInverseOrder 2)) :
    let x₀ := finalCut F₀ p o
    ∃ M ≥ (0 : ℝ), ∀ (W : Swap x₀ H l) {v : W.kit.H.E} {ρ : State x₀.H},
      VectorInput W.kit.split.left.pull v ρ → ∀ {B : ℝ}, 0 ≤ B →
      Integrable (fun e => (1 + e) ^ (20/3 : ℝ)) (stateLaw ρ x₀.D.energy) →
      (∫ e, (1 + e) ^ (20/3 : ℝ) ∂stateLaw ρ x₀.D.energy) ≤ B^2 →
      ∃ z : lp (fun _ : Fin l.count → ℕ => x₀.H.E) 2,
        (∀ i, Graph (x₀.F.energy.power 2) (x₀.J.symm (occupationCoordinates W v i)) (z i)) ∧
        ‖z‖ ≤ M * B := by
  obtain ⟨M, hM, h⟩ := finalCut_inverse_power_of_routes F₀ p o (by norm_num : (0 : ℝ) ≤ 2) D principal
  refine ⟨M, hM, ?_⟩
  intro W v ρ hρ B hB hInt hMoment
  have hp : 2 * lateInverseOrder 2 = (20/3 : ℝ) := by norm_num [lateInverseOrder]
  obtain ⟨y, hy, hyb⟩ := (caught_field_power_iff_moment W (lateInverseOrder 2) hρ hB).mpr
    (by rw [hp]; exact ⟨hInt, hMoment⟩)
  choose z hz hzb using fun i => h _ (y i) (hy i)
  let Z : lp (fun _ : Fin l.count → ℕ => completedHilbert.E) 2 :=
    ⟨z, ((lp.memℓp y).norm.const_smul M).mono hzb⟩
  exact ⟨Z, hz, (lp_norm_bound hM hzb).trans (mul_le_mul_of_nonneg_left hyb hM)⟩


open private swap_price_nonnegative from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFreeCharge
open private midpoint from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorChargeRate

private theorem receipt_operator_fibres (W : Swap x H l) (v z : W.kit.H.E) :
    Graph (ReceiptFreeCharge.ofSwap W).total.operator v z ↔
      ∀ i, Graph (x.D.energy.mult (fun e => ((e + c.mass * l.charge i : ℝ) : ℂ)))
        (occupationCoordinates W v i) (occupationCoordinates W z i) := by
  let f : ℝ × ℝ → ℂ := freq ∘ (Prod.fst + Prod.snd)
  have hf : Measurable f := freqMeas.comp (measurable_fst.add measurable_snd)
  exact (marginalGraph _ (measurable_fst.add measurable_snd) freqMeas v z).trans
    ((blockSpectrum_graph (occupationCoordinates W) _ hf v z).trans
      (forall_congr' fun i => marginalGraph x.D.energy
        (attach_measurable (c.mass * l.charge i)) hf _ _))

/-- A square-summable physical first-order field column on one branch
gives its total first graph. Its equipment price is paid by the caught
input graph and field unitarity. -/
theorem receipt_first_graph_of_field_columns (W : Swap x H l) (U : Unitary x.H x.H)
    {v z : W.kit.H.E} (hz : Graph ((ReceiptFreeCharge.ofSwap W).total.power 2) v z)
    (y : lp (fun _ : Fin l.count → ℕ => x.H.E) 2)
    (hy : ∀ i, Graph x.D.energy.operator (U (occupationCoordinates W v i)) (y i)) :
    ∃ w, Graph (ReceiptFreeCharge.ofSwap W).total.operator
      (W.kit.split.left.pull (unitaryOp U) v) w := by
  let A := occupationCoordinates W
  let p (i : Fin l.count → ℕ) := c.mass * l.charge i
  let priced (i : Fin l.count → ℕ) := (p i : ℂ) • U (A v i)
  have hpriced (i : Fin l.count → ℕ) : ‖priced i‖ ≤ ‖A z i‖ := by
    let f : ℝ → ℂ := fun e => powerSymbol 2 (e + p i)
    let g : ℝ → ℂ := fun _ => p i
    have hg : Measurable g := measurable_const
    have hf : Measurable f := (powerMeas 2).comp (measurable_id.add_const _)
    have hG : Graph (x.D.energy.mult f) (A v i) (A z i) :=
      (total_graph_fibres W.kit.split (swapBasis W) x.D.energy p v z).mp hz i
    have hP : 0 ≤ p i := swap_price_nonnegative W i
    have hdom : ∀ᵐ e ∂x.D.energy.law (A v i), ‖g e‖ ≤ 1 * ‖f e‖ :=
      (positiveAE x.D.positive (A v i)).mono fun e he => by
        simp only [g, f, powerSymbol, Real.rpow_two, Complex.norm_real,
          Real.norm_of_nonneg hP, Real.norm_of_nonneg (sq_nonneg _), one_mul]
        nlinarith only [he, hP, sq_nonneg (e + p i)]
    obtain ⟨b, hb, hbb⟩ := graphOfDomination hg hf hG zero_le_one hdom
    rw [graphUnique hb (graphConst _ _ (p i : ℂ)), one_mul] at hbb
    change ‖(p i : ℂ) • U (A v i)‖ ≤ _
    rw [← map_smul, U.norm_map]
    exact hbb
  let P : lp (fun _ : Fin l.count → ℕ => x.H.E) 2 :=
    ⟨priced, (lp.memℓp (A z)).mono' hpriced⟩
  let uv := W.kit.split.left.pull (unitaryOp U) v
  refine ⟨A.symm (y + P), (receipt_operator_fibres W uv (A.symm (y + P))).mpr ?_⟩
  intro i
  have hcoord : A uv i = U (A v i) :=
    left_coordinates W.kit.split (swapBasis W) (unitaryOp U) v i
  change Graph (x.D.energy.mult (fun e => ((e + p i : ℝ) : ℂ))) (A uv i) (A (A.symm (y + P)) i)
  rw [A.apply_symm_apply, lp.coeFn_add, Pi.add_apply, hcoord]
  change Graph (x.D.energy.mult (fun e => ((e + p i : ℝ) : ℂ))) (U (A v i)) (y i + priced i)
  simpa only [priced, Complex.coe_smul] using (shiftGraph x.D.energy (p i) (U (A v i)) (y i)).mpr (hy i)

/-- Once the caught ordinary second graph is available, the installed
dated precursor gives its ordinary endpoint at second order. Returning
only these columns to first physical order is sufficient for the anchor. -/
theorem dated_first_graph_of_reached_return (W : Swap x H l) (hR : 0 < R) (hlarge : 1 ≤ R)
    {v z : W.kit.H.E} (hz : Graph ((ReceiptFreeCharge.ofSwap W).total.power 2) v z)
    (y : lp (fun _ : Fin l.count → ℕ => x.H.E) 2)
    (hy : ∀ i, Graph (x.F.energy.power 2) (x.J.symm (occupationCoordinates W v i)) (y i)) :
    let a := datedAxis c H hR
    let ha := axis_valid H (lowerEdge_pos c hR)
    let hn := axis_unit H (lowerEdge_pos c hR)
    let V := ReceiptPrecursor.fieldPrecursor x a ha hn
    ∀ {N : ℝ}, 0 ≤ N →
      (∀ i w, Graph (x.F.energy.power 2)
        (ReceiptPrecursor.precursor x.F a ha hn (x.J.symm (occupationCoordinates W v i))) w →
        x.D.energy.graphBound 1 (V (occupationCoordinates W v i)) (N * ‖w‖)) →
      ∃ w, Graph (ReceiptFreeCharge.ofSwap W).total.operator
        (W.kit.split.left.pull (unitaryOp V) v) w := by
  intro a ha hn V N hN hreturn
  obtain ⟨C, hC, hord⟩ := ReceiptPrecursorChargeRate.dated_fock_power_two c x.F
  let M := N * (C * R^4)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hf (i : Fin l.count → ℕ) :
      ∃ u, Graph x.D.energy.operator (V (occupationCoordinates W v i)) u ∧
        ‖u‖ ≤ (M + 1) * ‖y i‖ := by
    obtain ⟨w, hw, hwb⟩ := hord H R hR hlarge (hy i)
    obtain ⟨u, hu, hub⟩ := hreturn i w hw
    let a₀ := V (occupationCoordinates W v i)
    refine ⟨u - a₀, (powerOne x.D.energy _ _).mp (by rwa [sub_add_cancel]), ?_⟩
    have hyv : ‖a₀‖ ≤ ‖y i‖ := by
      change ‖V (occupationCoordinates W v i)‖ ≤ _
      rw [V.norm_map, ← x.J.symm.norm_map (occupationCoordinates W v i)]
      exact powerExpansive (freeOrbit x.F c.quantum).positive (by norm_num) (hy i)
    have hu' : ‖u‖ ≤ M * ‖y i‖ :=
      (hub.trans (mul_le_mul_of_nonneg_left hwb hN)).trans_eq (by dsimp only [M]; ring)
    exact (norm_sub_le _ _).trans ((add_le_add hu' hyv).trans_eq (by rw [add_mul, one_mul]))
  choose u hu hub using hf
  let U : lp (fun _ : Fin l.count → ℕ => x.H.E) 2 :=
    ⟨u, ((lp.memℓp y).norm.const_smul (M + 1)).mono hub⟩
  exact receipt_first_graph_of_field_columns W V hz U hu

/-- Use the dated branch as the first-order anchor. The graph on the
difference is transported as a pair throughout and yields the compact
first-order anchor required by the common-exchange consumer. -/
theorem receipt_branch_graphs_of_weyl (W : Swap x H l) (hR : 0 < R) {O : Hilbert}
    (D : Resolution 1 0) (J : O.E ≃ₗᵢ[ℂ] Osc (1 + 0)) (ht : Total (ket one_pos D J))
    (A : PlaneAction x.H (1 + 0)) (U : Unitary x.H x.H)
    (hU : ∀ i v, U ((A.columns D J ht).V i v) = exchangeSign (-1) i • (A.columns D J ht).V (exchange i) v)
    (v : W.kit.H.E) (m : ℕ) (budget : lp (fun _ : Fin l.count → ℕ => ℝ) 2)
    (h : ∀ i t, let u := occupationCoordinates W v i
      (spectralFibre W i).graphBound 2
        (x.energyMap (A.W t u - (datedOrdinaryAction x H hR).W t u))
        (‖budget i‖ * (1 + ‖t‖)^m)) :
    let a := datedAxis c H hR
    let ha := axis_valid H (lowerEdge_pos c hR)
    let hn := axis_unit H (lowerEdge_pos c hR)
    let V := ReceiptPrecursor.fieldPrecursor x a ha hn
    let v₁ := W.kit.split.left.pull (unitaryOp U) v
    let v₂ := W.kit.split.left.pull (unitaryOp V) v
    (∃ w, Graph (ReceiptFreeCharge.ofSwap W).total.operator v₂ w) →
    (∃ w, Graph (ReceiptFreeCharge.ofSwap W).total.operator v₁ w) ∧
      (ReceiptFreeCharge.ofSwap W).total.graphBound 2 (v₁ - v₂) (exchangeGraphFactor m * ‖budget‖) := by
  intro a ha hn V v₁ v₂ hd
  let Q := ReceiptFreeCharge.ofSwap W
  have hdiff : Q.total.graphBound 2 (v₁ - v₂) (exchangeGraphFactor m * ‖budget‖) :=
    receipt_difference_graph_of_weyl W hR D J ht A U hU v m budget h
  refine ⟨?_, hdiff⟩
  obtain ⟨z, hz, _⟩ := hdiff
  obtain ⟨u, hu, _⟩ := midpoint Q.nonnegative hz
  have hdif : Graph Q.total.operator (v₁ - v₂) (u - (v₁ - v₂)) :=
    (powerOne Q.total _ _).mp (by rwa [sub_add_cancel])
  obtain ⟨w, hw⟩ := hd
  have hzero : Graph Q.total.operator 0 0 := graphMem.mpr Q.total.operator.graph.zero_mem
  refine ⟨u - (v₁ - v₂) + w, ?_⟩
  simpa only [zero_sub, sub_neg_eq_add, sub_add_cancel] using (graphSub hdif (graphSub hzero hw))

end Receipt

end QG.Scalar.Binding.ReceiptLocalBranchGraph
