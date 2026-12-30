import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryZeroTrace

/-! A lower-debit tail bound for the original normalized stationary trace. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Records
open scoped Classical BigOperators ENNReal Topology

namespace QG.Scalar.Microscopic

open private index_eq_cavity_sum from QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceComparison
open private countableModeIndex wordOnEquiv wordOn_apply cavityFrequency cavityTransmission
  cavityFrequency_pos cavityTransmission_bounds thermalParameter thermalParameter_bounds
  conditional_eq_geometric from QG.Scalar.BlackHoles.Microscopic.Residence.CavityThermalTrace
open private tsum_occupation_product tsum_ofReal_geometric_mul from QG.Scalar.BlackHoles.Microscopic.Residence.CavityDiscard
open private zeroMonopoleFloor stationaryZeroMeanFloor_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryZeroTrace
open private vacuum_acceptable from QG.Scalar.BlackHoles.Microscopic.Residence.ContactProbability
open private spacing_mul_mass from QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceMesh
open private lowOscillator from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLists
open private stationaryBinGrid_bounds stationaryBinGrid_card stationaryBinGrid
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryZeroTrace

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier} (g : Gates F d)

private def debitWeight (m : ℕ) (α : IdleLaw.Word) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(IdleLaw.mass s m * IdleLaw.mass s (index α))))

private theorem debitWeight_le_one (hs : 0 ≤ spacing s) (m : ℕ) (α : IdleLaw.Word) :
    debitWeight (s := s) m α ≤ 1 := by
  rw [debitWeight, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold IdleLaw.mass; positivity)))

/-- Laplace moment of incoming mass times the mass carried by the word,
under the exact normalized contact trace. -/
def stationaryDebitMoment (m : ℕ) : ℝ≥0∞ :=
  ∑' α, debitWeight (s := s) m α * ENNReal.ofReal (transition g m α)

private theorem debitEnergy_eq {I : Finset Bin} {α : IdleLaw.Word} (hα : part α I) (m : ℕ) :
    IdleLaw.mass s m * IdleLaw.mass s (index α) =
      ∑ i : I, (IdleLaw.mass s m * IdleLaw.mass s i.val.2) * α i.val := by
  simp only [IdleLaw.mass]
  rw [index_eq_cavity_sum hα, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

private theorem debitWeight_eq_product {I : Finset Bin} {α : IdleLaw.Word} (hα : part α I) (m : ℕ) :
    debitWeight (s := s) m α = ∏ i : I, ENNReal.ofReal
      (Real.exp (-(IdleLaw.mass s m * IdleLaw.mass s i.val.2)) ^ (α i.val)) := by
  rw [debitWeight, debitEnergy_eq hα, ← Finset.sum_neg_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Real.exp_nat_mul]
  congr 2
  ring

private theorem monopoleMean_ge (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {δ U u : ℝ} (hδ : 0 < δ)
    (hu : u ∈ Ioo (d.rate * IdleLaw.mass s m) (3 * d.rate * IdleLaw.mass s m))
    (i : g.slots.I m) (hi : i.val.1 = monopole)
    (hfreq : IdleLaw.mass s m * cavityFrequency g.slots m i ∈ Icc δ U) :
    stationaryZeroMeanFloor δ U ≤ cavityTransmission g.slots F m i /
      (Real.exp (u * cavityFrequency g.slots m i) - 1) := by
  let E := IdleLaw.mass s m
  let ω := cavityFrequency g.slots m i
  let z := E * ω
  have hω := cavityFrequency_pos g.slots hs m i
  have hr := d.allowed.2.2.2.2.1
  have hE : 0 < E := mul_pos (Nat.cast_pos.mpr hm) hs
  have hu₀ : 0 < u := (mul_pos hr.1 hE).trans hu.1
  have hz : 0 < z := hδ.trans_le hfreq.1
  have hT : zeroMonopoleFloor δ ≤ cavityTransmission g.slots F m i := by
    change zeroMonopoleFloor δ ≤ Γ F i.val.1.type i.val.1.degree z
    rw [hi]
    refine ((show zeroMonopoleFloor δ ≤ zeroMonopoleFloor z from ?_)).trans
      (QG.Scalar.Barriers.gamma_monopole_static F hz)
    unfold zeroMonopoleFloor
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [pow_le_pow_left₀ hδ.le hfreq.1 2]
  have harg : u * ω ≤ 12 * Real.pi * U := calc
    _ ≤ (3 * d.rate * E) * ω := mul_le_mul_of_nonneg_right hu.2.le hω.le
    _ = (3 * d.rate) * z := by dsimp [z]; ring
    _ ≤ _ := mul_le_mul (by linarith only [hr.2]) hfreq.2 hz.le (by positivity)
  have hden : 0 < Real.exp (u * ω) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hu₀ hω))
  have hden' := sub_le_sub_right (Real.exp_le_exp.mpr harg) 1
  exact (div_le_div_of_nonneg_left (by unfold zeroMonopoleFloor; positivity) hden hden').trans
    (div_le_div_of_nonneg_right hT hden.le)

/-- The uniform Laplace exponent per selected transmitting bin. -/
def stationaryDebitRate (δ U : ℝ) : ℝ :=
  Real.log (1 + stationaryZeroMeanFloor δ U * (1 - Real.exp (-δ)))

private theorem debitRate_pos {δ U : ℝ} (hδ : 0 < δ) (hU : 0 < U) : 0 < stationaryDebitRate δ U := by
  have h := mul_pos (stationaryZeroMeanFloor_pos hδ hU)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ)))
  exact Real.log_pos (by linarith only [h])

private theorem conditionalDebitMoment_le (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {δ U u : ℝ} (hδ : 0 < δ) (hU : 0 < U)
    (hu : u ∈ Ioo (d.rate * IdleLaw.mass s m) (3 * d.rate * IdleLaw.mass s m))
    (J : Finset Bin) (hJ : J ⊆ g.slots.I m)
    (hdata : ∀ i ∈ J, i.1 = monopole ∧
      IdleLaw.mass s m * IdleLaw.mass s i.2 ∈ Icc δ U) :
    (∑' α, debitWeight (s := s) m α * ENNReal.ofReal (conditional g m u α)) ≤
      ENNReal.ofReal (Real.exp (-(J.card : ℝ) * stationaryDebitRate δ U)) := by
  let I := g.slots.I m
  let E := IdleLaw.mass s m
  let ω := cavityFrequency g.slots m
  let T := cavityTransmission g.slots F m
  let z (i : I) := E * ω i
  let f (i : I) := Real.exp (-z i)
  let n (i : I) := T i / (Real.exp (u * ω i) - 1)
  let q (i : I) := thermalParameter (ω i) (T i) u
  let κ := stationaryZeroMeanFloor δ U
  let B (i : I) := (1 + n i * (1 - f i))⁻¹
  have hE : 0 < E := mul_pos (Nat.cast_pos.mpr hm) hs
  have hu₀ : 0 < u := (mul_pos d.allowed.2.2.2.2.1.1 hE).trans hu.1
  have hq (i : I) := thermalParameter_bounds (cavityFrequency_pos g.slots hs m i)
    (cavityTransmission_bounds g.slots F hs hm i).1 hu₀
  have hf (i : I) : f i ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hE (cavityFrequency_pos g.slots hs m i)))⟩
  have hn (i : I) : 0 ≤ n i :=
    div_nonneg (cavityTransmission_bounds g.slots F hs hm i).1
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hu₀.le
        (cavityFrequency_pos g.slots hs m i).le)))
  have hBden (i : I) : 1 ≤ 1 + n i * (1 - f i) :=
    le_add_of_nonneg_right (mul_nonneg (hn i) (sub_nonneg.mpr (hf i).2.le))
  have hnorm (i : I) : (1 - q i) / (1 - f i * q i) = B i := by
    have hn₁ : 0 < 1 + n i := by linarith only [hn i]
    have hnum : 1 - n i / (1 + n i) = 1 / (1 + n i) := by field_simp; ring
    have hden : 1 - f i * (n i / (1 + n i)) = (1 + n i * (1 - f i)) / (1 + n i) := by
      field_simp
      ring
    change (1 - n i / (1 + n i)) / (1 - f i * (n i / (1 + n i))) =
      (1 + n i * (1 - f i))⁻¹
    rw [hnum, hden, div_div_div_cancel_right₀ hn₁.ne', one_div]
  have hzero (α : IdleLaw.Word) (hα : ¬ part α I) : conditional g m u α = 0 := by
    simp [conditional, hu₀.not_ge, hα, I]
  have hh : (∑' α : {α : IdleLaw.Word // part α I},
      debitWeight (s := s) m α * ENNReal.ofReal (conditional g m u α)) =
      ∑' α, debitWeight (s := s) m α * ENNReal.ofReal (conditional g m u α) := by
    refine (tsum_subtype {α : IdleLaw.Word | part α I}
      (fun α => debitWeight (s := s) m α * ENNReal.ofReal (conditional g m u α))).trans ?_
    apply tsum_congr
    intro α
    by_cases hα : part α I <;> simp [Set.indicator, hα, hzero]
  have hmoment : (∑' α, debitWeight (s := s) m α * ENNReal.ofReal (conditional g m u α)) =
      ENNReal.ofReal (∏ i : I, B i) := by
    rw [← hh, ← (wordOnEquiv I).tsum_eq]
    simp_rw [debitWeight_eq_product (wordOnEquiv I _).property m,
      conditional_eq_geometric g hs hm hu₀ (wordOnEquiv I _).property]
    simp only [wordOnEquiv, Equiv.coe_fn_mk, wordOn_apply]
    change (∑' a : I → ℕ, (∏ i : I, ENNReal.ofReal (f i ^ a i)) *
      ENNReal.ofReal (∏ i : I, geometricOccupationWeight (q i) (a i))) = _
    have he (a : I → ℕ) :
        (∏ i : I, ENNReal.ofReal (f i ^ a i)) *
            ENNReal.ofReal (∏ i : I, geometricOccupationWeight (q i) (a i)) =
          ∏ i : I, ENNReal.ofReal ((1 - q i) * (f i * q i) ^ a i) := by
      simp only [geometricOccupationWeight]
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ =>
        mul_nonneg (sub_nonneg.mpr (hq i).2.le) (pow_nonneg (hq i).1 _)),
        ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← ENNReal.ofReal_mul (pow_nonneg (hf i).1.le _), mul_pow]
      congr 1
      ring
    simp_rw [he]
    rw [tsum_occupation_product (fun (i : I) k => ENNReal.ofReal ((1 - q i) * (f i * q i) ^ k))]
    have hline (i : I) : (∑' k : ℕ, ENNReal.ofReal ((1 - q i) * (f i * q i) ^ k)) =
        ENNReal.ofReal (B i) := by
      exact (tsum_ofReal_geometric_mul (sub_nonneg.mpr (hq i).2.le)
        (mul_nonneg (hf i).1.le (hq i).1)
        ((mul_le_of_le_one_left (hq i).1 (hf i).2.le).trans_lt (hq i).2)).trans
          (congrArg ENNReal.ofReal (hnorm i))
    simp_rw [hline]
    exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => inv_nonneg.mpr (zero_le_one.trans (hBden i)))).symm
  rw [hmoment]
  apply ENNReal.ofReal_le_ofReal
  let Ji : Finset I := Finset.univ.filter (fun i => i.val ∈ J)
  have hcard : Ji.card = J.card := by
    let emb : I ↪ Bin := ⟨Subtype.val, Subtype.val_injective⟩
    have himage : Ji.map emb = J := by
      ext i
      constructor
      · rintro hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        exact (Finset.mem_filter.mp hj).2
      · intro hi
        exact Finset.mem_map.mpr ⟨⟨i, hJ hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
    rw [← himage, Finset.card_map]
  have hB (i : I) : B i ∈ Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (zero_le_one.trans (hBden i)), inv_le_one_of_one_le₀ (hBden i)⟩
  have hκden : 0 < 1 + κ * (1 - Real.exp (-δ)) :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg (stationaryZeroMeanFloor_pos hδ hU).le
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ.le)))))
  have hsel (i : I) (hi : i ∈ Ji) : B i ≤ (1 + κ * (1 - Real.exp (-δ)))⁻¹ := by
    have hij := (Finset.mem_filter.mp hi).2
    obtain ⟨hmono, hfreq⟩ := hdata i.val hij
    have hmean := monopoleMean_ge g hs hm hδ hu i hmono hfreq
    have hf' : f i ≤ Real.exp (-δ) := Real.exp_le_exp.mpr (neg_le_neg hfreq.1)
    have hprod : κ * (1 - Real.exp (-δ)) ≤ n i * (1 - f i) :=
      mul_le_mul hmean (sub_le_sub_left hf' _) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
        (hn i)
    exact inv_anti₀ hκden (add_le_add_right hprod 1)
  calc
    _ ≤ ∏ i ∈ Ji, B i := Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
      (fun i _ => (hB i).1) (fun i _ _ => (hB i).2)
    _ ≤ ∏ _i ∈ Ji, (1 + κ * (1 - Real.exp (-δ)))⁻¹ :=
      Finset.prod_le_prod₀ (fun i _ => (hB i).1) hsel
    _ = _ := by
      rw [Finset.prod_const, hcard, inv_pow]
      conv_lhs => rw [← Real.exp_log hκden, ← Real.exp_nat_mul, ← Real.exp_neg]
      rw [neg_mul, stationaryDebitRate]

private theorem gaussianDebitMoment_le (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {z : ℝ} (hz : 0 ≤ z)
    (hwindow : ∀ u ∈ Ioo (d.rate * IdleLaw.mass s m) (3 * d.rate * IdleLaw.mass s m),
      (∑' α, debitWeight (s := s) m α * ENNReal.ofReal (conditional g m u α)) ≤ ENNReal.ofReal z) :
    (∑' α, debitWeight (s := s) m α * ENNReal.ofReal (gaussianWordMass g m α)) ≤
      ENNReal.ofReal (z + 2 * Real.exp (-(d.rate * IdleLaw.mass s m ^ 2 / 4))) := by
  let : Countable ModeIndex := countableModeIndex
  let E := IdleLaw.mass s m
  let μ := cavityGaussianLaw d.rate E
  let W := Ioo (d.rate * E) (3 * d.rate * E)
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    (gaussianReal (2 * d.rate * E) (Real.toNNReal (2 * d.rate))))
  let q (α : IdleLaw.Word) (u : ℝ) := ENNReal.ofReal (conditional g m u α)
  let p (u : ℝ) := ∑' α, debitWeight (s := s) m α * q α u
  have hq (α : IdleLaw.Word) : Measurable (q α) := (conditional_measurable g m α).ennreal_ofReal
  have htotal (u : ℝ) : (∑' α, q α u) = 1 := conditional_ofReal_tsum_one g hs hm u
  have hp (u : ℝ) : p u ≤ 1 := by
    rw [← htotal u]
    exact ENNReal.tsum_le_tsum (fun α => mul_le_of_le_one_left' (debitWeight_le_one hs.le m α))
  have hμ (α : IdleLaw.Word) : (∫⁻ u, q α u ∂μ) = ENNReal.ofReal (gaussianWordMass g m α) := by
    have hle : (∫⁻ u, q α u ∂μ) ≤ 1 := calc
      _ ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun u =>
        (ENNReal.le_tsum (f := fun α => q α u) α).trans_eq (htotal u)
      _ = _ := by simp
    have hr : (∫⁻ u, q α u ∂μ).toReal = gaussianWordMass g m α := by
      rw [← integral_toReal (hq α).aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [q, ENNReal.toReal_ofReal (conditional_nonneg g hs hm _ _), gaussianWordMass, μ, E]
    rw [← hr, ENNReal.ofReal_toReal (hle.trans_lt ENNReal.one_lt_top).ne]
  have hw : MeasurableSet W := measurableSet_Ioo
  have hin : (∫⁻ u in W, p u ∂μ) ≤ ENNReal.ofReal z := calc
    _ ≤ ∫⁻ _ in W, ENNReal.ofReal z ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := μ) hw] with u hu
      exact hwindow u hu
    _ ≤ _ := by
      rw [setLIntegral_const]
      exact mul_le_of_le_one_right' (prob_le_one (μ := μ))
  have hout : (∫⁻ u in Wᶜ, p u ∂μ) ≤ ENNReal.ofReal (2 * Real.exp (-(d.rate * E ^ 2 / 4))) := calc
    _ ≤ ∫⁻ _ in Wᶜ, (1 : ℝ≥0∞) ∂μ := lintegral_mono hp
    _ = μ Wᶜ := by rw [setLIntegral_const, one_mul]
    _ ≤ _ := by
      rw [← ofReal_measureReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal
        (cavityGaussianLaw_window_tail d.allowed.2.2.2.2.1.1
          (mul_nonneg (Nat.cast_nonneg _) hs.le))
  have hsum : (∫⁻ u, p u ∂μ) = ∑' α, debitWeight (s := s) m α *
      ENNReal.ofReal (gaussianWordMass g m α) := by
    rw [show (fun u => p u) = fun u => ∑' α, debitWeight (s := s) m α * q α u from rfl,
      lintegral_tsum (f := fun α u => debitWeight (s := s) m α * q α u)
        (fun α => (measurable_const.mul (hq α)).aemeasurable)]
    have hf (α : IdleLaw.Word) : (∫⁻ u, debitWeight (s := s) m α * q α u ∂μ) =
        debitWeight (s := s) m α * ENNReal.ofReal (gaussianWordMass g m α) := by
      rw [lintegral_const_mul _ (hq α), hμ]
    exact tsum_congr hf
  rw [← hsum, ← lintegral_add_compl p hw, ENNReal.ofReal_add hz (by positivity)]
  exact add_le_add hin hout

/-- The original contact's Laplace moment, using its Gaussian cavity trace
comparison and a subset of actual transmitting monopole bins. -/
theorem stationaryDebitMoment_le_of_monopoles (hs : 0 < spacing s) {m : ℕ} (hm : 0 < m)
    {δ U ε : ℝ} (hδ : 0 < δ) (hU : 0 < U) (hε : 0 ≤ ε) (htrace : traceLaw g m ε)
    (J : Finset Bin) (hJ : J ⊆ g.slots.I m)
    (hdata : ∀ i ∈ J, i.1 = monopole ∧
      IdleLaw.mass s m * IdleLaw.mass s i.2 ∈ Icc δ U) :
    stationaryDebitMoment g m ≤ ENNReal.ofReal
      (Real.exp (-(J.card : ℝ) * stationaryDebitRate δ U) +
        2 * Real.exp (-(d.rate * IdleLaw.mass s m ^ 2 / 4)) + 2 * ε) := by
  let p := transition g m
  let q := gaussianWordMass g m
  let w := debitWeight (s := s) m
  have htrace' := htrace
  unfold traceLaw at htrace'
  simp_rw [← gaussianWordMass_eq_canonical] at htrace'
  have hpt (α : IdleLaw.Word) : w α * ENNReal.ofReal (p α) ≤
      w α * ENNReal.ofReal (q α) + ENNReal.ofReal |p α - q α| := calc
    _ ≤ w α * ENNReal.ofReal (q α + |p α - q α|) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith only [le_abs_self (p α - q α)])) _
    _ = w α * ENNReal.ofReal (q α) + w α * ENNReal.ofReal |p α - q α| := by
      have hq : 0 ≤ q α := integral_nonneg (fun u => conditional_nonneg g hs hm u α)
      rw [ENNReal.ofReal_add hq (abs_nonneg _), mul_add]
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left' (debitWeight_le_one hs.le m α))
  have hg := gaussianDebitMoment_le g hs hm (Real.exp_nonneg _)
    (fun _ hu => conditionalDebitMoment_le g hs hm hδ hU hu J hJ hdata)
  calc
    _ ≤ ∑' α, (w α * ENNReal.ofReal (q α) + ENNReal.ofReal |p α - q α|) :=
      ENNReal.tsum_le_tsum hpt
    _ = (∑' α, w α * ENNReal.ofReal (q α)) + ∑' α, ENNReal.ofReal |p α - q α| :=
      ENNReal.tsum_add
    _ ≤ _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add hg htrace'

/-- Squared incoming mass minus squared destination mass for the actual
emitted word. The destination level is charged by the original grid debit. -/
def stationarySquaredDebit (s : IdleLaw.Setting) (m : ℕ) (α : IdleLaw.Word) : ℝ :=
  IdleLaw.mass s m ^ 2 - IdleLaw.mass s (m - index α) ^ 2

private theorem transition_eq_zero_of_index_gt {m : ℕ} {α : IdleLaw.Word}
    (hα : m < index α) : transition g m α = 0 := by
  unfold transition
  rw [div_eq_mul_inv, Finset.sum_eq_zero, zero_mul]
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  have hz : g.C (m - index α, k.val, α) (m, j.val, 0) = 0 := by
    by_contra hne
    have hcharge := (g.charge m _ (vacuum_acceptable m j) _ hne).1
    change m - index α + index α = m at hcharge
    omega
  simp [hz]

/-- Markov's bound for small loss of squared mass, expressed as the exact
trace probability of the bad set of emitted words. -/
theorem stationarySmallDebit_le (hs : 0 ≤ spacing s) (m : ℕ) (cutoff : ℝ) :
    (∑' α : IdleLaw.Word, if stationarySquaredDebit s m α < cutoff
      then ENNReal.ofReal (transition g m α) else 0) ≤
      ENNReal.ofReal (Real.exp cutoff) * stationaryDebitMoment g m := by
  rw [stationaryDebitMoment, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro α
  split_ifs with h
  · by_cases hα : index α ≤ m
    · have hmass : IdleLaw.mass s (m - index α) + IdleLaw.mass s (index α) = IdleLaw.mass s m := by
        simp only [IdleLaw.mass, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hα]
      have hn : 0 ≤ IdleLaw.mass s (m - index α) := mul_nonneg (Nat.cast_nonneg _) hs
      have hi : 0 ≤ IdleLaw.mass s (index α) := mul_nonneg (Nat.cast_nonneg _) hs
      have hdebit : IdleLaw.mass s m * IdleLaw.mass s (index α) ≤ stationarySquaredDebit s m α := by
        rw [stationarySquaredDebit, ← hmass]
        nlinarith only [mul_nonneg hn hi]
      have hexp : 1 ≤ ENNReal.ofReal (Real.exp cutoff) * debitWeight (s := s) m α := by
        rw [debitWeight, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
          ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal
          (Real.one_le_exp_iff.mpr (by linarith only [hdebit.trans h.le]))
      rw [← mul_assoc]
      exact le_mul_of_one_le_left' hexp
    · simp [transition_eq_zero_of_index_gt g (lt_of_not_ge hα)]
  · exact zero_le

private theorem sparseMonopole_subset (hR : 0 < s.2.1) (hL : 40 * Real.pi ≤ length₂ s)
    {m : ℕ} (hr : lowRange d m) :
    ∃ J : Finset Bin, J ⊆ g.slots.I m ∧
      length₂ s / (40 * Real.pi) ≤ (J.card : ℝ) ∧
      ∀ i ∈ J, i.1 = monopole ∧ IdleLaw.mass s m * IdleLaw.mass s i.2 ∈ Icc (1 / 20) (1 / 4) := by
  let ω := 2 * Real.pi / length₂ s
  let E := IdleLaw.mass s m
  let z := E * spacing s
  let P := stationaryBinGrid ω (1 / 10) (1 / 5)
  let f := lowOscillator (s := s) m
  have hLp : 0 < length₂ s := (by positivity : 0 < 40 * Real.pi).trans_le hL
  have hω : 0 < ω := by positivity
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hR hLp)
  have hE : 0 < E := (mul_pos (zero_lt_one.trans d.allowed.2.2.2.2.2.2.1)
    (Real.sqrt_pos.mpr hLp)).trans hr.1
  have hz : 0 < z := mul_pos hE hs
  have hhalf : E ≤ s.2.1 / 2 := hr.2.le.trans (by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using
      mul_le_mul_of_nonneg_right d.allowed.2.2.2.1.2.le hR.le)
  have hzω : z ≤ ω / 2 := calc
    _ ≤ (s.2.1 / 2) * spacing s := mul_le_mul_of_nonneg_right hhalf hs.le
    _ = _ := by rw [div_mul_eq_mul_div, spacing_mul_mass hR hLp]
  have hstep : 2 * ω ≤ 1 / 10 := by
    change 2 * (2 * Real.pi / length₂ s) ≤ _
    rw [← mul_div_assoc, div_le_iff₀ hLp]
    linarith only [hL]
  have hzsmall : z ≤ 1 / 10 := by linarith only [hzω, hstep]
  have hround (n : ℕ) : |((f n).2 : ℝ) - (n : ℝ) * ω / z| ≤ 1 / 2 := by
    simpa only [f, lowOscillator, ω, z, E, ← mul_div_assoc, mul_assoc] using
      QG.Scalar.Records.nearest ((n : ℝ) * ω / z)
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hω.le) hz.le)
  have hround' (n : ℕ) :
      -(1 / 2) * z ≤ ((f n).2 : ℝ) * z - (n : ℝ) * ω ∧
      ((f n).2 : ℝ) * z - (n : ℝ) * ω ≤ (1 / 2) * z := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hround n)
    have hl' := mul_le_mul_of_nonneg_right hl hz.le
    have hu' := mul_le_mul_of_nonneg_right hu hz.le
    rw [sub_mul, div_mul_cancel₀ _ hz.ne'] at hl' hu'
    exact ⟨hl', hu'⟩
  have hgap (n n' : ℕ) (hlt : n < n') : f n ≠ f n' := by
    intro heq
    have hlow := (hround' n').1
    rw [← congrArg Prod.snd heq] at hlow
    have hab : ((n : ℝ) + 1) ≤ n' := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hjgap := mul_le_mul_of_nonneg_right hab hω.le
    rw [add_mul, one_mul] at hjgap
    linarith only [(hround' n).2, hlow, hjgap, hzω, hω]
  have hinj : Function.Injective f := fun n n' heq => by
    rcases lt_trichotomy n n' with h | h | h
    · exact (hgap n n' h heq).elim
    · exact h
    · exact (hgap n' n h heq.symm).elim
  have hband (n : ℕ) (hn : n ∈ P) : (n : ℝ) * ω ∈ Icc (1 / 10) (1 / 5) :=
    (stationaryBinGrid_bounds hω (by norm_num) (by norm_num) hn).2
  have hfband (n : ℕ) (hn : n ∈ P) : ((f n).2 : ℝ) * z ∈ Icc (1 / 20) (1 / 4) :=
    ⟨by linarith only [(hround' n).1, (hband n hn).1, hzsmall],
      by linarith only [(hround' n).2, (hband n hn).2, hzsmall]⟩
  refine ⟨P.image f, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
    have hj₀ : (0 : ℝ) < (f n).2 := by
      by_contra! hj
      have h := mul_nonpos_of_nonpos_of_nonneg hj hz.le
      linarith only [h, (hfband n hn).1]
    refine (g.slots.bands m (f n)).mpr ⟨Nat.cast_pos.mp hj₀, ?_⟩
    rw [ite_eq_right (show ¬main d m from fun h => hr.2.not_ge h.1)]
    refine ⟨hr, rfl, n, ?_, ?_⟩
    · have he : (n : ℝ) * 2 * Real.pi / length₂ s = (n : ℝ) * ω := by unfold ω; ring
      rw [he]
      convert hband n hn using 1
      norm_num
    · simp only [f, lowOscillator, mul_assoc]
  · rw [Finset.card_image_of_injective _ hinj]
    have hcount := stationaryBinGrid_card hω (by norm_num : (0 : ℝ) < 1 / 10)
      (b := 1 / 5) (by linarith only [hstep])
    have he : ((1 : ℝ) / 5 - 1 / 10) / (2 * ω) = length₂ s / (40 * Real.pi) := by
      dsimp only [ω]
      field_simp
      ring
    exact he ▸ hcount
  · intro i hi
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨rfl, by simpa only [z, E, IdleLaw.mass, mul_left_comm] using hfband n hn⟩

private def lowDebitExponent (ρ Cmax : ℝ) : ℝ :=
  min (stationaryDebitRate (1 / 20) (1 / 4) / (40 * Real.pi)) (min (ρ / 4) Cmax⁻¹)

/-- One constant for the size of the sparse debit and the rate of its
lower tail. The constant depends only on the fixed rate and capacity bounds. -/
def stationaryLowDebitRate (ρ Cmax : ℝ) : ℝ := lowDebitExponent ρ Cmax / 4

private theorem lowDebitExponent_pos {ρ Cmax : ℝ} (hρ : 0 < ρ) (hCmax : 0 < Cmax) :
    0 < lowDebitExponent ρ Cmax :=
  lt_min (div_pos (debitRate_pos (by norm_num) (by norm_num)) (by positivity))
    (lt_min (by positivity) (by positivity))

/-- On the original rounded sparse list the bad squared-debit event has
exponentially small normalized contact trace. Only the existing cavity
trace accuracy is needed beyond the geometric and barrier bounds. -/
theorem stationarySmallDebit_sparse_of_trace {ρ Cmax : ℝ} (hρ : 0 < ρ)
    (hrate : ρ ≤ d.rate) (hCd : d.C ≤ Cmax) (hR : 0 < s.2.1) (hL : 40 * Real.pi ≤ length₂ s)
    (habsorb : Real.log 5 ≤ 2 * stationaryLowDebitRate ρ Cmax * length₂ s)
    {m : ℕ} (hr : lowRange d m) (htrace : traceLaw g m (Real.exp (-length₂ s / d.C))) :
    let c := stationaryLowDebitRate ρ Cmax
    (∑' α : IdleLaw.Word, if stationarySquaredDebit s m α < c * length₂ s
      then ENNReal.ofReal (transition g m α) else 0) ≤ ENNReal.ofReal (Real.exp (-c * length₂ s)) := by
  let L := length₂ s
  let E := IdleLaw.mass s m
  let b := stationaryDebitRate (1 / 20) (1 / 4)
  let k := lowDebitExponent ρ Cmax
  let c := stationaryLowDebitRate ρ Cmax
  have hc : c = k / 4 := rfl
  have hLp : 0 < L := (by positivity : 0 < 40 * Real.pi).trans_le hL
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hR hLp)
  have hC := d.allowed.2.2.2.2.2.2.1
  have hCpos : 0 < d.C := zero_lt_one.trans hC
  have hE : 0 < E := (mul_pos hCpos (Real.sqrt_pos.mpr hLp)).trans hr.1
  have hm : 0 < m := by
    by_contra! h
    have hzero := Nat.eq_zero_of_le_zero h
    simp [E, hzero, IdleLaw.mass] at hE
  obtain ⟨J, hJ, hcount, hdata⟩ := sparseMonopole_subset g hR hL hr
  have hmoment := stationaryDebitMoment_le_of_monopoles g hs hm (by norm_num : (0 : ℝ) < 1 / 20)
    (by norm_num : (0 : ℝ) < 1 / 4) (Real.exp_nonneg _) htrace J hJ hdata
  have hmain : Real.exp (-(J.card : ℝ) * b) ≤ Real.exp (-k * L) := by
    have hk : k ≤ b / (40 * Real.pi) := min_le_left _ _
    have hb : 0 < b := debitRate_pos (by norm_num) (by norm_num)
    have h₁ := mul_le_mul_of_nonneg_right hk hLp.le
    have h₂ := mul_le_mul_of_nonneg_right hcount hb.le
    rw [div_mul_eq_mul_div, mul_comm b L, ← div_mul_eq_mul_div] at h₁
    apply Real.exp_le_exp.mpr
    linarith only [h₁, h₂]
  have hgauss : Real.exp (-(d.rate * E ^ 2 / 4)) ≤ Real.exp (-k * L) := by
    have hroot : Real.sqrt L ≤ E :=
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) hC.le).trans hr.1.le
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
    rw [Real.sq_sqrt hLp.le] at hsq
    have h₁ := mul_le_mul hrate hsq hLp.le (hρ.le.trans hrate)
    have h₂ : k * L ≤ (ρ / 4) * L := mul_le_mul_of_nonneg_right
      ((min_le_right (b / (40 * Real.pi)) _).trans (min_le_left (ρ / 4) Cmax⁻¹) :
        k ≤ ρ / 4) hLp.le
    have h₃ : (ρ / 4) * L ≤ d.rate * E ^ 2 / 4 := calc
      _ = ρ * L / 4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h₁ (by norm_num)
    exact Real.exp_le_exp.mpr (by simpa only [neg_mul] using neg_le_neg (h₂.trans h₃))
  have herr : Real.exp (-L / d.C) ≤ Real.exp (-k * L) := by
    have h₁ : k ≤ Cmax⁻¹ :=
      (min_le_right (b / (40 * Real.pi)) _).trans (min_le_right (ρ / 4) Cmax⁻¹)
    have h₂ := mul_le_mul_of_nonneg_right (h₁.trans (inv_anti₀ hCpos hCd)) hLp.le
    apply Real.exp_le_exp.mpr
    rw [div_eq_mul_inv]
    nlinarith only [h₂]
  have hprice : stationaryDebitMoment g m ≤ ENNReal.ofReal (5 * Real.exp (-k * L)) :=
    hmoment.trans (ENNReal.ofReal_le_ofReal (by linarith only [hmain, hgauss, herr]))
  refine (stationarySmallDebit_le g hs.le m (c * L)).trans ?_
  calc
    _ ≤ ENNReal.ofReal (Real.exp (c * L)) * ENNReal.ofReal (5 * Real.exp (-k * L)) :=
      mul_le_mul_right hprice _
    _ = ENNReal.ofReal (Real.exp (Real.log 5 + c * L + (-k * L))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), Real.exp_add, Real.exp_add,
        Real.exp_log (by norm_num : (0 : ℝ) < 5)]
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      change Real.log 5 + c * L + (-k * L) ≤ -c * L
      change Real.log 5 ≤ 2 * c * L at habsorb
      rw [hc] at habsorb ⊢
      linarith only [habsorb]

/-- Uniform low-range one-contact estimate on the supplied stationary
meshes, using the already established trace law at large mass. -/
theorem stationarySmallDebit_low_uniform_largeMass
    (ρ a x₀ H K : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hx₀ : 0 < x₀) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    ∃ C₀ : ℝ, ∀ Cmax : ℝ, 0 < Cmax → ∃ M₀ : ℝ,
      let c := stationaryLowDebitRate ρ Cmax
      0 < c ∧ ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
        ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ H → (d.list.card : ℝ) ≤ K →
        C₀ ≤ d.C → d.C ≤ Cmax → ∀ {F : Barrier} (g : Gates F d) (m : ℕ), lowRange d m →
        (∑' α : IdleLaw.Word, if stationarySquaredDebit s m α < c * length₂ s
          then ENNReal.ofReal (transition g m α) else 0) ≤ ENNReal.ofReal (Real.exp (-c * length₂ s)) := by
  obtain ⟨C₀, htrace⟩ := stationaryTrace_uniform_largeMass ρ a x₀ H K hρ ha hx₀ hH hK
  refine ⟨C₀, fun Cmax hCmax => ?_⟩
  obtain ⟨Mtrace, htrace⟩ := htrace Cmax
  let c := stationaryLowDebitRate ρ Cmax
  have hc : 0 < c := div_pos (lowDebitExponent_pos hρ hCmax) (by norm_num)
  let logBound := max (1 + 40 * Real.pi) (Real.log 5 / (2 * c))
  obtain ⟨Mgeom, hGeom⟩ := eventually_atTop.1
    ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop logBound)).and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max Mtrace Mgeom, hc, fun {s} hM d hrate hlo hxlo hhi hcard hC₀ hCd {F} g m hr => ?_⟩
  obtain ⟨hlog, hR₁⟩ := hGeom s.2.1 ((le_max_right _ _).trans hM)
  have hx : 1 ≤ Real.log s.2.1 := by
    have h₁ : 1 + 40 * Real.pi ≤ Real.log s.2.1 := (le_max_left _ _).trans hlog
    linarith only [h₁, Real.pi_pos]
  have hxL : Real.log s.2.1 ≤ length₂ s := by
    change Real.log s.2.1 ≤ Real.log s.2.1 ^ 2
    nlinarith only [mul_nonneg (zero_le_one.trans hx) (sub_nonneg.mpr hx)]
  have hL : 40 * Real.pi ≤ length₂ s := by
    have h₁ : 1 + 40 * Real.pi ≤ length₂ s := ((le_max_left _ _).trans hlog).trans hxL
    linarith only [h₁]
  have habsorb : Real.log 5 ≤ 2 * c * length₂ s := by
    have hh := (div_le_iff₀ (by positivity : 0 < 2 * c)).mp (((le_max_right _ _).trans hlog).trans hxL)
    linarith only [hh]
  exact stationarySmallDebit_sparse_of_trace g hρ hrate hCd (zero_lt_one.trans_le hR₁) hL
    habsorb hr (htrace ((le_max_left _ _).trans hM) d hrate hlo hxlo hhi hcard hC₀ hCd g m (Or.inr hr))

end QG.Scalar.Microscopic
