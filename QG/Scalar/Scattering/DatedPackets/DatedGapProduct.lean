import QG.Scalar.Scattering.DatedPackets.DatedGapBlock
import QG.Scalar.Scattering.DatedPackets.DatedFlightFreeSplit
import QG.Scalar.Scattering.DatedPackets.DatedFlightInvariant
import QG.Scalar.Scattering.Transport.FieldCutPair
import QG.Scalar.Scattering.Products.OrderedProductPair

/-! The adjacent gap block on the injected pair and triple. -/

noncomputable section

open Finset
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition

open private config_total from QG.Boson.Removal.Extension
open private datedFlight_free_product from QG.Scalar.Scattering.DatedPackets.DatedFlightFreeSplit
open private crossingAppend crossingAppend_apply from QG.Scalar.Scattering.Products.OrderedCrossing

private theorem datedGap_power_pair {H : Hilbert} (S : Sectors H) {n : ℕ} {v : H.E}
    (hv : orderedCount S n v = v) (a : realFrameSpace) :
    ⟪orderedPower S n a, v⟫_ℂ = ⟪S.expVec (configuration a), v⟫_ℂ := by
  rw [orderedPower, ← ContinuousLinearMap.adjoint_inner_right, orderedCount_adjoint, hv]

private theorem datedGap_inject_product {c : Constants} {x : Realized c} (p : Packets x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {n : ℕ} {g : Fin n → Amp}
    (hg : ∀ i, Amplitude (g i)) :
    p.inject n (invariant c (productLabel g)) =
      (1 / (Real.sqrt (n.factorial : ℝ) : ℂ)) • fieldProduct S 1 (fun i => p.single (g i)) univ := by
  let d : ℂ := Real.sqrt (n.factorial : ℝ)
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hNorm : Real.sqrt (n.factorial : ℝ) • p.inject n (invariant c (productLabel g)) =
      fieldProduct S 1 (fun i => p.single (g i)) univ := by
    apply eqByTotal (config_total S)
    intro a
    have hCount (i : Fin n) := orderedCount_one_single p hF (hg i)
    have hLow (i : Fin n) := orderedLow_of_count S le_rfl (hCount i)
    rw [ordered_product_pair p S hF hg a, fieldProduct_pair S 1 hLow univ a]
    apply prod_congr rfl
    intro i _
    exact (orderedPower_single_pair p S hF a (hg i)).symm.trans
      (datedGap_power_pair S (hCount i) a)
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hNorm
  change _ = (1 / d) • _
  change d • _ = _ at hNorm
  rw [one_div, ← hNorm, inv_smul_smul₀ hd]

private theorem datedGap_split_test {H : Hilbert} (S : Sectors H) (j : ℕ)
    (y w : H.E) (a : realFrameSpace) :
    ⟪orderedPure y (S.expVec (configuration a)), orderedSplit S 1 j w⟫_ℂ =
      ⟪orderedPure y (orderedPower S j a), orderedSplit S 1 j w⟫_ℂ := by
  let L := (innerSL ℂ (orderedPure y (S.expVec (configuration a)))).comp (orderedSplit S 1 j)
  let R := (innerSL ℂ (orderedPure y (orderedPower S j a))).comp (orderedSplit S 1 j)
  have hLR : L = R := by
    apply onTotal (config_total S)
    intro b
    simp only [L, R, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      orderedSplit_exp, orderedPure_inner]
    rw [datedGap_power_pair S (orderedCount_power S j b) a]
  exact DFunLike.congr_fun hLR w

private theorem datedGap_product_split {H : Hilbert} {n : ℕ} (S : Sectors H)
    (u : Fin n → H.E) (hu : ∀ i, orderedCount S 1 (u i) = u i)
    (A : Finset (Fin n)) {j : ℕ} (hj : A.card = j+1) :
    orderedSplit S 1 j (fieldProduct S 1 u A) =
      ∑ i ∈ A, orderedPure (u i) (fieldProduct S 1 u (A.erase i)) := by
  let W := fieldProduct S 1 u A
  let Z := ∑ i ∈ A, orderedPure (u i) (fieldProduct S 1 u (A.erase i))
  apply orderedPure_ext
  intro y z
  have hYZ : (orderedInsert y).adjoint (orderedSplit S 1 j W) = (orderedInsert y).adjoint Z := by
    apply eqByTotal (config_total S)
    intro a
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      orderedInsert_apply, datedGap_split_test]
    have h := datedFlight_free_split S 0 A.card u u hu A le_rfl hj a y
    rw [datedFlight_free_product S 0 A.card u u hu A le_rfl] at h
    change ⟪orderedPure y (orderedPower S j a), orderedSplit S 1 j (fieldProduct S 1 u A)⟫_ℂ = _
    rw [h]
    simp only [Z, inner_sum, orderedPure_inner]
    refine sum_congr rfl fun i hi => ?_
    rw [fieldProduct_pair S 1 (fun l => orderedLow_of_count S le_rfl (hu l))]
    simp only [datedGap_power_pair S (hu _) a]
  simpa only [ContinuousLinearMap.adjoint_inner_right, orderedInsert_apply] using
    congrArg (fun t : H.E => ⟪z, t⟫_ℂ) hYZ

private theorem datedGap_split_swap {H : Hilbert} (S : Sectors H) (r j : ℕ) (v : H.E) :
    orderedSwap (orderedSplit S r j v) = orderedSplit S j r v := by
  have h : orderedSwap ∘L orderedSplit S r j = orderedSplit S j r := by
    apply onTotal (config_total S)
    intro a
    simp only [ContinuousLinearMap.comp_apply, orderedSplit_exp, orderedSwap_pure]
  exact DFunLike.congr_fun h v

private theorem datedGap_single_product {H : Hilbert} {n : ℕ} (S : Sectors H)
    (u : Fin n → H.E) (hu : ∀ i, orderedCount S 1 (u i) = u i)
    (A : Finset (Fin n)) (hA : A.card = 1) :
    fieldProduct S 1 u A = ∑ i ∈ A, u i := by
  obtain ⟨i, rfl⟩ := card_eq_one.mp hA
  have hLow (j : Fin n) := orderedLow_of_count S le_rfl (hu j)
  change fieldProduct S 1 u (insert i ∅) = _
  rw [fieldProduct_insert S 1 hLow (notMem_empty i), fieldProduct_empty,
    card_empty, mul_zero, fieldJoin_vac_left S (hLow i), sum_singleton]

private theorem datedGap_double_product {H : Hilbert} {n : ℕ} (S : Sectors H)
    (u : Fin n → H.E) (hu : ∀ i, orderedCount S 1 (u i) = u i)
    (A : Finset (Fin n)) (hA : A.card = 2) :
    fieldProduct S 1 u A =
      (1 / 2 : ℂ) • ∑ i ∈ A, ∑ l ∈ A.erase i,
        (orderedSplit S 1 1).adjoint (orderedPure (u i) (u l)) := by
  apply eqByTotal (config_total S)
  intro a
  let z (i : Fin n) := ⟪S.expVec (configuration a), u i⟫_ℂ
  rw [fieldProduct_pair S 1 (fun i => orderedLow_of_count S le_rfl (hu i)) A a]
  simp only [inner_smul_right, inner_sum, ContinuousLinearMap.adjoint_inner_right,
    orderedSplit_exp, orderedPure_inner, datedGap_power_pair S (hu _) a]
  change (∏ i ∈ A, z i) = (1 / 2 : ℂ) * ∑ i ∈ A, ∑ l ∈ A.erase i, z i * z l
  have hEach (i : Fin n) (hi : i ∈ A) : (∑ l ∈ A.erase i, z i * z l) = ∏ l ∈ A, z l := by
    have hcard : (A.erase i).card = 1 := by simp [card_erase_of_mem hi, hA]
    obtain ⟨l, hl⟩ := card_eq_one.mp hcard
    rw [← mul_prod_erase A z hi, hl, sum_singleton, prod_singleton]
  rw [sum_congr rfl hEach, sum_const, hA, two_nsmul]
  ring

private theorem datedGap_triple_sum {E : Type*} [AddCommMonoid E]
    (F : Fin 3 → Fin 3 → Fin 3 → E) :
    (∑ b, ∑ i ∈ univ.erase b, ∑ l ∈ (univ.erase b).erase i, F i l b) =
      ∑ i, ∑ l ∈ univ.erase i, ∑ b ∈ (univ.erase i).erase l, F i l b := by
  classical
  calc
    _ = ∑ i, ∑ b ∈ univ.erase i, ∑ l ∈ (univ.erase b).erase i, F i l b :=
      sum_comm' (fun b i => by simp [ne_comm])
    _ = _ := sum_congr rfl fun i _ => sum_comm' (fun b l => by
      simp [ne_comm, and_left_comm, and_comm])

variable {c : Constants} {x : Realized c}

/-- The upward block on the normalized pair, with either input left as the spectator. -/
theorem datedGap_pair (p : Packets x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (B : Op x.H) (g : Fin 2 → Amp) (hg : ∀ i, Amplitude (g i)) :
    let u (i : Fin 2) := p.single (g i)
    datedGapBlock S 1 B (p.inject 2 (invariant c (productLabel g))) =
      (1 / (Real.sqrt ((2 : ℕ).factorial : ℝ) : ℂ)) • ∑ i, ∑ l ∈ univ.erase i,
        (orderedSplit S 2 1).adjoint (orderedPure (B (u i)) (u l)) := by
  intro u
  have hu (i : Fin 2) : orderedCount S 1 (u i) = u i := orderedCount_one_single p hF (hg i)
  rw [datedGap_inject_product p S hF hg, map_smul]
  apply congrArg ((1 / (Real.sqrt ((2 : ℕ).factorial : ℝ) : ℂ)) • ·)
  change (orderedSplit S 2 1).adjoint (orderedTensorMap B (ContinuousLinearMap.id ℂ x.H.E)
    (orderedSplit S 1 1 (fieldProduct S 1 u univ))) = _
  rw [datedGap_product_split S u hu univ (j := 1) (by simp)]
  simp only [map_sum, orderedTensorMap_pure, ContinuousLinearMap.id_apply]
  refine sum_congr rfl fun i hi => ?_
  have hCard : (univ.erase i).card = 1 := by simp [card_erase_of_mem hi]
  rw [datedGap_single_product S u hu _ hCard]
  let J : x.H.E →L[ℂ] OrderedTensor x.H.E x.H.E := orderedInsert (B (u i))
  change (orderedSplit S 2 1).adjoint (J (∑ l ∈ univ.erase i, u l)) = _
  simp only [map_sum, J, orderedInsert_apply]

/-- The adjoint block on the normalized triple. The sum counts both orders
of the two active inputs, so the normalization includes a factor of one half. -/
theorem datedGap_triple (p : Packets x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (B : Op x.H) (g : Fin 3 → Amp) (hg : ∀ i, Amplitude (g i)) :
    let u (i : Fin 3) := p.single (g i)
    (datedGapBlock S 1 B).adjoint (p.inject 3 (invariant c (productLabel g))) =
      (1 / (2 * (Real.sqrt ((3 : ℕ).factorial : ℝ) : ℂ))) •
        ∑ i, ∑ l ∈ univ.erase i, ∑ b ∈ (univ.erase i).erase l,
          (orderedSplit S 1 1).adjoint (orderedPure
            (B.adjoint ((orderedSplit S 1 1).adjoint (orderedPure (u i) (u l)))) (u b)) := by
  intro u
  have hu (i : Fin 3) : orderedCount S 1 (u i) = u i := orderedCount_one_single p hF (hg i)
  rw [datedGap_inject_product p S hF hg, map_smul]
  unfold datedGapBlock orderedBlock
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    orderedTensorMap_adjoint, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_apply]
  rw [← datedGap_split_swap S 1 2, datedGap_product_split S u hu univ (j := 2) (by simp)]
  simp only [map_sum, orderedSwap_pure, orderedTensorMap_pure, ContinuousLinearMap.id_apply]
  let F (i l b : Fin 3) := (orderedSplit S 1 1).adjoint (orderedPure
    (B.adjoint ((orderedSplit S 1 1).adjoint (orderedPure (u i) (u l)))) (u b))
  have hTerms (b : Fin 3) :
      (orderedSplit S 1 1).adjoint (orderedPure
        (B.adjoint (fieldProduct S 1 u (univ.erase b))) (u b)) =
        (1 / 2 : ℂ) • ∑ i ∈ univ.erase b, ∑ l ∈ (univ.erase b).erase i, F i l b := by
    rw [← crossingAppend_apply, datedGap_double_product S u hu _ (by simp)]
    simp only [map_smul, map_sum, crossingAppend_apply, F]
  simp_rw [hTerms, ← smul_sum]
  rw [smul_smul, datedGap_triple_sum F]
  congr 1
  simp only [one_div, mul_inv_rev]

end QG.Scalar.Scattering
