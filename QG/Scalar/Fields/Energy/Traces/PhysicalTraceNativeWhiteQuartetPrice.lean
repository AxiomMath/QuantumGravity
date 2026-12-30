import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeWhiteCoefficientPrice
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceQuartet

/-! Price the original quartet expansion in both white slots. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Fields

variable {Y E H S : Type} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [CompleteSpace S]
variable {ι : Type*} [Fintype ι]

open private physicalTrace_projected_readout physicalTrace_survivors physicalTrace_survivors_card
  physicalTrace_left_slot physicalTrace_right_slot physicalTrace_quotient_jet from
  QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceQuartet

omit [CompleteSpace H] in
/-- For any allocation of white slots, choose two surviving exterior
readouts in L² and move every other factor to L∞. -/
private theorem priced_exterior_term (t : Finset (Fin 4)) (ht : 2 ≤ t.card)
    (L : Fin 4 → E →L[ℝ] Lp ℝ 2 μ) (B : Fin 4 → E →L[ℝ] Lp ℝ ⊤ μ)
    (l : Fin 4 → E → Y → ℝ)
    (hL : ∀ a z, ⇑(L a z) =ᵐ[μ] l a z) (hB : ∀ a z, ⇑(B a z) =ᵐ[μ] l a z)
    (c : E → Lp ℝ ⊤ μ) (hc : ContDiff ℝ 2 c)
    {KL KV J : ℝ} (hLNorm : ∀ i, ‖L i‖ ≤ KL) (hVNorm : ∀ i, ‖B i‖ ≤ KV)
    (hJ : 0 ≤ J) (hC : ∀ z n, n ≤ 2 → ‖iteratedFDeriv ℝ n c z‖ ≤ J)
    {p q : Y → H} (hp : AEStronglyMeasurable p μ) (hq : AEStronglyMeasurable q μ)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hpM : ∀ y, ‖p y‖ ≤ M) (hqN : ∀ y, ‖q y‖ ≤ N) :
    ∃ A : PhysicalTraceSummand μ E H, A.firstWhite = p ∧ A.secondWhite = q ∧
      (∀ z, A.profile z =ᵐ[μ] fun y => (∏ a ∈ t, l a z y) * c z y) ∧
      ‖A.left‖ ≤ KL ∧ ‖A.right‖ ≤ KL ∧ A.firstPrice = M ∧ A.secondPrice = N ∧
      ∀ z n, n ≤ 2 → ‖iteratedFDeriv ℝ n A.coefficient z‖ ≤ (4 * (1 + KV) * (1 + ‖z‖)) ^ 2 * J := by
  have hnt : t.Nontrivial := t.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, hi, j, hj, hij⟩ := hnt
  have hj' : j ∈ t.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hKV : 0 ≤ KV := (norm_nonneg _).trans (hVNorm i)
  obtain ⟨a, ha, hRep, hPrice⟩ := physicalTrace_priced_exterior_coefficient
    ((t.erase i).erase j) B l hB c hc (1 + KV)
    (fun i _ => (hVNorm i).trans (le_add_of_nonneg_left zero_le_one)) (fun _ => J) hC
  refine ⟨⟨L i, L j, a, ha, p, q, hp, hq, M, N, hM, hN, hpM, hqN⟩, rfl, rfl, (fun z => ?_),
    hLNorm i, hLNorm j, rfl, rfl, fun z n hn => ?_⟩
  · filter_upwards [hL i z, hL j z, hRep z] with y hy hy' he
    unfold PhysicalTraceSummand.profile
    simp only
    rw [hy, hy', he]
    calc
      _ = l i z y * (l j z y * (∏ a ∈ (t.erase i).erase j, l a z y)) * c z y := by ring
      _ = _ := by
        rw [Finset.mul_prod_erase (t.erase i) (fun a => l a z y) hj',
          Finset.mul_prod_erase t (fun a => l a z y) hi]
  · have hCard : ((t.erase i).erase j).card ≤ 2 := by
      have hc₄ : t.card ≤ 4 := by simpa only [Fintype.card_fin] using t.card_le_univ
      rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi]
      omega
    have hR : 1 ≤ 4 * (1 + KV) * (1 + ‖z‖) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith))
        (le_add_of_nonneg_right (norm_nonneg _))
    exact (hPrice z n hn).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR hCard) hJ)

/-- Build the complete white-slot expansion of the actual pointwise Hessian
of one quartet. Readouts use the deterministic argument before projection. -/
theorem physicalTrace_priced_quartet_summands (basis : OrthonormalBasis ι ℝ S)
    (β : S → ℝ) (hβ : ContDiff ℝ 4 β)
    (B : ℕ → ℝ) (hB : ∀ m ≤ 4, ∀ s, ‖iteratedFDeriv ℝ m β s‖ ≤ B m)
    (Q : Y → E →L[ℝ] S) (hQMeas : AEStronglyMeasurable Q μ)
    {K : ℝ} (hK : 0 ≤ K) (hQ : ∀ y, ‖Q y‖ ≤ K)
    (QH : Y → H →L[ℝ] S) (hQHMeas : AEStronglyMeasurable QH μ)
    {KH : ℝ} (hKH : 0 ≤ KH) (hQH : ∀ y, ‖QH y‖ ≤ KH)
    (L : Fin 4 → E →L[ℝ] Lp ℝ 2 μ) (V : Fin 4 → E →L[ℝ] Lp ℝ ⊤ μ)
    (l : Fin 4 → E → Y → ℝ)
    (hL : ∀ a z, ⇑(L a z) =ᵐ[μ] l a z) (hV : ∀ a z, ⇑(V a z) =ᵐ[μ] l a z)
    (p : Fin 4 → PhysicalTraceReadout μ H)
    {KL KV M : ℝ} (hLNorm : ∀ i, ‖L i‖ ≤ KL) (hVNorm : ∀ i, ‖V i‖ ≤ KV)
    (hM : ∀ i, (p i).price ≤ M) :
    let J := (∑ k ∈ Finset.range 5, |B k|) * (1 + K) ^ 2
    ∃ A : PhysicalTraceIndex ι → PhysicalTraceSummand μ E H,
      (∀ a, ‖(A a).left‖ ≤ KL ∧ ‖(A a).right‖ ≤ KL ∧
        (A a).firstPrice ≤ max KH M ∧ (A a).secondPrice ≤ max KH M ∧
        ∀ z n, n ≤ 2 → ‖iteratedFDeriv ℝ n (A a).coefficient z‖ ≤
          (4 * (1 + KV) * (1 + ‖z‖)) ^ 2 * J) ∧
      ∀ (z : E) (u v : H), ∀ᵐ y ∂μ,
        let F (w : H) := (∏ i, (l i z y + innerSL ℝ ((p i).vector y) w)) * β (Q y z + QH y w)
        fderiv ℝ (fderiv ℝ F) 0 v u =
          ∑ a, (A a).profile z y * ⟪(A a).firstWhite y, u⟫_ℝ * ⟪(A a).secondWhite y, v⟫_ℝ := by
  intro J
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let q := physicalTrace_projected_readout basis QH hQHMeas hKH hQH
  let pu := physicalTrace_left_slot p q
  let pv := physicalTrace_right_slot p q
  have hExists (a : PhysicalTraceIndex ι) :
      ∃ A : PhysicalTraceSummand μ E H, A.firstWhite = (pu a).vector ∧ A.secondWhite = (pv a).vector ∧
        (∀ z, A.profile z =ᵐ[μ] fun y =>
          (∏ i ∈ physicalTrace_survivors a, l i z y) * physicalTrace_quotient_jet basis β a (Q y z)) ∧
        ‖A.left‖ ≤ KL ∧ ‖A.right‖ ≤ KL ∧ A.firstPrice ≤ max KH M ∧ A.secondPrice ≤ max KH M ∧
        ∀ z n, n ≤ 2 → ‖iteratedFDeriv ℝ n A.coefficient z‖ ≤
          (4 * (1 + KV) * (1 + ‖z‖)) ^ 2 * J := by
    obtain ⟨c, hc, hRep, hC⟩ := physicalTrace_priced_quotient_jet_profile basis β hβ B hB Q hQMeas hK hQ a
    obtain ⟨A, hu, hv, hA, hAL, hAR, hAp, hAq, hJet⟩ := priced_exterior_term (physicalTrace_survivors a)
      (physicalTrace_survivors_card a) L V l hL hV c hc hLNorm hVNorm hJ hC
      (pu a).measurable (pv a).measurable (pu a).price_nonneg (pv a).price_nonneg (pu a).bound (pv a).bound
    refine ⟨A, hu, hv, (fun z => ?_), hAL, hAR, ?_, ?_, hJet⟩
    · filter_upwards [hRep z, hA z] with y hy hAy
      rw [hAy, hy]
    · rw [hAp]
      rcases a with ⟨a, b⟩ | ⟨i, a, v⟩ | ⟨i, j⟩
      · exact le_max_left _ _
      · cases v
        · exact (hM i).trans (le_max_right _ _)
        · exact le_max_left _ _
      · exact (hM i).trans (le_max_right _ _)
    · rw [hAq]
      rcases a with ⟨a, b⟩ | ⟨i, a, v⟩ | ⟨i, j⟩
      · exact le_max_left _ _
      · cases v
        · exact le_max_left _ _
        · exact (hM i).trans (le_max_right _ _)
      · exact (hM j).trans (le_max_right _ _)
  choose A hU hV' hA hPrice using hExists
  refine ⟨A, hPrice, fun z u v => ?_⟩
  have hAE := ae_all_iff.mpr (fun a => hA a z)
  filter_upwards [hAE] with y hy
  dsimp only
  rw [physicalTrace_basis_index basis (fun i => l i z y)
    (fun i => innerSL ℝ ((p i).vector y)) β (hβ.of_le (by decide)) (Q y z) (QH y) u v]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hy a, hU a, hV' a]
  have hQinner (a : ι) (w : H) :
      ⟪(q a).vector y, w⟫_ℝ = ⟪basis a, QH y w⟫_ℝ :=
    adjoint_inner_left (QH y) w (basis a)
  rcases a with ⟨a, b⟩ | ⟨i, a, qv⟩ | ⟨i, j⟩
  · simp only [pu, pv, physicalTrace_left_slot, physicalTrace_right_slot, physicalTrace_survivors,
      physicalTrace_quotient_jet, hQinner]
  · cases qv <;> simp [pu, pv, physicalTrace_left_slot, physicalTrace_right_slot,
      physicalTrace_survivors, physicalTrace_quotient_jet, hQinner, innerSL_apply_apply]
  · by_cases h : j = i <;> simp [h, pu, pv, physicalTrace_left_slot, physicalTrace_right_slot,
      physicalTrace_survivors, physicalTrace_quotient_jet, innerSL_apply_apply]

end QG.Scalar.Fields
