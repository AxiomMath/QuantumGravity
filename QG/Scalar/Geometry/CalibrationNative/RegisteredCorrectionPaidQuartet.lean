import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceQuartet

/-! Quantitative version of the actual translated quartet construction. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Geometry

open QG.Scalar.Fields

open private physicalTrace_LInf_product_jets from QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceAtom
open private physicalTrace_projected_readout physicalTrace_survivors physicalTrace_survivors_card
  physicalTrace_left_slot physicalTrace_right_slot physicalTrace_quotient_jet from
  QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceQuartet

set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

variable {Y E H S : Type} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [CompleteSpace S]
variable {ι : Type*} [Fintype ι]

/-- Properties of the very summand used in the translated contraction. -/
def physicalTraceSummandPaid (A : PhysicalTraceSummand μ E H) (P : ℝ) : Prop :=
  ‖A.left‖ ≤ P ∧ ‖A.right‖ ≤ P ∧ A.firstPrice ≤ P ∧ A.secondPrice ≤ P ∧
    ∀ z, ‖z‖ ≤ 2 → ‖A.coefficient z‖ ≤ P ∧ ‖fderiv ℝ A.coefficient z‖ ≤ P

/-- A single price covering both readouts, both white slots and the
value and differential of the product of surviving factors. -/
def physicalTracePaidCap (R : ℝ) : ℝ := (3 * R) ^ (4 : ℕ) * R ^ 2

private theorem physicalTrace_paid_exterior_coefficient {I : Type*} (t : Finset I)
    (B : I → E →L[ℝ] Lp ℝ ⊤ μ) (l : I → E → Y → ℝ)
    (hB : ∀ a z, ⇑(B a z) =ᵐ[μ] l a z)
    (c : E → Lp ℝ ⊤ μ) (hc : ContDiff ℝ 2 c)
    {M price : ℝ} (hM : 1 ≤ M) (hP : 0 ≤ price) (hBprice : ∀ i, ‖B i‖ ≤ M)
    (hCprice : ∀ z, ‖z‖ ≤ 2 → ‖c z‖ ≤ price ∧ ‖fderiv ℝ c z‖ ≤ price) :
    ∃ A : E → Lp ℝ ⊤ μ, ContDiff ℝ 2 A ∧
      (∀ z, ⇑(A z) =ᵐ[μ] fun y => (∏ a ∈ t, l a z y) * c z y) ∧
      ∀ z, ‖z‖ ≤ 2 → ‖A z‖ ≤ (3 * M) ^ t.card * price ∧
        ‖fderiv ℝ A z‖ ≤ (3 * M) ^ t.card * price := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨c, hc, (fun z => .of_forall fun y => by simp), by simpa using hCprice⟩
  | @insert i t hi ih =>
    obtain ⟨A, hA, hRep, hPrice⟩ := ih
    let P := (mul ℝ ℝ).holderL μ ⊤ ⊤ ⊤
    refine ⟨fun z => P (B i z) (A z), (P.contDiff.comp (B i).contDiff).clm_apply hA, ?_, ?_⟩
    · intro z
      filter_upwards [coeFn_holder (r := ⊤) (mul ℝ ℝ) (B i z) (A z), hB i z, hRep z]
        with y h hy h'
      change (P (B i z) (A z)) y = (B i z) y * A z y at h
      rw [h, hy, h', Finset.prod_insert hi, mul_assoc]
    · intro z hz
      obtain ⟨_, hVal, hDeriv, _⟩ := physicalTrace_LInf_product_jets (B i) A (B i).contDiff hA z
      have hM₀ : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 1).trans hM
      have hL : ‖B i z‖ ≤ 2 * M := ((B i).le_opNorm z).trans (by
        simpa only [mul_comm M 2] using mul_le_mul (hBprice i) hz (norm_nonneg _) hM₀)
      have hLd : ‖fderiv ℝ (B i) z‖ ≤ M := by
        rw [(B i).fderiv]
        exact hBprice i
      let Q := (3 * M) ^ t.card * price
      have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
      have hEq : (3 * M) ^ (insert i t).card * price = 3 * M * Q := by
        rw [Finset.card_insert_of_notMem hi, pow_succ]
        dsimp only [Q]
        ring
      rw [hEq]
      obtain ⟨hV, hD⟩ := hPrice z hz
      refine ⟨hVal.trans ?_, hDeriv.trans ?_⟩
      · exact (mul_le_mul hL hV (norm_nonneg _) (by positivity)).trans (by
          exact mul_le_mul_of_nonneg_right (by linarith) hQ)
      · calc
          _ ≤ (2 * M) * Q + M * Q := add_le_add
            (mul_le_mul hL hD (norm_nonneg _) (by positivity))
            (mul_le_mul hLd hV (norm_nonneg _) hM₀)
          _ = _ := by ring

omit [CompleteSpace H] in
/-- For any allocation of white slots, choose two surviving exterior
readouts in L² and move every other factor to L∞. -/
theorem physicalTrace_paid_exterior_term (t : Finset (Fin 4)) (ht : 2 ≤ t.card)
    (L : Fin 4 → E →L[ℝ] Lp ℝ 2 μ) (B : Fin 4 → E →L[ℝ] Lp ℝ ⊤ μ)
    (l : Fin 4 → E → Y → ℝ)
    (hL : ∀ a z, ⇑(L a z) =ᵐ[μ] l a z) (hB : ∀ a z, ⇑(B a z) =ᵐ[μ] l a z)
    (c : E → Lp ℝ ⊤ μ) (hc : ContDiff ℝ 2 c)
    {R : ℝ} (hR : 1 ≤ R)
    (hLprice : ∀ i, ‖L i‖ ≤ R) (hBprice : ∀ i, ‖B i‖ ≤ R)
    (hCprice : ∀ z, ‖z‖ ≤ 2 → ‖c z‖ ≤ R ^ 2 ∧ ‖fderiv ℝ c z‖ ≤ R ^ 2)
    {p q : Y → H} (hp : AEStronglyMeasurable p μ) (hq : AEStronglyMeasurable q μ)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hpM : ∀ y, ‖p y‖ ≤ M) (hqN : ∀ y, ‖q y‖ ≤ N) (hMR : M ≤ R) (hNR : N ≤ R) :
    ∃ A : PhysicalTraceSummand μ E H, A.firstWhite = p ∧ A.secondWhite = q ∧
      (∀ z, A.profile z =ᵐ[μ] fun y => (∏ a ∈ t, l a z y) * c z y) ∧
      physicalTraceSummandPaid A (physicalTracePaidCap R) := by
  have hnt : t.Nontrivial := t.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, hi, j, hj, hij⟩ := hnt
  have hj' : j ∈ t.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hR₀ : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 1).trans hR
  obtain ⟨a, ha, hRep, hPrice⟩ := physicalTrace_paid_exterior_coefficient ((t.erase i).erase j) B l hB c hc
    hR (sq_nonneg _) hBprice hCprice
  have hThree : 1 ≤ 3 * R := by linarith
  have hLe : ((t.erase i).erase j).card ≤ 4 := by
    exact Finset.card_le_univ _
  have hCoefCap : (3 * R) ^ ((t.erase i).erase j).card * R ^ 2 ≤ physicalTracePaidCap R :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hThree hLe) (sq_nonneg _)
  have hRcap : R ≤ physicalTracePaidCap R := by
    have hSq : R ≤ R ^ 2 := by nlinarith only [mul_nonneg hR₀ (sub_nonneg.mpr hR)]
    have hPow : 1 ≤ (3 * R) ^ (4 : ℕ) := one_le_pow₀ hThree
    exact hSq.trans (by
      simpa only [one_mul, physicalTracePaidCap] using mul_le_mul_of_nonneg_right hPow (sq_nonneg R))
  refine ⟨⟨L i, L j, a, ha, p, q, hp, hq, M, N, hM, hN, hpM, hqN⟩, rfl, rfl, ?_,
    (hLprice i).trans hRcap, (hLprice j).trans hRcap, hMR.trans hRcap, hNR.trans hRcap,
    fun z hz => ⟨(hPrice z hz).1.trans hCoefCap, (hPrice z hz).2.trans hCoefCap⟩⟩
  intro z
  filter_upwards [hL i z, hL j z, hRep z] with y hy hy' he
  unfold PhysicalTraceSummand.profile
  simp only
  rw [hy, hy', he]
  calc
    _ = l i z y * (l j z y * (∏ a ∈ (t.erase i).erase j, l a z y)) * c z y := by ring
    _ = _ := by
      rw [Finset.mul_prod_erase (t.erase i) (fun a => l a z y) hj',
        Finset.mul_prod_erase t (fun a => l a z y) hi]

omit [FiniteDimensional ℝ S] [CompleteSpace S] in
private theorem physicalTrace_evaluation_norm_le {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (x : S) : ‖ContinuousLinearMap.apply ℝ V x‖ ≤ ‖x‖ :=
  opNorm_le_bound _ (norm_nonneg x) fun f => by
    simpa only [ContinuousLinearMap.apply_apply, mul_comm ‖x‖] using f.le_opNorm x

local instance paidQuartetDualAddGroup : NormedAddCommGroup (S →L[ℝ] ℝ) := inferInstance
local instance paidQuartetDualNormedSpace : NormedSpace ℝ (S →L[ℝ] ℝ) := inferInstance
local instance paidQuartetPairDualAddGroup : NormedAddCommGroup (S →L[ℝ] S →L[ℝ] ℝ) := inferInstance
local instance paidQuartetPairDualNormedSpace : NormedSpace ℝ (S →L[ℝ] S →L[ℝ] ℝ) := inferInstance

variable (basis : OrthonormalBasis ι ℝ S)

omit [CompleteSpace H] [CompleteSpace S] in
private theorem physicalTrace_paid_quotient_jet_profile (β : S → ℝ) (hβ : ContDiff ℝ 4 β)
    (B : ℕ → ℝ) (hB : ∀ m ≤ 4, ∀ s, ‖iteratedFDeriv ℝ m β s‖ ≤ B m)
    (Q : Y → E →L[ℝ] S) (hQMeas : AEStronglyMeasurable Q μ)
    {K : ℝ} (hK : 0 ≤ K) (hQ : ∀ y, ‖Q y‖ ≤ K) (a : PhysicalTraceIndex ι) :
    ∀ {R : ℝ}, 1 ≤ R → K ≤ R → (∀ m ≤ 4, B m ≤ R) →
    ∃ c : E → Lp ℝ ⊤ μ, ContDiff ℝ 2 c ∧
      (∀ z, ⇑(c z) =ᵐ[μ] fun y => physicalTrace_quotient_jet basis β a (Q y z)) ∧
      ∀ z, ‖c z‖ ≤ R ^ 2 ∧ ‖fderiv ℝ c z‖ ≤ R ^ 2 := by
  intro R hR hKR hBR
  have hR₀ : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 1).trans hR
  have hPay {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (κ : V →L[ℝ] ℝ) (hκ : ‖κ‖ ≤ 1) (n : ℕ) (hn : n + 1 ≤ 4)
      (c : E → Lp ℝ ⊤ μ)
      (hPrice : ∀ m ≤ 2, ∀ z, ‖iteratedFDeriv ℝ m c z‖ ≤ (‖κ‖ * B (m + n)) * K ^ m) (z : E) :
      ‖c z‖ ≤ R ^ 2 ∧ ‖fderiv ℝ c z‖ ≤ R ^ 2 := by
    have h₀ : 0 ≤ B n := (norm_nonneg _).trans (hB n (by omega) 0)
    have h₁ : 0 ≤ B (1 + n) := (norm_nonneg _).trans (hB (1 + n) (by omega) 0)
    have hVal := hPrice 0 (by decide) z
    simp only [norm_iteratedFDeriv_zero, zero_add, pow_zero, mul_one] at hVal
    have hSlope := hPrice 1 (by decide) z
    simp only [norm_iteratedFDeriv_one, pow_one] at hSlope
    refine ⟨hVal.trans ?_, hSlope.trans ?_⟩
    · calc
        _ ≤ 1 * R := mul_le_mul hκ (hBR n (by omega)) h₀ (by norm_num)
        _ ≤ R ^ 2 := by nlinarith only [mul_nonneg hR₀ (sub_nonneg.mpr hR)]
    · calc
        _ ≤ (1 * R) * R := mul_le_mul
          (mul_le_mul hκ (hBR (1 + n) (by omega)) h₁ (by norm_num)) hKR hK (by positivity)
        _ = _ := by ring
  have h₁ : ContDiff ℝ 3 (fderiv ℝ β) := hβ.fderiv_right (by decide)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ β)) := h₁.fderiv_right (by decide)
  have hB₁ (m : ℕ) (hm : m ≤ 2) (s : S) :
      ‖iteratedFDeriv ℝ m (fderiv ℝ β) s‖ ≤ B (m + 1) := by
    rw [norm_iteratedFDeriv_fderiv]
    exact hB _ (by omega) _
  have hB₂ (m : ℕ) (hm : m ≤ 2) (s : S) :
      ‖iteratedFDeriv ℝ m (fderiv ℝ (fderiv ℝ β)) s‖ ≤ B (m + 2) := by
    rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact hB _ (by omega) _
  rcases a with ⟨a, b⟩ | ⟨i, a, q⟩ | ⟨i, j⟩
  · let κ : (S →L[ℝ] S →L[ℝ] ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ (basis a)).comp
      (ContinuousLinearMap.apply ℝ (S →L[ℝ] ℝ) (basis b))
    have hκ : ‖κ‖ ≤ 1 := by
      refine (opNorm_comp_le _ _).trans ?_
      have ha : ‖ContinuousLinearMap.apply ℝ ℝ (basis a)‖ ≤ 1 :=
        (physicalTrace_evaluation_norm_le _).trans (basis.orthonormal.norm_eq_one a).le
      have hb : ‖ContinuousLinearMap.apply ℝ (S →L[ℝ] ℝ) (basis b)‖ ≤ 1 :=
        (physicalTrace_evaluation_norm_le _).trans (basis.orthonormal.norm_eq_one b).le
      exact (mul_le_mul ha hb (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
    obtain ⟨c, hc, hRep, hPrice⟩ := physicalTrace_quotient_component _
      h₂ (fun m => B (m + 2)) hB₂ κ Q hQMeas hK hQ
    refine ⟨c, hc, ?_, hPay κ hκ 2 (by decide) c hPrice⟩
    intro z
    exact hRep z
  · obtain ⟨c, hc, hRep, hPrice⟩ := physicalTrace_quotient_component _
      (h₁.of_le (by decide)) (fun m => B (m + 1)) hB₁
      (ContinuousLinearMap.apply ℝ ℝ (basis a)) Q hQMeas hK hQ
    let κ := ContinuousLinearMap.apply ℝ ℝ (basis a)
    have hκ : ‖κ‖ ≤ 1 := (physicalTrace_evaluation_norm_le _).trans
      (basis.orthonormal.norm_eq_one a).le
    refine ⟨c, hc, ?_, hPay κ hκ 1 (by decide) c hPrice⟩
    intro z
    exact hRep z
  · by_cases h : j = i
    · refine ⟨0, contDiff_const, (fun z => ?_), fun z => ?_⟩
      · have h' := Lp.coeFn_zero ℝ ⊤ μ
        change ⇑(0 : Lp ℝ ⊤ μ) =ᵐ[μ] fun y => physicalTrace_quotient_jet basis β (.inr (.inr (i, j))) (Q y z)
        simp only [physicalTrace_quotient_jet, ite_eq_left h]
        exact h'
      · simp [sq_nonneg]
    · obtain ⟨c, hc, hRep, hPrice⟩ := physicalTrace_quotient_component β
        (hβ.of_le (by decide)) B (fun m hm => hB m (hm.trans (by decide)))
        (ContinuousLinearMap.id ℝ ℝ) Q hQMeas hK hQ
      let κ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
      have hκ : ‖κ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      refine ⟨c, hc, ?_, hPay κ hκ 0 (by decide) c ?_⟩
      · intro z
        simpa only [physicalTrace_quotient_jet, ite_eq_right h, Function.comp_apply, id_apply] using hRep z
      · simpa only [add_zero] using hPrice

/-- Build the complete white-slot expansion of the actual pointwise Hessian
of one quartet. Readouts use the deterministic argument before projection. -/
theorem physicalTrace_paid_quartet_summands (basis : OrthonormalBasis ι ℝ S)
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
    {R : ℝ} (hR : 1 ≤ R) (hKR : K ≤ R) (hKHR : KH ≤ R)
    (hBR : ∀ m ≤ 4, B m ≤ R)
    (hLprice : ∀ i, ‖L i‖ ≤ R) (hVprice : ∀ i, ‖V i‖ ≤ R)
    (hpPrice : ∀ i, (p i).price ≤ R) :
    ∃ A : PhysicalTraceIndex ι → PhysicalTraceSummand μ E H,
      (∀ a, physicalTraceSummandPaid (A a) (physicalTracePaidCap R)) ∧
      ∀ (z : E) (u v : H), ∀ᵐ y ∂μ,
        let F (w : H) := (∏ i, (l i z y + innerSL ℝ ((p i).vector y) w)) * β (Q y z + QH y w)
        fderiv ℝ (fderiv ℝ F) 0 v u =
          ∑ a, (A a).profile z y * ⟪(A a).firstWhite y, u⟫_ℝ * ⟪(A a).secondWhite y, v⟫_ℝ := by
  let q := physicalTrace_projected_readout basis QH hQHMeas hKH hQH
  let pu := physicalTrace_left_slot p q
  let pv := physicalTrace_right_slot p q
  have hPu (a : PhysicalTraceIndex ι) : (pu a).price ≤ R := by
    rcases a with ab | ⟨i, k, b⟩ | ij
    · exact hKHR
    · cases b
      · exact hpPrice _
      · exact hKHR
    · exact hpPrice _
  have hPv (a : PhysicalTraceIndex ι) : (pv a).price ≤ R := by
    rcases a with ab | ⟨i, k, b⟩ | ij
    · exact hKHR
    · cases b
      · exact hKHR
      · exact hpPrice _
    · exact hpPrice _
  have hExists (a : PhysicalTraceIndex ι) :
      ∃ A : PhysicalTraceSummand μ E H, A.firstWhite = (pu a).vector ∧ A.secondWhite = (pv a).vector ∧
        physicalTraceSummandPaid A (physicalTracePaidCap R) ∧ ∀ z, A.profile z =ᵐ[μ] fun y =>
          (∏ i ∈ physicalTrace_survivors a, l i z y) * physicalTrace_quotient_jet basis β a (Q y z) := by
    obtain ⟨c, hc, hRep, hCprice⟩ := physicalTrace_paid_quotient_jet_profile basis β hβ B hB Q hQMeas hK hQ a hR hKR hBR
    obtain ⟨A, hu, hv, hA, hPaid⟩ := physicalTrace_paid_exterior_term (physicalTrace_survivors a)
      (physicalTrace_survivors_card a) L V l hL hV c hc hR hLprice hVprice
      (fun z _ => hCprice z) (pu a).measurable (pv a).measurable
      (pu a).price_nonneg (pv a).price_nonneg (pu a).bound (pv a).bound (hPu a) (hPv a)
    refine ⟨A, hu, hv, hPaid, fun z => ?_⟩
    filter_upwards [hRep z, hA z] with y hy hAy
    rw [hAy, hy]
  choose A hU hV' hPaid hA using hExists
  refine ⟨A, hPaid, fun z u v => ?_⟩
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


end QG.Scalar.Geometry
