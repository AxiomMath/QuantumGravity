import QG.Scalar.Fields.Energy.Traces.PhysicalTraceFittedQuartet
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceQuartet

/-! Deterministic derivative prices for the white trace coefficient. -/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Fields

open private linear_jet_le from QG.Scalar.Fields.Energy.Traces.PhysicalTraceFittedQuartet

set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem white_bilinear_jets (P : F →L[ℝ] G →L[ℝ] H) (hP : ‖P‖ ≤ 1)
    {f : E → F} {g : E → G} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (z : E) {A B : ℝ} (hA : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k f z‖ ≤ A)
    (hB : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k g z‖ ≤ B) :
    ∀ m ≤ 2, ‖iteratedFDeriv ℝ m (fun w => P (f w) (g w)) z‖ ≤ 4 * (A * B) := by
  intro m hm
  have hA₀ := (norm_nonneg _).trans (hA 0 (by decide))
  have hB₀ := (norm_nonneg _).trans (hB 0 (by decide))
  have hsum : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = 2 ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  refine (P.norm_iteratedFDeriv_le_of_bilinear_of_le_one hf hg z (by exact_mod_cast hm) hP).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (A * B) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hA i (by have := Finset.mem_range.mp hi; omega))
          (hB (m - i) ((Nat.sub_le _ _).trans hm)) (norm_nonneg _) hA₀) (by positivity)
    _ = 2 ^ m * (A * B) := by rw [← Finset.sum_mul, hsum]
    _ ≤ 4 * (A * B) := mul_le_mul_of_nonneg_right
      (show (2 : ℝ) ^ m ≤ 4 from (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm).trans_eq
        (by norm_num)) (mul_nonneg hA₀ hB₀)

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y}

/-- Keep the coefficient derivative prices for the original remaining
exterior factors. The product is formed in Lebesgue L∞. -/
theorem physicalTrace_priced_exterior_coefficient {I : Type*} (t : Finset I)
    (B : I → E →L[ℝ] Lp ℝ ⊤ μ) (l : I → E → Y → ℝ)
    (hB : ∀ a z, ⇑(B a z) =ᵐ[μ] l a z)
    (c : E → Lp ℝ ⊤ μ) (hc : ContDiff ℝ 2 c)
    (K : ℝ) (hK : ∀ i ∈ t, ‖B i‖ ≤ K) (M : E → ℝ)
    (hM : ∀ z n, n ≤ 2 → ‖iteratedFDeriv ℝ n c z‖ ≤ M z) :
    ∃ A : E → Lp ℝ ⊤ μ, ContDiff ℝ 2 A ∧
      (∀ z, ⇑(A z) =ᵐ[μ] fun y => (∏ a ∈ t, l a z y) * c z y) ∧
      ∀ z n, n ≤ 2 → ‖iteratedFDeriv ℝ n A z‖ ≤ (4 * K * (1 + ‖z‖)) ^ t.card * M z := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨c, hc, fun z => .of_forall fun y => by simp, fun z n hn => by simpa using hM z n hn⟩
  | @insert i t hi ih =>
    obtain ⟨A, hA, hRep, hJet⟩ := ih (fun a ha => hK a (Finset.mem_insert_of_mem ha))
    let P := (mul ℝ ℝ).holderL μ ⊤ ⊤ ⊤
    refine ⟨fun z => P (B i z) (A z), (P.contDiff.comp (B i).contDiff).clm_apply hA, (fun z => ?_), fun z n hn => ?_⟩
    · filter_upwards [coeFn_holder (r := ⊤) (mul ℝ ℝ) (B i z) (A z), hB i z, hRep z]
        with y h hy h'
      change (P (B i z) (A z)) y = (B i z) y * A z y at h
      rw [h, hy, h', Finset.prod_insert hi, mul_assoc]
    · have hP : ‖P‖ ≤ 1 := (norm_holderL_le (mul ℝ ℝ)).trans registeredTrace_mul_norm_le
      have hLin (k : ℕ) (_hk : k ≤ 2) :
          ‖iteratedFDeriv ℝ k (B i) z‖ ≤ K * (1 + ‖z‖) :=
        (linear_jet_le (B i) z k).trans
          (mul_le_mul_of_nonneg_right (hK i (Finset.mem_insert_self _ _)) (by positivity))
      refine (white_bilinear_jets P hP (B i).contDiff hA z hLin (hJet z) n hn).trans_eq ?_
      rw [Finset.card_insert_of_notMem hi, pow_succ]
      ring

open private physicalTrace_quotient_jet from QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceQuartet

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ S] in
private theorem whiteBasis_eval_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (basis : OrthonormalBasis ι ℝ S) (i : ι) :
    ‖ContinuousLinearMap.apply ℝ V (basis i)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro L
  change ‖L (basis i)‖ ≤ 1 * ‖L‖
  simpa only [basis.orthonormal.norm_eq_one i, mul_one, one_mul] using L.le_opNorm (basis i)

/-- The value, slope and second derivative of every selected quotient
component use its own bounded spatial lift, including the two basis
evaluations when both white slots fall on the quotient. -/
theorem physicalTrace_priced_quotient_jet_profile (basis : OrthonormalBasis ι ℝ S)
    (β : S → ℝ) (hβ : ContDiff ℝ 4 β)
    (B : ℕ → ℝ) (hB : ∀ m ≤ 4, ∀ s, ‖iteratedFDeriv ℝ m β s‖ ≤ B m)
    (Q : Y → E →L[ℝ] S) (hQMeas : AEStronglyMeasurable Q μ)
    {K : ℝ} (hK : 0 ≤ K) (hQ : ∀ y, ‖Q y‖ ≤ K) (a : PhysicalTraceIndex ι) :
    ∃ c : E → Lp ℝ ⊤ μ, ContDiff ℝ 2 c ∧
      (∀ z, ⇑(c z) =ᵐ[μ] fun y => physicalTrace_quotient_jet basis β a (Q y z)) ∧
      ∀ z m, m ≤ 2 → ‖iteratedFDeriv ℝ m c z‖ ≤
        (∑ k ∈ Finset.range 5, |B k|) * (1 + K) ^ 2 := by
  let D := (∑ k ∈ Finset.range 5, |B k|) * (1 + K) ^ 2
  have hD (m k : ℕ) (hm : m ≤ 2) (hk : k ≤ 4) {a : ℝ} (ha₁ : a ≤ 1) :
      (a * B k) * K ^ m ≤ D := by
    have hB₀ : 0 ≤ B k := (norm_nonneg _).trans (hB k hk 0)
    have hBsum : B k ≤ ∑ l ∈ Finset.range 5, |B l| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |B l|)
        (fun l _ => abs_nonneg _) (Finset.mem_range.mpr (by omega)))
    have hPow : K ^ m ≤ (1 + K) ^ 2 :=
      (pow_le_pow_left₀ hK (le_add_of_nonneg_left zero_le_one) m).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right hK) hm)
    exact mul_le_mul ((mul_le_of_le_one_left hB₀ ha₁).trans hBsum) hPow
      (pow_nonneg hK _) (Finset.sum_nonneg fun l _ => abs_nonneg _)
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
  · let κ := (ContinuousLinearMap.apply ℝ ℝ (basis a)).comp
      (ContinuousLinearMap.apply ℝ (S →L[ℝ] ℝ) (basis b))
    have hκ : ‖κ‖ ≤ 1 := (opNorm_comp_le _ _).trans
      ((mul_le_mul (whiteBasis_eval_norm (V := ℝ) basis a)
        (whiteBasis_eval_norm (V := S →L[ℝ] ℝ) basis b)
        (norm_nonneg (ContinuousLinearMap.apply ℝ (S →L[ℝ] ℝ) (basis b))) zero_le_one).trans_eq (one_mul _))
    obtain ⟨c, hc, hRep, hJet⟩ := physicalTrace_quotient_component _
      h₂ (fun m => B (m + 2)) hB₂ κ Q hQMeas hK hQ
    exact ⟨c, hc, hRep, fun z m hm => (hJet m hm z).trans (hD m _ hm (by omega) hκ)⟩
  · obtain ⟨c, hc, hRep, hJet⟩ := physicalTrace_quotient_component _
      (h₁.of_le (by decide)) (fun m => B (m + 1)) hB₁
      (ContinuousLinearMap.apply ℝ ℝ (basis a)) Q hQMeas hK hQ
    exact ⟨c, hc, hRep, fun z m hm => (hJet m hm z).trans
      (hD m _ hm (by omega) (whiteBasis_eval_norm basis a))⟩
  · by_cases h : j = i
    · refine ⟨0, contDiff_const, (fun z => ?_), fun z m hm => ?_⟩
      · have h' := Lp.coeFn_zero ℝ ⊤ μ
        change ⇑(0 : Lp ℝ ⊤ μ) =ᵐ[μ] fun y => physicalTrace_quotient_jet basis β (.inr (.inr (i, j))) (Q y z)
        simp only [physicalTrace_quotient_jet, ite_eq_left h]
        exact h'
      · rw [Pi.zero_def, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
        positivity
    · obtain ⟨c, hc, hRep, hJet⟩ := physicalTrace_quotient_component β
        (hβ.of_le (by decide)) B (fun m hm => hB m (hm.trans (by decide)))
        (ContinuousLinearMap.id ℝ ℝ) Q hQMeas hK hQ
      refine ⟨c, hc, (fun z => ?_), fun z m hm => (hJet m hm z).trans
        (hD m m hm (by omega) norm_id_le)⟩
      simpa only [physicalTrace_quotient_jet, ite_eq_right h, Function.comp_apply, id_apply] using hRep z

end QG.Scalar.Fields
