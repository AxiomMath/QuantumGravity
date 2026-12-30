import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceExpansion

/-! The two surviving Lebesgue profiles and the actual quotient coefficient. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Fields

variable {Y E H S V : Type} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [InnerProductSpace ℝ H] in
private theorem physicalTrace_exterior_coefficient {I : Type*} (t : Finset I)
    (B : I → E →L[ℝ] Lp ℝ ⊤ μ) (l : I → E → Y → ℝ)
    (hB : ∀ a z, ⇑(B a z) =ᵐ[μ] l a z)
    (c : E → Lp ℝ ⊤ μ) (hc : ContDiff ℝ 2 c) :
    ∃ A : E → Lp ℝ ⊤ μ, ContDiff ℝ 2 A ∧
      ∀ z, ⇑(A z) =ᵐ[μ] fun y => (∏ a ∈ t, l a z y) * c z y := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨c, hc, fun z => .of_forall fun y => by simp⟩
  | @insert i t hi ih =>
    obtain ⟨A, hA, hRep⟩ := ih
    let P := (mul ℝ ℝ).holderL μ ⊤ ⊤ ⊤
    refine ⟨fun z => P (B i z) (A z), (P.contDiff.comp (B i).contDiff).clm_apply hA, fun z => ?_⟩
    filter_upwards [coeFn_holder (r := ⊤) (mul ℝ ℝ) (B i z) (A z), hB i z, hRep z]
      with y h hy h'
    change (P (B i z) (A z)) y = (B i z) y * A z y at h
    rw [h, hy, h', Finset.prod_insert hi, mul_assoc]

/-- For any allocation of white slots, choose two surviving exterior
readouts in L² and move every other factor to L∞. -/
theorem physicalTrace_exterior_term (t : Finset (Fin 4)) (ht : 2 ≤ t.card)
    (L : Fin 4 → E →L[ℝ] Lp ℝ 2 μ) (B : Fin 4 → E →L[ℝ] Lp ℝ ⊤ μ)
    (l : Fin 4 → E → Y → ℝ)
    (hL : ∀ a z, ⇑(L a z) =ᵐ[μ] l a z) (hB : ∀ a z, ⇑(B a z) =ᵐ[μ] l a z)
    (c : E → Lp ℝ ⊤ μ) (hc : ContDiff ℝ 2 c)
    {p q : Y → H} (hp : AEStronglyMeasurable p μ) (hq : AEStronglyMeasurable q μ)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hpM : ∀ y, ‖p y‖ ≤ M) (hqN : ∀ y, ‖q y‖ ≤ N) :
    ∃ A : PhysicalTraceSummand μ E H, A.firstWhite = p ∧ A.secondWhite = q ∧
      ∀ z, A.profile z =ᵐ[μ] fun y => (∏ a ∈ t, l a z y) * c z y := by
  have hnt : t.Nontrivial := t.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, hi, j, hj, hij⟩ := hnt
  have hj' : j ∈ t.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  obtain ⟨a, ha, hRep⟩ := physicalTrace_exterior_coefficient ((t.erase i).erase j) B l hB c hc
  refine ⟨⟨L i, L j, a, ha, p, q, hp, hq, M, N, hM, hN, hpM, hqN⟩, rfl, rfl, fun z => ?_⟩
  filter_upwards [hL i z, hL j z, hRep z] with y hy hy' he
  unfold PhysicalTraceSummand.profile
  simp only
  rw [hy, hy', he]
  calc
    _ = l i z y * (l j z y * (∏ a ∈ (t.erase i).erase j, l a z y)) * c z y := by ring
    _ = _ := by
      rw [Finset.mul_prod_erase (t.erase i) (fun a => l a z y) hj',
        Finset.mul_prod_erase t (fun a => l a z y) hi]

omit [InnerProductSpace ℝ H] in
/-- Lift any bounded quotient jet after applying its fixed continuous linear
component, such as evaluation on one or two projected basis vectors. -/
theorem physicalTrace_quotient_component
    (b : S → V) (hb : ContDiff ℝ 2 b)
    (B : ℕ → ℝ) (hB : ∀ m ≤ 2, ∀ s, ‖iteratedFDeriv ℝ m b s‖ ≤ B m)
    (κ : V →L[ℝ] ℝ) (Q : Y → E →L[ℝ] S)
    (hQMeas : AEStronglyMeasurable Q μ) {K : ℝ} (hK : 0 ≤ K) (hQ : ∀ y, ‖Q y‖ ≤ K) :
    ∃ c : E → Lp ℝ ⊤ μ, ContDiff ℝ 2 c ∧
      (∀ z, ⇑(c z) =ᵐ[μ] fun y => κ (b (Q y z))) ∧
      ∀ m ≤ 2, ∀ z, ‖iteratedFDeriv ℝ m c z‖ ≤ (‖κ‖ * B m) * K ^ m := by
  have h₀ (s : S) : ‖b s‖ ≤ B 0 := by
    simpa only [norm_iteratedFDeriv_zero] using hB 0 (by decide) s
  have hMeas (z : E) : AEStronglyMeasurable (fun y => κ (b (Q y z))) μ :=
    (κ.continuous.comp hb.continuous).comp_aestronglyMeasurable
      ((ContinuousLinearMap.apply ℝ S z).continuous.comp_aestronglyMeasurable hQMeas)
  have hLp (z : E) : MemLp (fun y => κ (b (Q y z))) ⊤ μ :=
    memLp_top_of_bound (hMeas z) _ (.of_forall fun y => (κ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (h₀ _) (norm_nonneg _)))
  let c (z : E) := (hLp z).toLp (fun y => κ (b (Q y z)))
  have hc (z : E) : ⇑(c z) =ᵐ[μ] fun y => κ (b (Q y z)) := (hLp z).coeFn_toLp
  have hJet (m : ℕ) (hm : m ≤ 2) (s : S) :
      ‖iteratedFDeriv ℝ m (κ ∘ b) s‖ ≤ ‖κ‖ * B m :=
    (κ.norm_iteratedFDeriv_comp_left hb.contDiffAt (by exact_mod_cast hm)).trans
      (mul_le_mul_of_nonneg_left (hB m hm s) (norm_nonneg _))
  obtain ⟨hCont, hPrice⟩ := physicalTrace_projectedLp_jets 2 (κ ∘ b)
    (κ.contDiff.comp hb) Q hQMeas hK hQ (fun m => ‖κ‖ * B m) hJet hc
  exact ⟨c, hCont, hc, hPrice⟩

end QG.Scalar.Fields
