import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceFactors

/-! Contract the four exterior readouts and one selected projected quotient. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Fields

variable {Y E H S : Type} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [CompleteSpace S]
variable {ι : Type*} [Fintype ι]

structure PhysicalTraceReadout (μ : Measure Y) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  vector : Y → H
  measurable : AEStronglyMeasurable vector μ
  price : ℝ
  price_nonneg : 0 ≤ price
  bound : ∀ y, ‖vector y‖ ≤ price

variable (basis : OrthonormalBasis ι ℝ S)

private def physicalTrace_projected_readout (Q : Y → H →L[ℝ] S)
    (hQMeas : AEStronglyMeasurable Q μ) {K : ℝ} (hK : 0 ≤ K)
    (hQ : ∀ y, ‖Q y‖ ≤ K) (a : ι) : PhysicalTraceReadout μ H where
  vector y := (Q y).adjoint (basis a)
  measurable :=
    ((ContinuousLinearMap.apply ℝ H (basis a)).continuous.comp
      ContinuousLinearMap.adjoint.toContinuousLinearEquiv.continuous).comp_aestronglyMeasurable hQMeas
  price := K
  price_nonneg := hK
  bound y := by
    have h := (Q y).adjoint.le_opNorm (basis a)
    rw [adjoint.norm_map, basis.orthonormal.norm_eq_one a, mul_one] at h
    exact h.trans (hQ y)

private def physicalTrace_survivors : PhysicalTraceIndex ι → Finset (Fin 4)
  | .inl _ => Finset.univ
  | .inr (.inl (i, _, _)) => Finset.univ.erase i
  | .inr (.inr (i, j)) => (Finset.univ.erase i).erase j

omit [Fintype ι] in
private theorem physicalTrace_survivors_card (a : PhysicalTraceIndex ι) :
    2 ≤ (physicalTrace_survivors a).card := by
  rcases a with ab | ⟨i, k, q⟩ | ⟨i, j⟩
  · simp [physicalTrace_survivors]
  · simp [physicalTrace_survivors]
  · have h := Finset.pred_card_le_card_erase (s := Finset.univ.erase i) (a := j)
    norm_num at h
    exact h

private def physicalTrace_left_slot (p : Fin 4 → PhysicalTraceReadout μ H)
    (q : ι → PhysicalTraceReadout μ H) : PhysicalTraceIndex ι → PhysicalTraceReadout μ H
  | .inl (a, _) => q a
  | .inr (.inl (i, a, b)) => if b then q a else p i
  | .inr (.inr (i, _)) => p i

private def physicalTrace_right_slot (p : Fin 4 → PhysicalTraceReadout μ H)
    (q : ι → PhysicalTraceReadout μ H) : PhysicalTraceIndex ι → PhysicalTraceReadout μ H
  | .inl (_, b) => q b
  | .inr (.inl (i, a, b)) => if b then p i else q a
  | .inr (.inr (_, j)) => p j

private def physicalTrace_quotient_jet (β : S → ℝ) (a : PhysicalTraceIndex ι) (s : S) : ℝ :=
  match a with
  | .inl (a, b) => fderiv ℝ (fderiv ℝ β) s (basis b) (basis a)
  | .inr (.inl (_, a, _)) => fderiv ℝ β s (basis a)
  | .inr (.inr (i, j)) => if j = i then 0 else β s

omit [CompleteSpace H] [CompleteSpace S] in
private theorem physicalTrace_quotient_jet_profile (β : S → ℝ) (hβ : ContDiff ℝ 4 β)
    (B : ℕ → ℝ) (hB : ∀ m ≤ 4, ∀ s, ‖iteratedFDeriv ℝ m β s‖ ≤ B m)
    (Q : Y → E →L[ℝ] S) (hQMeas : AEStronglyMeasurable Q μ)
    {K : ℝ} (hK : 0 ≤ K) (hQ : ∀ y, ‖Q y‖ ≤ K) (a : PhysicalTraceIndex ι) :
    ∃ c : E → Lp ℝ ⊤ μ, ContDiff ℝ 2 c ∧
      ∀ z, ⇑(c z) =ᵐ[μ] fun y => physicalTrace_quotient_jet basis β a (Q y z) := by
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
    obtain ⟨c, hc, hRep, _⟩ := physicalTrace_quotient_component _
      h₂ (fun m => B (m + 2)) hB₂ κ Q hQMeas hK hQ
    exact ⟨c, hc, hRep⟩
  · obtain ⟨c, hc, hRep, _⟩ := physicalTrace_quotient_component _
      (h₁.of_le (by decide)) (fun m => B (m + 1)) hB₁
      (ContinuousLinearMap.apply ℝ ℝ (basis a)) Q hQMeas hK hQ
    exact ⟨c, hc, hRep⟩
  · by_cases h : j = i
    · refine ⟨0, contDiff_const, fun z => ?_⟩
      have h' := Lp.coeFn_zero ℝ ⊤ μ
      change ⇑(0 : Lp ℝ ⊤ μ) =ᵐ[μ] fun y => physicalTrace_quotient_jet basis β (.inr (.inr (i, j))) (Q y z)
      simp only [physicalTrace_quotient_jet, ite_eq_left h]
      exact h'
    · obtain ⟨c, hc, hRep, _⟩ := physicalTrace_quotient_component β
        (hβ.of_le (by decide)) B (fun m hm => hB m (hm.trans (by decide)))
        (ContinuousLinearMap.id ℝ ℝ) Q hQMeas hK hQ
      exact ⟨c, hc, fun z => by
        simpa only [physicalTrace_quotient_jet, ite_eq_right h, Function.comp_apply, id_apply] using hRep z⟩

/-- Build the complete white-slot expansion of the actual pointwise Hessian
of one quartet. Readouts use the deterministic argument before projection. -/
theorem physicalTrace_quartet_summands (basis : OrthonormalBasis ι ℝ S)
    (β : S → ℝ) (hβ : ContDiff ℝ 4 β)
    (B : ℕ → ℝ) (hB : ∀ m ≤ 4, ∀ s, ‖iteratedFDeriv ℝ m β s‖ ≤ B m)
    (Q : Y → E →L[ℝ] S) (hQMeas : AEStronglyMeasurable Q μ)
    {K : ℝ} (hK : 0 ≤ K) (hQ : ∀ y, ‖Q y‖ ≤ K)
    (QH : Y → H →L[ℝ] S) (hQHMeas : AEStronglyMeasurable QH μ)
    {KH : ℝ} (hKH : 0 ≤ KH) (hQH : ∀ y, ‖QH y‖ ≤ KH)
    (L : Fin 4 → E →L[ℝ] Lp ℝ 2 μ) (V : Fin 4 → E →L[ℝ] Lp ℝ ⊤ μ)
    (l : Fin 4 → E → Y → ℝ)
    (hL : ∀ a z, ⇑(L a z) =ᵐ[μ] l a z) (hV : ∀ a z, ⇑(V a z) =ᵐ[μ] l a z)
    (p : Fin 4 → PhysicalTraceReadout μ H) :
    ∃ A : PhysicalTraceIndex ι → PhysicalTraceSummand μ E H,
      ∀ (z : E) (u v : H), ∀ᵐ y ∂μ,
        let F (w : H) := (∏ i, (l i z y + innerSL ℝ ((p i).vector y) w)) * β (Q y z + QH y w)
        fderiv ℝ (fderiv ℝ F) 0 v u =
          ∑ a, (A a).profile z y * ⟪(A a).firstWhite y, u⟫_ℝ * ⟪(A a).secondWhite y, v⟫_ℝ := by
  let q := physicalTrace_projected_readout basis QH hQHMeas hKH hQH
  let pu := physicalTrace_left_slot p q
  let pv := physicalTrace_right_slot p q
  have hExists (a : PhysicalTraceIndex ι) :
      ∃ A : PhysicalTraceSummand μ E H, A.firstWhite = (pu a).vector ∧ A.secondWhite = (pv a).vector ∧
        ∀ z, A.profile z =ᵐ[μ] fun y =>
          (∏ i ∈ physicalTrace_survivors a, l i z y) * physicalTrace_quotient_jet basis β a (Q y z) := by
    obtain ⟨c, hc, hRep⟩ := physicalTrace_quotient_jet_profile basis β hβ B hB Q hQMeas hK hQ a
    obtain ⟨A, hu, hv, hA⟩ := physicalTrace_exterior_term (physicalTrace_survivors a)
      (physicalTrace_survivors_card a) L V l hL hV c hc (pu a).measurable (pv a).measurable
      (pu a).price_nonneg (pv a).price_nonneg (pu a).bound (pv a).bound
    refine ⟨A, hu, hv, fun z => ?_⟩
    filter_upwards [hRep z, hA z] with y hy hAy
    rw [hAy, hy]
  choose A hU hV' hA using hExists
  refine ⟨A, fun z u v => ?_⟩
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
