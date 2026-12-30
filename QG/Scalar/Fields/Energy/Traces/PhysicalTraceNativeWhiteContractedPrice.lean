import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeWhiteQuartetPrice
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceLift

/-! The actual amplitude Hessian and its two deterministic energy derivatives. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Fields

set_option maxHeartbeats 2600000

variable {Y E H S : Type} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [CompleteSpace S]
variable {ι : Type*} [Fintype ι]

/-- The translated fit in the amplitude chart and its actual Hessian
contracted along the energy chart. The two charts are required to agree
only at the background points under consideration. The deterministic
derivatives use the energy profile even where the amplitude chart is
unavailable. The white sum remains over the whole Hilbert basis. -/
theorem physicalTrace_priced_quartet_contracted (basis : OrthonormalBasis ι ℝ S)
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
    (hM : ∀ i, (p i).price ≤ M)
    (LH : Fin 4 → H →L[ℝ] Lp ℝ 2 μ) (VH : Fin 4 → H →L[ℝ] Lp ℝ ⊤ μ)
    (hLH : ∀ i w, ⇑(LH i w) =ᵐ[μ] fun y => ⟪(p i).vector y, w⟫_ℝ)
    (hVH : ∀ i w, ⇑(VH i w) =ᵐ[μ] fun y => ⟪(p i).vector y, w⟫_ℝ)
    (U : E →L[ℝ] H →L[ℝ] H) (white : HilbertBasis ℕ ℝ H) :
    let F (w : H) := ∫ y, (∏ i, ⟪(p i).vector y, w⟫_ℝ) * β (QH y w) ∂μ
    ContDiff ℝ 2 F ∧ ∃ A : PhysicalTraceIndex ι → PhysicalTraceSummand μ E H,
      let C (z : E) := ∑ a, (A a).integral U z
      ContDiff ℝ 2 C ∧
      (∀ a, ‖(A a).left‖ ≤ KL ∧ ‖(A a).right‖ ≤ KL ∧
        (A a).firstPrice ≤ max KH M ∧ (A a).secondPrice ≤ max KH M ∧
        ∀ z n, n ≤ 2 → ‖iteratedFDeriv ℝ n (A a).coefficient z‖ ≤
          (4 * (1 + KV) * (1 + ‖z‖)) ^ 2 * ((∑ k ∈ Finset.range 5, |B k|) * (1 + K) ^ 2)) ∧
      (∀ (white : HilbertBasis ℕ ℝ H) (z : E) (w : H),
        (∀ y, Q y z = QH y w) →
        (∀ i y, l i z y = ⟪(p i).vector y, w⟫_ℝ) →
        HasSum (fun n => (4 : ℝ)⁻¹ *
          (fderiv ℝ (fderiv ℝ F) w (white n) (U z (white n)) +
            fderiv ℝ (fderiv ℝ F) w (U z (white n)) (white n) +
            fderiv ℝ (fderiv ℝ F) w (U z (white n)) (U z (white n)))) (C z)) ∧
      (∀ z, ‖C z‖ ≤ ∑ a, (A a).valuePrice U z) ∧
      (∀ z, ‖fderiv ℝ C z‖ ≤ ∑ a, (A a).slopePrice U z) ∧
      (∀ z, ‖iteratedFDeriv ℝ 2 C z‖ ≤ ∑ a, (A a).secondPriceBound U z) := by
  intro F
  let g (w : H) (y : Y) := (∏ i, ⟪(p i).vector y, w⟫_ℝ) * β (QH y w)
  have hβ₂ : ContDiff ℝ 2 β := hβ.of_le (by decide)
  obtain ⟨G, hG, hRep⟩ := physicalTrace_quartet_lift β hβ₂ B
    (fun m hm => hB m (hm.trans (by decide))) QH hQHMeas hKH hQH LH VH
    (fun i w y => ⟪(p i).vector y, w⟫_ℝ) hLH hVH
  have hg (y : Y) : ContDiff ℝ 2 (fun w => g w y) := by
    exact (contDiff_prod fun i _ => (innerSL ℝ ((p i).vector y)).contDiff).mul
      (hβ₂.comp (QH y).contDiff)
  have hI (w u v : H) := physicalTrace_integrated_hessian hG hRep (.of_forall hg) w u v
  refine ⟨(hI 0 0 0).1, ?_⟩
  obtain ⟨A, hPrice, hA⟩ := physicalTrace_priced_quartet_summands basis β hβ B hB Q hQMeas hK hQ
    QH hQHMeas hKH hQH L V l hL hV p hLNorm hVNorm hM
  have hAssembly (white : HilbertBasis ℕ ℝ H) (z : E) := physicalTrace_finite_assembly A U white z _ (hA z)
  refine ⟨A, (hAssembly white 0).1, hPrice, ?_, fun z => (hAssembly white z).2.2.1,
    fun z => (hAssembly white z).2.2.2.1, fun z => (hAssembly white z).2.2.2.2⟩
  intro white z w hQEq hlEq
  let D (y : Y) (u v : H) := fderiv ℝ (fderiv ℝ (fun w => g w y)) w v u
  have hD (y : Y) (u v : H) :
      fderiv ℝ (fderiv ℝ (fun h : H =>
        (∏ i, (l i z y + innerSL ℝ ((p i).vector y) h)) * β (Q y z + QH y h))) 0 v u = D y u v := by
    have hEq : (fun h : H =>
        (∏ i, (l i z y + innerSL ℝ ((p i).vector y) h)) * β (Q y z + QH y h)) =
        fun h => g (w + h) y := by
      funext h
      simp only [g, hlEq, hQEq, map_add, ← innerSL_apply_apply]
    rw [hEq]
    let f (h : H) := g h y
    change fderiv ℝ (fderiv ℝ (fun h => f (w + h))) 0 v u = _
    have hDf : fderiv ℝ (fun h => f (w + h)) = fun h => fderiv ℝ f (w + h) :=
      funext fun _ => fderiv_comp_add_left w
    rw [hDf, fderiv_comp_add_left w, add_zero]
  have hTerm (u v : H) : Integrable (fun y => D y u v) μ := by
    have hAE : (fun y => D y u v) =ᵐ[μ]
        fun y => ∑ a, (A a).profile z y * ⟪(A a).firstWhite y, u⟫_ℝ *
          ⟪(A a).secondWhite y, v⟫_ℝ :=
      (hA z u v).mono fun y hy => (hD y u v).symm.trans hy
    refine Integrable.congr ?_ hAE.symm
    refine integrable_finsetSum _ fun a _ => ?_
    have hp : AEStronglyMeasurable (fun y => ⟪(A a).firstWhite y, u⟫_ℝ) μ :=
      (A a).firstMeasurable.inner aestronglyMeasurable_const
    have hq : AEStronglyMeasurable (fun y => ⟪(A a).secondWhite y, v⟫_ℝ) μ :=
      (A a).secondMeasurable.inner aestronglyMeasurable_const
    have hAtom : Integrable (fun y => (A a).profile z y *
        (⟪(A a).firstWhite y, u⟫_ℝ * ⟪(A a).secondWhite y, v⟫_ℝ)) μ :=
      (registeredTrace_pair_integrable μ ((A a).left z) ((A a).right z) ((A a).coefficient z)).mul_bdd
        (hp.mul hq) (c := ((A a).firstPrice * ‖u‖) * ((A a).secondPrice * ‖v‖))
        (.of_forall fun y => by
          change ‖⟪(A a).firstWhite y, u⟫_ℝ * ⟪(A a).secondWhite y, v⟫_ℝ‖ ≤ _
          rw [norm_mul]
          exact mul_le_mul
            ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((A a).firstBound y) (norm_nonneg _)))
            ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((A a).secondBound y) (norm_nonneg _)))
            (norm_nonneg _) (mul_nonneg (A a).firstNonneg (norm_nonneg _)))
    simpa only [mul_assoc] using hAtom
  have hS := (hAssembly white z).2.1
  have hh (n : ℕ) :
      (4 : ℝ)⁻¹ * (fderiv ℝ (fderiv ℝ F) w (white n) (U z (white n)) +
        fderiv ℝ (fderiv ℝ F) w (U z (white n)) (white n) +
        fderiv ℝ (fderiv ℝ F) w (U z (white n)) (U z (white n))) =
      ∫ y, (4 : ℝ)⁻¹ *
        (D y (U z (white n)) (white n) + D y (white n) (U z (white n)) +
          D y (U z (white n)) (U z (white n))) ∂μ := by
    have hRead (u v : H) : fderiv ℝ (fderiv ℝ F) w v u = ∫ y, D y u v ∂μ := (hI w u v).2
    rw [hRead, hRead, hRead, integral_const_mul]
    rw [← integral_add (hTerm (U z (white n)) (white n)) (hTerm (white n) (U z (white n)))]
    simpa only [Pi.add_apply] using congrArg ((4 : ℝ)⁻¹ * ·)
      (integral_add ((hTerm (U z (white n)) (white n)).add (hTerm (white n) (U z (white n))))
        (hTerm (U z (white n)) (U z (white n)))).symm
  simp_rw [hh]
  simpa only [hD] using hS

end QG.Scalar.Fields
