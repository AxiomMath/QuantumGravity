import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceFactors
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceIntegral

/-! L¹ lifting before the contraction, with the two original profiles in L². -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open private physicalTrace_exterior_coefficient from QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceFactors

variable {Y E S : Type} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- Smooth lift of the scalar translated fit into spatial L¹. The two
undifferentiated Lebesgue profiles are chosen from the full input. -/
theorem physicalTrace_quartet_lift (β : S → ℝ) (hβ : ContDiff ℝ 2 β)
    (B : ℕ → ℝ) (hB : ∀ m ≤ 2, ∀ s, ‖iteratedFDeriv ℝ m β s‖ ≤ B m)
    (Q : Y → E →L[ℝ] S) (hQMeas : AEStronglyMeasurable Q μ)
    {K : ℝ} (hK : 0 ≤ K) (hQ : ∀ y, ‖Q y‖ ≤ K)
    (L : Fin 4 → E →L[ℝ] Lp ℝ 2 μ) (V : Fin 4 → E →L[ℝ] Lp ℝ ⊤ μ)
    (l : Fin 4 → E → Y → ℝ)
    (hL : ∀ a z, ⇑(L a z) =ᵐ[μ] l a z) (hV : ∀ a z, ⇑(V a z) =ᵐ[μ] l a z) :
    ∃ G : E → Lp ℝ 1 μ, ContDiff ℝ 2 G ∧ ∀ z, ⇑(G z) =ᵐ[μ] fun y =>
      (∏ i, l i z y) * β (Q y z) := by
  obtain ⟨c, hc, hRep, _⟩ := physicalTrace_quotient_component β hβ B hB
    (ContinuousLinearMap.id ℝ ℝ) Q hQMeas hK hQ
  let t : Finset (Fin 4) := (Finset.univ.erase 0).erase 1
  obtain ⟨a, ha, hA⟩ := physicalTrace_exterior_coefficient t V l hV c hc
  let P := (mul ℝ ℝ).holderL μ 2 2 1
  let J := (mul ℝ ℝ).holderL μ 1 ⊤ 1
  let G (z : E) := J (P (L 0 z) (L 1 z)) (a z)
  have hP : ContDiff ℝ 2 (fun z => P (L 0 z) (L 1 z)) :=
    (P.contDiff.comp (L 0).contDiff).clm_apply (L 1).contDiff
  refine ⟨G, (J.contDiff.comp hP).clm_apply ha, fun z => ?_⟩
  filter_upwards [hRep z, hA z, hL 0 z, hL 1 z,
    coeFn_holder (r := 1) (mul ℝ ℝ) (L 0 z) (L 1 z),
    coeFn_holder (r := 1) (mul ℝ ℝ) (P (L 0 z) (L 1 z)) (a z)]
    with y hcy hay h₀ h₁ hpy hjy
  change (P (L 0 z) (L 1 z)) y = (L 0 z) y * (L 1 z) y at hpy
  change G z y = (P (L 0 z) (L 1 z)) y * a z y at hjy
  rw [hjy, hpy, h₀, h₁, hay, hcy]
  simp only [id_apply]
  have h₀' : (0 : Fin 4) ∈ Finset.univ := Finset.mem_univ _
  have h₁' : (1 : Fin 4) ∈ Finset.univ.erase 0 := by decide
  calc
    _ = l 0 z y * (l 1 z y * ∏ i ∈ t, l i z y) * β (Q y z) := by ring
    _ = _ := by
      dsimp only [t]
      rw [Finset.mul_prod_erase _ (fun i => l i z y) h₁',
        Finset.mul_prod_erase _ (fun i => l i z y) h₀']

end QG.Scalar.Fields
