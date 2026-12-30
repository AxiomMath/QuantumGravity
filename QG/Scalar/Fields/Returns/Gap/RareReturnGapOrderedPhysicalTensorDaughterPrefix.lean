import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalThreePrefix
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorTensor

/-! Both splits of the opened tensor daughter on each chronological
pair of shells. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private spectator unitIncident_fst_preserving tensorScalarDescendantFactor
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private tensorScalarVertexConstant from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScalarBlock
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

variable {H : Hilbert}

private def physicalTensorDaughterShell (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) : Op H :=
  rareReturn_ordered_physicalTensorScalarShell S c cut D n +
    rareReturn_ordered_physicalTensorTensorShell S c cut D n

def rareReturn_ordered_physicalTensorDaughterPrefix (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (B : Finset ℕ) : Op H :=
  ∑ n ∈ B, physicalTensorDaughterShell S c cut D n

private theorem physicalWaveAdd (S : Sectors H) {x y : H.E} {F G : Sector 3}
    (hx : S.wave 3 x =ᵐ[volume] F) (hy : S.wave 3 y =ᵐ[volume] G)
    (hx₀ : ∀ m, m ≠ 3 → S.wave m x =ᵐ[volume] 0)
    (hy₀ : ∀ m, m ≠ 3 → S.wave m y =ᵐ[volume] 0) :
    (S.wave 3 (x+y) =ᵐ[volume] F+G) ∧ ∀ m, m ≠ 3 → S.wave m (x+y) =ᵐ[volume] 0 := by
  constructor
  · filter_upwards [S.wave_add 3 x y, hx, hy] with k hk hs ht
    rw [hk]
    simp only [Pi.add_apply, hs, ht]
  · intro m hm
    filter_upwards [S.wave_add m x y, hx₀ m hm, hy₀ m hm] with k hk hs ht
    rw [hk]
    simp only [Pi.add_apply, hs, ht, Pi.zero_apply, add_zero]

/-- Assemble both tensor-daughter paths first on each shell and then
through the two finite chronological prefixes. -/
theorem rareReturn_ordered_physicalTensorDaughterPrefix_wave (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (A B : Finset ℕ) {u : H.E}
    (hu : rareReturn_orderedOccupation S 1 u = u)
    (f : Lp ℂ 2 (volume : Measure Space3))
    (hf : rareReturn_ordered_physicalSingleCoord S u =
      Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f) :
    let v := rareReturn_orderedRaise S 1 (rareReturn_ordered_physicalOpening S c cut D A) u
    let y := rareReturn_orderedRaise S 2 (rareReturn_ordered_physicalTensorDaughterPrefix S c cut D B) v
    (S.wave 3 y =ᵐ[volume] ∑ ab ∈ A ×ˢ B, rareReturn_ordered_tensorShellWave c cut D ab.1 ab.2 f) ∧
    ∀ m, m ≠ 3 → S.wave m y =ᵐ[volume] 0 := by
  apply rareReturn_ordered_physicalThreePrefix_wave S c cut D A B
    (physicalTensorDaughterShell S c cut D)
    (fun ab => rareReturn_ordered_tensorShellWave c cut D ab.1 ab.2 f) hu
  intro ab _
  obtain ⟨hx,hx₀⟩ := rareReturn_ordered_physicalTensorScalarDescendant_wave S c cut D ab.1 ab.2 u f hf
  obtain ⟨hy,hy₀⟩ := rareReturn_ordered_physicalTensorTensorDescendant_wave S c cut D ab.1 ab.2 u f hf
  simpa only [physicalTensorDaughterShell, add_apply, rareReturn_ordered_tensorShellWave] using
    (physicalWaveAdd S hx hy hx₀ hy₀)

/-- Direct tensor-daughter graph estimate on the actual physical
three-particle branch of the second Stone column. -/
theorem rareReturn_ordered_physicalTensorDaughterPrefix_price
    (c : Constants) (cut : ShearCut) (D : RareGapCut) :
    ∃ A₀ A₁ C₁ : ℝ, 0 ≤ A₀ ∧ 0 ≤ A₁ ∧ 0 ≤ C₁ ∧
      ∀ {H : Hilbert} (S : Sectors H) (A B : Finset ℕ) {L R W p : ℝ},
        0 < L → 0 < R → 0 ≤ p →
        (∀ n ∈ A ∪ B, gapStageWidth D (cutDyad D.first n) ≤ W) →
        ∀ (f : Lp ℂ 2 (volume : Measure Space3)),
        (∀ᵐ x ∂(volume : Measure Space3), f x ≠ 0 → ‖x‖ ≤ R/L) →
        ∀ {u : H.E}, rareReturn_orderedOccupation S 1 u = u →
        (S.wave 1 u =ᵐ[volume] fun k s => if s = (fun _ => sc) then f (k 0) else 0) →
        let v := rareReturn_orderedRaise S 1 (rareReturn_ordered_physicalOpening S c cut D A) u
        let y := rareReturn_orderedRaise S 2 (rareReturn_ordered_physicalTensorDaughterPrefix S c cut D B) v
        let E := 4*c.hbar*R*W*(1+8*W)
        let K := ‖tensorScalarDescendantFactor‖ * 9 * (1+E)^p *
          (Real.sqrt (A₀ * tensorScalarVertexConstant c ^ 2 * R^4 * W^14) +
            Real.sqrt (Fintype.card (Spins 3)) * Real.sqrt (A₁ * C₁^2 * R^4 * W^14)) * ‖f‖
        (S.fock (L*c.hbar)).energy.graphBound p y ((A.card*B.card : ℝ)*K/L^2) := by
  obtain ⟨A₀,A₁,C₁,hA₀,hA₁,hC₁,hprice⟩ := rareReturn_ordered_tensorPrefix_price c
  refine ⟨A₀,A₁,C₁,hA₀,hA₁,hC₁,?_⟩
  intro H S A B L R W p hL hR hp hwidth f hf u hu huWave v y E K
  obtain ⟨hw,h₀⟩ := rareReturn_ordered_physicalTensorDaughterPrefix_wave S c cut D A B hu f
    (rareReturn_ordered_physicalSingleCoord_of_wave S u f huWave)
  exact hprice S cut D A B hL hR hp hwidth f hf hw h₀

end QG.Scalar.Fields
