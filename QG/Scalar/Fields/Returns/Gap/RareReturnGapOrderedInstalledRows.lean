import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledComparison
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledMixed

/-! Supply the priced Stone columns with the physical wave estimates.
The remaining equalities identify the actual low-occupation outputs. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private tensorScalarDescendantFactor spectator from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private tensorScalarVertexConstant from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScalarBlock
open private splitMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private installed_price_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledProduct

/-- A second column has the exact scalar return and the two possible
daughter paths into occupation three. The uniform coefficients are
chosen before the colour prefixes, annular radius and laboratory scale. -/
theorem rareReturn_ordered_secondRows_of_waves (c : Constants) (cut : ShearCut) (D : RareGapCut) :
    ∃ Creturn Cmix A₀ A₁ C₁ : ℝ,
      0 ≤ Creturn ∧ 0 ≤ Cmix ∧ 0 ≤ A₀ ∧ 0 ≤ A₁ ∧ 0 ≤ C₁ ∧
      ∀ {H : Hilbert} (S : Sectors H) (oneTwo twoThree : Fin 2 → Op H)
        (first second : Fin 2) (A B : Finset ℕ) {L R W : ℝ},
        0 < L → 0 < R → 0 ≤ W →
        (∀ n ∈ A ∪ B, gapStageWidth D (cutDyad D.first n) ≤ W) →
        ∀ (f : Lp ℂ 2 (volume : Measure Space3)),
        (∀ᵐ x ∂(volume : Measure Space3), f x ≠ 0 → ‖x‖ ≤ R/L) →
        ∀ {a : H.E},
        let pair := rareReturn_orderedRaise S 1 (oneTwo first) a
        let down := (rareReturn_orderedRaise S 1 (oneTwo second)).adjoint pair
        let up := rareReturn_orderedRaise S 2 (twoThree second) pair
        (S.wave 1 down =ᵐ[volume] fun k s =>
          if s = (fun _ => sc) then rareReturn_ordered_scalarReturn c cut D A B f (k 0, ()) else 0) →
        (∀ m, m ≠ 1 → S.wave m down =ᵐ[volume] 0) →
        (∃ mix ten : H.E, up = mix+ten ∧
          S.wave 3 mix =ᵐ[volume] rareReturn_ordered_mixedPrefixWave c cut D A B f ∧
          S.wave 3 ten =ᵐ[volume] (∑ ab ∈ A ×ˢ B,
            rareReturn_ordered_tensorShellWave c cut D ab.1 ab.2 f) ∧
          (∀ m, m ≠ 3 → S.wave m mix =ᵐ[volume] 0) ∧
          (∀ m, m ≠ 3 → S.wave m ten =ᵐ[volume] 0)) →
        let Rad := 4*R*W*(1+8*W)
        let N := (A.card*B.card : ℝ)
        let Kreturn q := (1+c.hbar*R)^q * (N*Creturn*W^8*R^2) * ‖f‖
        let Kmix q := (1+c.hbar*Rad)^q * Real.sqrt (Fintype.card (Spins 3)) *
          (N * 81 * ‖tensorScalarDescendantFactor‖ * Real.sqrt (Cmix*R^4*W^16) * ‖f‖)
        let Ktensor q := N * (‖tensorScalarDescendantFactor‖ * 9 * (1+c.hbar*Rad)^q *
          (Real.sqrt (A₀*tensorScalarVertexConstant c^2*R^4*W^14) +
            Real.sqrt (Fintype.card (Spins 3)) * Real.sqrt (A₁*C₁^2*R^4*W^14)) * ‖f‖)
        RareReturnOrderedSecondRows (S.fock (L*c.hbar)).energy S
          oneTwo twoThree a L first second Kreturn (fun q => Kmix q+Ktensor q) := by
  obtain ⟨Cr, hCr, hr⟩ := rareReturn_ordered_scalarReturn_price c cut D
  obtain ⟨Cm, hCm, hm⟩ := rareReturn_ordered_mixedPrefix_price c
  obtain ⟨A₀, A₁, C₁, hA₀, hA₁, hC₁, ht⟩ := rareReturn_ordered_tensorPrefix_price c
  refine ⟨Cr, Cm, A₀, A₁, C₁, hCr, hCm, hA₀, hA₁, hC₁, ?_⟩
  intro H S oneTwo twoThree first second A B L R W hL hR hW hwidth f hf a pair down up
    hDown hDown₀ hUp Rad N Kreturn Kmix Ktensor
  obtain ⟨mix, ten, hEq, hMix, hTen, hMix₀, hTen₀⟩ := hUp
  constructor
  · intro q hq
    exact hr S A B hL hR.le hW hq hwidth f hf hDown hDown₀
  · intro q hq
    change (S.fock (L*c.hbar)).energy.graphBound q up _
    rw [hEq]
    have hm' : (S.fock (L*c.hbar)).energy.graphBound q mix (Kmix q/L^2) :=
      hm S cut D A B hL hR hW hq hwidth f hf hMix hMix₀
    have ht' : (S.fock (L*c.hbar)).energy.graphBound q ten (Ktensor q/L^2) := by
      convert ht S cut D A B hL hR hq hwidth f hf hTen hTen₀ using 1
      dsimp only [Ktensor, N, Rad]
      ring_nf
    rw [add_div]
    exact installed_price_add hm' ht'

/-- Supply both graph orders for a shear column from the scalar
contraction and the ordered upward rows. Those row estimates include
the original spectator support. -/
theorem rareReturn_ordered_shearRows_of_waves (c : Constants) (cut : ShearCut) (D : RareGapCut) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {H : Hilbert} (S : Sectors H) (oneTwo twoThree : Fin 2 → Op H)
        (colour : Fin 2) (A : Finset ℕ) {L R Rspec W M : ℝ},
        0 < L → 0 ≤ R → 0 ≤ Rspec → 0 ≤ W →
        (∀ n ∈ A, gapStageWidth D (cutDyad D.first n) ≤ W) →
        ∀ (h : Axis → Axis → Lp ℂ 2 (splitMeasure spectator)),
        (∀ i j, ‖h i j‖ ≤ M) →
        (∀ i j, ∀ᵐ z ∂splitMeasure spectator, h i j z ≠ 0 → ‖z.1.1‖ ≤ R/L) →
        ∀ {ι : Type*} [Countable ι] (I : Finset ι) (g : ι → Spins 3 → SpinWave 3) (Q : ι → ℝ),
        (∀ i ∈ I, ∀ s, ‖g i s‖ ≤ Q i/L) →
        (∀ i ∈ I, ∀ s, ∀ᵐ k ∂volume, g i s k ≠ 0 → (∑ j, ‖k j‖) ≤ (8*W*R+Rspec)/L) →
        ∀ {b : H.E},
        let down := (rareReturn_orderedRaise S 1 (oneTwo colour)).adjoint b
        let up := rareReturn_orderedRaise S 2 (twoThree colour) b
        let F := ∑ i : Axis, ∑ j : Axis, ∑ a ∈ A,
          (rareReturn_gapMixedBlock spectator c cut D a i j).adjoint (h i j)
        (S.wave 1 down =ᵐ[volume] fun k s => if s = (fun _ => sc) then F (k 0, ()) else 0) →
        (∀ m, m ≠ 1 → S.wave m down =ᵐ[volume] 0) →
        (S.wave 3 up =ᵐ[volume] symmetrize (fun k s => (∑ i ∈ I, g i s) k)) →
        (∀ m, m ≠ 3 → S.wave m up =ᵐ[volume] 0) →
        let Kreturn q := (1+c.hbar*(4*W*R))^q * ((A.card : ℝ)*9) *
          Real.sqrt (C*W^5) * (4*W*R) * M
        let Krise q := (1+c.hbar*(8*W*R+Rspec))^q *
          (Real.sqrt (Fintype.card (Spins 3)) * ∑ i ∈ I, Q i)
        RareReturnOrderedShearRows (S.fock (L*c.hbar)).energy S
          oneTwo twoThree b L colour Kreturn Krise := by
  obtain ⟨C, hC, hc⟩ := rareReturn_ordered_shearDown_prefix c cut D
  refine ⟨C, hC, ?_⟩
  intro H S oneTwo twoThree colour A L R Rspec W M hL hR hRspec hW hwidth
    h hhNorm hh ι inst I g Q hg hs b down up F hDown hDown₀ hUp hUp₀ Kreturn Krise
  constructor
  · intro q hq
    exact hc S A hL hR hW hq hwidth h hhNorm hh hDown hDown₀
  · intro q hq
    exact rareReturn_ordered_shearUp_price S c I hL hR hRspec hW hq g Q hUp hUp₀ hg hs

end QG.Scalar.Fields
