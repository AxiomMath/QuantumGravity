import QG.Scalar.Fields.Returns.Gap.RareReturnScheduledClosingBoundary

/-! Uniform majorants for the rows on the actual scheduled colour prefixes. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private cutDyad gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapWidth_pos from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
open private tensorScalarDescendantFactor from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private tensorScalarVertexConstant from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScalarBlock
open private mixedShearPrice vertexShearPrice from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalShearPrices
open private radialSubpower_const radialSubpower_mul radialSubpower_rpow
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add freePrice_nat from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

private theorem scheduledClosing_card (d M : ℕ) (i : Fin 2) :
    ((wickVertexDyadic_colourBlockPrefix d i M).card : ℝ) ≤ (M : ℝ)^2 := by
  have h := Finset.card_le_card (s := wickVertexDyadic_colourBlockPrefix d i M)
    (t := Finset.range (M^2)) fun n hn => Finset.mem_range.mpr
      ((Nat.le_add_left n d).trans_lt (Nat.sqrt_lt'.mp (wickVertexDyadic_mem_colourBlockPrefix.mp hn).1))
  rw [Finset.card_range] at h
  exact_mod_cast h

private def scheduledClosing_singlePrice (c : Constants) (Cr Cm Ca Cb Ct R p W N F : ℝ) : ℝ :=
  let rad := 4*R*W*(1+8*W)
  (1+c.hbar*R)^p * (N*Cr*W^8*R^2) * F +
    ((1+c.hbar*rad)^p * Real.sqrt (Fintype.card (Spins 3)) *
      (N * 81 * ‖tensorScalarDescendantFactor‖ * Real.sqrt (Cm*R^4*W^16) * F) +
    N * (‖tensorScalarDescendantFactor‖ * 9 * (1+c.hbar*rad)^p *
      (Real.sqrt (Ca*tensorScalarVertexConstant c^2*R^4*W^14) +
        Real.sqrt (Fintype.card (Spins 3)) * Real.sqrt (Cb*Ct^2*R^4*W^14)) * F))

private def scheduledClosing_shearSummand (c : Constants) (Cs Cst w radS b : ℝ) : ℝ :=
  ‖(2 * Real.sqrt 3 : ℂ)‖ *
    (mixedShearPrice Cs w radS b +
      9*vertexShearPrice (tensorScalarVertexConstant c) w radS b +
      9*vertexShearPrice Cst w radS b)

private def scheduledClosing_shearPrice (c : Constants) (Cd p W radS N b sum : ℝ) : ℝ :=
  (1+c.hbar*(4*W*radS))^p * (N*9) *
      Real.sqrt (Cd*W^5) * (4*W*radS) * (Real.sqrt 2 * b) +
    (1+c.hbar*(8*W*radS+radS))^p *
      (Real.sqrt (Fintype.card (Spins 3)) * sum)

private theorem scheduledClosing_rpow {F : ℝ → ℝ} {p : ℝ} (hF : subpower atTop id F 0)
    (hp : 0 ≤ p) (h₀ : ∀ L, 0 ≤ F L) : subpower atTop id (fun L => (F L)^p) 0 :=
  radialSubpower_rpow hp hF (Eventually.of_forall h₀)

private theorem scheduledClosing_sqrt {F : ℝ → ℝ} (hF : subpower atTop id F 0)
    (h₀ : ∀ L, 0 ≤ F L) : subpower atTop id (fun L => Real.sqrt (F L)) 0 := by
  simp only [Real.sqrt_eq_rpow]
  exact scheduledClosing_rpow hF (by norm_num) h₀

/-- One subpower bound dominates each of the three chronological
single rows, uniformly over both fixed-annulus inputs. -/
theorem rareReturn_scheduledClosing_single_prices (c : Constants) (d : ℕ)
    {Cr Cm Ca Cb Ct R p B : ℝ} (hCr : 0 ≤ Cr) (hCm : 0 ≤ Cm)
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hR : 0 ≤ R) (hp : 0 ≤ p) :
    ∃ K : ℝ → ℝ, subpower atTop id K 0 ∧
      ∀ L (i j : Fin 2) {F : ℝ}, 0 ≤ F → F ≤ B →
        let M := rareReturn_scheduledClosingBoundary d L
        let W := rareReturn_scheduledClosingWidth d L
        let P i := wickVertexDyadic_colourBlockPrefix d i M
        scheduledClosing_singlePrice c Cr Cm Ca Cb Ct R p W
          ((P i).card*(P j).card : ℝ) F ≤ K L := by
  let W := rareReturn_scheduledClosingWidth d
  let A L := (rareReturn_scheduledClosingBoundary d L : ℝ)^2
  let K L := scheduledClosing_singlePrice c Cr Cm Ca Cb Ct R p (W L) (A L*A L) B
  have hW₀ (L : ℝ) : 0 ≤ W L := by unfold W rareReturn_scheduledClosingWidth; positivity
  have hA₀ (L : ℝ) : 0 ≤ A L := by unfold A; positivity
  have hc : 0 ≤ c.hbar := c.quantum.le
  obtain ⟨hA,hW⟩ := rareReturn_scheduledClosing_width_subpower d
  change subpower atTop id A 0 at hA
  change subpower atTop id W 0 at hW
  refine ⟨K, ?_, ?_⟩
  · dsimp only [K, scheduledClosing_singlePrice]
    repeat' first
      | assumption
      | apply radialSubpower_const
      | apply freePrice_add
      | apply radialSubpower_mul
      | apply freePrice_nat
      | apply scheduledClosing_rpow
      | apply scheduledClosing_sqrt
      | intro L; positivity [hW₀ L, hA₀ L]
  · intro L i j F hF hFB M W' P
    have hi : ((P i).card : ℝ) ≤ A L := scheduledClosing_card d M i
    have hj : ((P j).card : ℝ) ≤ A L := scheduledClosing_card d M j
    have hW' : 0 ≤ W' := hW₀ L
    change scheduledClosing_singlePrice c Cr Cm Ca Cb Ct R p (W L)
        ((P i).card*(P j).card : ℝ) F ≤ K L
    dsimp only [K, scheduledClosing_singlePrice]
    gcongr

/-- One subpower bound dominates both chronological shear rows, including
the sum with the actual width of each shell on the common prefix. -/
theorem rareReturn_scheduledClosing_shear_prices (c : Constants) (D : RareGapCut) (d : ℕ)
    {Cd Cs Cst r R p : ℝ} (hCd : 0 ≤ Cd) (hCs : 0 ≤ Cs)
    (hr : 0 < r) (hR : 0 ≤ R) (hp : 0 ≤ p)
    {B : ℝ → ℝ} (hB : subpower atTop id B 0) :
    ∃ K : ℝ → ℝ, subpower atTop id K 0 ∧
      ∀ L (i : Fin 2) {b : ℝ}, 0 ≤ b → b ≤ B L →
        let M := rareReturn_scheduledClosingBoundary d L
        let W := rareReturn_scheduledClosingWidth d L
        let P := wickVertexDyadic_colourBlockPrefix d i M
        let w n := gapStageWidth D (cutDyad D.first n)
        let radS := 2*(1+R)*rareReturn_annularLog r L
        (∀ n ∈ P, w n ≤ W) →
        scheduledClosing_shearPrice c Cd p W radS (P.card : ℝ) b
          (∑ n ∈ P, scheduledClosing_shearSummand c Cs Cst (w n) radS b) ≤ K L := by
  let W := rareReturn_scheduledClosingWidth d
  let A L := (rareReturn_scheduledClosingBoundary d L : ℝ)^2
  let radS L := 2*(1+R)*rareReturn_annularLog r L
  let K L := scheduledClosing_shearPrice c Cd p (W L) (radS L) (A L) |B L|
    (A L * scheduledClosing_shearSummand c Cs Cst (W L) (radS L) |B L|)
  have hW₀ (L : ℝ) : 0 ≤ W L := by unfold W rareReturn_scheduledClosingWidth; positivity
  have hA₀ (L : ℝ) : 0 ≤ A L := by unfold A; positivity
  have hS₀ (L : ℝ) : 0 ≤ radS L := by
    have hlog : 0 ≤ rareReturn_annularLog r L := zero_le_one.trans (le_max_left _ _)
    dsimp only [radS]
    positivity
  have hc : 0 ≤ c.hbar := c.quantum.le
  obtain ⟨hA,hW⟩ := rareReturn_scheduledClosing_width_subpower d
  change subpower atTop id A 0 at hA
  change subpower atTop id W 0 at hW
  have hS : subpower atTop id radS 0 :=
    radialSubpower_mul (radialSubpower_const _) (rareReturn_scheduledClosing_annularLog_subpower hr)
  have hBa : subpower atTop id (fun L => |B L|) 0 := by
    intro ε hε
    simpa only [abs_abs] using hB ε hε
  refine ⟨K, ?_, ?_⟩
  · dsimp only [K, scheduledClosing_shearPrice, scheduledClosing_shearSummand,
      mixedShearPrice, vertexShearPrice]
    repeat' first
      | assumption
      | apply radialSubpower_const
      | apply freePrice_add
      | apply radialSubpower_mul
      | apply freePrice_nat
      | apply scheduledClosing_rpow
      | apply scheduledClosing_sqrt
      | intro L; positivity [hW₀ L, hA₀ L, hS₀ L, Real.pi_pos]
  · intro L i b hb hB' M W' P w radS' hw
    have hW' : 0 ≤ W' := hW₀ L
    have hS' : 0 ≤ radS' := hS₀ L
    have hb' : b ≤ |B L| := hB'.trans (le_abs_self _)
    have hcard : (P.card : ℝ) ≤ A L := scheduledClosing_card d M i
    let Q := scheduledClosing_shearSummand c Cs Cst W' radS' |B L|
    have hQ : 0 ≤ Q := by
      dsimp only [Q, scheduledClosing_shearSummand, mixedShearPrice, vertexShearPrice]
      positivity
    have hSum : (∑ n ∈ P, scheduledClosing_shearSummand c Cs Cst (w n) radS' b) ≤ A L * Q := by
      calc
        _ ≤ ∑ _ ∈ P, Q := Finset.sum_le_sum fun n hn => by
          have hn₀ : 0 ≤ w n := (gapWidth_pos _ _).le
          have hnW := hw n hn
          dsimp only [Q, scheduledClosing_shearSummand, mixedShearPrice, vertexShearPrice]
          gcongr
        _ = (P.card : ℝ) * Q := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard hQ
    change scheduledClosing_shearPrice c Cd p (W L) (radS L) (P.card : ℝ) b
        (∑ n ∈ P, scheduledClosing_shearSummand c Cs Cst (w n) (radS L) b) ≤ K L
    dsimp only [K, scheduledClosing_shearPrice]
    gcongr

end QG.Scalar.Fields
