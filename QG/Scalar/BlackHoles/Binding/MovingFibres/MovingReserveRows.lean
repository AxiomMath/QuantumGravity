import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveSum
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveReflection
import QG.Canonical.BlackHoles.MovingProduct

/-! Scale reduction and assembly of the exact moving-cell reserve. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.MovingProduct
open scoped InnerProductSpace

set_option maxHeartbeats 1200000

namespace QG.Scalar.Binding.MovingReserveRows

open private rowSpace aggregateSpace rowSpace_coe from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowProjections
open private projector_starProjection from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveSum

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {first : ℕ} {E : Cell → Hilbert} (J : ∀ a, Iso (E a) x.H)

/-- Every nonzero member of a moving cell lies in its own shifted scale. -/
def InRows (p : Body.Calibration b) (first : ℕ) : Prop :=
  ∀ a u, J a u ≠ 0 → first ≤ a.scaleIndex ∧ J a u ∈ BindingRanges.rowSpan x p a.scaleIndex true Set.univ

private abbrev scaleRow (n : ℕ) := RowProjections.row x p first n true

/-- Same-scale event separation and cross-scale closed row orthogonality
give orthogonality of the actual cell embeddings. -/
theorem inner_apart (hrow : InRows J p first) (hr : RowProjections.PairwiseRows x p first)
    (hs : ∀ ⦃a z⦄, a ≠ z → a.scaleIndex = z.scaleIndex →
      ∀ u v, ⟪J a u, J z v⟫_ℂ = 0) :
    Pairwise (fun a z => ∀ u v, ⟪J a u, J z v⟫_ℂ = 0) := by
  intro a z haz u v
  by_cases hscale : a.scaleIndex = z.scaleIndex
  · exact hs haz hscale u v
  by_cases hu : J a u = 0
  · rw [hu, inner_zero_left]
  by_cases hv : J z v = 0
  · rw [hv, inner_zero_right]
  obtain ⟨ha,hua⟩ := hrow a u hu
  obtain ⟨hz,hvz⟩ := hrow z v hv
  exact hr (i := (a.scaleIndex,true)) (j := (z.scaleIndex,true))
    (fun h => hscale (congrArg Prod.fst h)) ha hz
    _ hua _ hvz

theorem below_aggregate (hrow : InRows J p first) :
    RowProjections.aggregate x p first true * MovingReserveSum.projection J =
      MovingReserveSum.projection J := by
  apply MovingReserveSum.below _ _ (RowProjections.aggregateProjection x p first true)
  intro a u
  by_cases hzero : J a u = 0
  · simp only [hzero, map_zero]
  obtain ⟨ha,hv⟩ := hrow a u hzero
  have hrow : J a u ∈ rowSpace x p first a.scaleIndex true := by
    change J a u ∈ (rowSpace x p first a.scaleIndex true : Set x.H.E)
    rwa [rowSpace_coe x p first a.scaleIndex true ha]
  have hmem : J a u ∈ aggregateSpace x p first true :=
    Submodule.le_topologicalClosure _
      (le_iSup (fun m => rowSpace x p first m true) a.scaleIndex hrow)
  exact Submodule.starProjection_eq_self_iff.mpr hmem

private theorem row_action (hrow : InRows J p first) (hr : RowProjections.PairwiseRows x p first)
    (m : ℕ) (a : Cell) (u : (E a).E) :
    scaleRow (p := p) (first := first) m (J a u) = if m = a.scaleIndex then J a u else 0 := by
  by_cases hzero : J a u = 0
  · simp [hzero]
  obtain ⟨ha,hum⟩ := hrow a u hzero
  rw [← RowProjections.rowRange x p first a.scaleIndex ha true] at hum
  obtain ⟨w, hw⟩ := hum
  rw [← hw]
  by_cases hma : m = a.scaleIndex
  · subst m
    rw [ite_eq_left rfl]
    exact congrArg (fun P : Op x.H => P w) (RowProjections.rowProjection x p first a.scaleIndex true).2
  · rw [ite_eq_right hma]
    have h := RowProjections.rowApart x p first hr
      (i := (m,true)) (j := (a.scaleIndex,true)) (fun he => hma (congrArg Prod.fst he))
    exact congrArg (fun P : Op x.H => P w) h

/-- The reserve commutes with each full fourth-power row projection. -/
theorem scale_commutes (hrow : InRows J p first) (hr : RowProjections.PairwiseRows x p first)
    (hs : ∀ ⦃a z⦄, a ≠ z → a.scaleIndex = z.scaleIndex →
      ∀ u v, ⟪J a u, J z v⟫_ℂ = 0) (m : ℕ) :
    Commute (scaleRow (p := p) (first := first) m) (MovingReserveSum.projection J) := by
  let P := scaleRow (x := x) (p := p) (first := first) m
  have hP : IsSelfAdjoint P := (RowProjections.rowProjection x p first m true).1
  have hcell (a : Cell) : Commute P (projector (J a)) := by
    let Q := projector (J a)
    have hsQ : IsSelfAdjoint Q := by
      rw [show Q = projector (J a) from rfl, projector_starProjection J a]
      exact isSelfAdjoint_starProjection _
    have hPQ : P * Q = if m = a.scaleIndex then Q else 0 := by
      apply ContinuousLinearMap.ext
      intro v
      change P (J a ((J a).toContinuousLinearMap.adjoint v)) =
        (if m = a.scaleIndex then Q else 0) v
      rw [row_action J hrow hr]
      split_ifs <;> rfl
    have hQP := congrArg star hPQ
    rw [star_mul, hP.star_eq, hsQ.star_eq] at hQP
    change P * Q = Q * P
    rw [hPQ, hQP]
    split_ifs <;> simp only [hsQ.star_eq, star_zero]
  change P * MovingReserveSum.projection J = MovingReserveSum.projection J * P
  apply ContinuousLinearMap.ext
  intro v
  have hL := (MovingReserveSum.hasSum J (inner_apart J hrow hr hs) v).mapL P
  have hR := MovingReserveSum.hasSum J (inner_apart J hrow hr hs) (P v)
  exact (hL.congr_fun fun a => congrArg (fun U : Op x.H => U v) (hcell a).eq.symm).unique hR

variable {f : Factors x} {M : Body.Assignment f p} {C τ : ℝ} (A : ∀ a : Cell, Row M a C τ)

private abbrev embed (a : Cell) : Iso (A a).product.H x.H := (A a).attach

theorem inRows : InRows (embed A) p M.first := by
  intro a u hu
  have ha := (A a).belowStart u hu
  exact ⟨ha, (A a).shiftedRow u ha⟩

/-- Install the canonical product when the marker assignment takes exactly
the closed sum of these physical cell ranges. -/
def product (hr : RowProjections.PairwiseRows x p M.first)
    (hs : ∀ ⦃a z⦄, a ≠ z → a.scaleIndex = z.scaleIndex →
      ∀ u v, ⟪(A a).attach u, (A z).attach v⟫_ℂ = 0)
    (hC : 0 < C) (hτ : τ ∈ Set.Ioc (0 : ℝ) (1 / 2048))
    (hmoving : M.moving = MovingReserveSum.projection (embed A))
    (rev : ∀ a, (A a).product.H.E → (A a.mate).product.H.E)
    (hattach : ∀ a v, (A a.mate).attach (rev a v) = x.θ.boundary.symmetry.mate ((A a).attach v))
    (hcoeff : ∀ a v n i, ∀ᵐ z : ℝ × Space3 ∂volume, ∀ᵐ k ∂volume, ∀ σ,
      (A a.mate).product.coefficient n
        ((A a.mate).product.fibre (rev a v) z.1 (-z.2)) i (fun j => -k j) σ =
      starRingEnd ℂ ((A a).product.coefficient n ((A a).product.fibre v z.1 z.2) i k σ))
    (stage : ℕ → ℕ) (hstage : Tendsto stage atTop atTop)
    (hdigits : ∀ a, M.first ≤ a.scaleIndex → a.band.Nonempty →
      0 < stage a.scaleIndex ∧ (A a).product.digits =
        ⌊Real.exp ((4 * Real.pi - (stage a.scaleIndex : ℝ)⁻¹) * a.scale ^ 2)⌋₊) : Product M where
  priceConstant := C
  priceLoss := τ
  priceConstantPositive := hC
  priceLossRange := hτ
  row := A
  reverseInput := rev
  reverseAttached := hattach
  reverseCoefficient := hcoeff
  apart := MovingReserveSum.apart _ (inner_apart (embed A) (inRows A) hr hs)
  rangeSum v := by
    rw [hmoving]
    exact MovingReserveSum.hasSum _ (inner_apart (embed A) (inRows A) hr hs) v
  reflected a v := by
    apply MovingReserveReflection.reflected
    · exact fun u => ⟨rev a u, (hattach a u).symm⟩
    · have hm : a.mate.mate = a := by cases a; simp [Cell.mate]
      intro u
      refine ⟨hm ▸ rev a.mate u, ?_⟩
      have he (z z' : Cell) (h : z = z') (w : (A z).product.H.E) :
          (A z').attach (h ▸ w) = (A z).attach w := by
        subst z'
        rfl
      exact (hattach a.mate u).symm.trans (he _ _ hm _).symm
  stage := stage
  stages := hstage
  digits := hdigits

end QG.Scalar.Binding.MovingReserveRows
