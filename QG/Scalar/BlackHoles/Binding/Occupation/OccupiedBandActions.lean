import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedMateAxes
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedScalar
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSpinRead
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate

/-! Transfer the positive scalar and spin laws to the ordered reads on both clock signs. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReleasedColumn (Placement)
open QG.Canonical.ReserveFibre (spinEntry)
open scoped Classical ComplexConjugate

namespace QG.Scalar.Binding.OccupiedBandActions

set_option maxHeartbeats 800000

open GlobalTableSpectrum (floor)
open MovingCellInternal (Allowed basis)
open MovingDigitSupply (digits)
open MovingAttachmentRotation (restLift signedSpinEntry withMagnetic)
open OccupiedAnalysis (Axes bandAxes)
open OccupiedMateAxes (Positive ordered axes axes_read_mate)

private theorem cast_axes {H : Hilbert} {a : Cell} {μ₀ μ₁ : Measure Front.Fine}
    (h : μ₁ = μ₀) (D : Axes H μ₀ a) (P : ∀ μ, Axes H μ a → Prop) (hp : P μ₀ D) :
    P μ₁ (h.symm ▸ D) := by
  cases h
  exact hp

private theorem reverse_preserving {μ : Measure Front.Fine}
    (hrev : MeasurePreserving Front.reverse μ μ) :
    MeasurePreserving (fun e : Front.Fine × ℝ => (Front.reverse e.1, e.2))
      (μ.prod (volume : Measure ℝ)) (μ.prod (volume : Measure ℝ)) := by
  have hm : Measurable (fun e : Front.Fine × ℝ => (Front.reverse e.1, e.2)) :=
    hrev.measurable.prodMap measurable_id
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.prod_apply hs]
  exact hrev.lintegral_comp (measurable_measure_prodMk_left hs)

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (I : QG.Canonical.BH.Inputs B)
    (common : ∀ R, (I.released.placement R).labelMeasure = (I.released.placement (r 0)).labelMeasure)
    {n : ℕ}

local notation "labels" => (Placement.labelMeasure (I.released.placement (r 0)))
local notation "ν" => (Measure.prod labels (volume : Measure ℝ))
local notation "mate" => x.θ.boundary.symmetry.mate
local notation "sign" => x.θ.boundary.symmetry.sign

variable (G : Positive x.H (I.released.placement (r 0)).labelMeasure n)

/-- Both clock signs retain the hard scalar parity under signed-prompt reversal. -/
theorem read_sign (hrev : MeasurePreserving Front.reverse labels labels)
    (hread : ∀ j k (hfirst : floor n ≤ (Cell.mk j true false k).scaleIndex)
      (hband : (Cell.mk j true false k).band.Nonempty) (side : Bool)
      (i : Allowed (digits (Cell.mk j true false k).scaleIndex)), ∀ᵐ e ∂ν,
        sign ((G j k hfirst hband).read side (basis _ i) (Front.reverse e.1, e.2)) =
          (-1 : ℂ) ^ (if side then 8 else 9 : ℕ) • (G j k hfirst hband).read side (basis _ i) e)
    (R : ℝ) (a : Cell) (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty) :
    ∀ i : Allowed (digits a.scaleIndex),
      ∀ᵐ e ∂(I.released.placement R).labelMeasure.prod (volume : Measure ℝ),
        sign ((bandAxes I common (ordered x labels (n := n) G) R a ha).read a.parity (basis _ i)
          (Front.reverse e.1, e.2)) =
          (-1 : ℂ) ^ a.hardCount • (bandAxes I common (ordered x labels (n := n) G) R a ha).read a.parity
            (basis _ i) e := by
  refine cast_axes (common R) (ordered x labels (n := n) G {a with parity := false} rfl ha.1 ha.2)
    (fun (ρ : Measure Front.Fine) D => ∀ i : Allowed (digits a.scaleIndex), ∀ᵐ e ∂ρ.prod (volume : Measure ℝ),
      sign (D.read a.parity (basis _ i) (Front.reverse e.1, e.2)) =
        (-1 : ℂ) ^ a.hardCount • D.read a.parity (basis _ i) e) ?_
  rcases a with ⟨j, s, p, k⟩
  intro i
  cases s
  · let D := G j k ha.1 ha.2
    let N := axes x labels D
    have hm := axes_read_mate x labels D p i
    have hr := (reverse_preserving hrev).quasiMeasurePreserving.ae hm
    filter_upwards [hm, hr, hread j k ha.1 ha.2 p i] with e he hre hs
    let q := (-1 : ℂ) ^ (if p then 8 else 9 : ℕ)
    change sign (N.read p (basis _ i) (Front.reverse e.1, e.2)) = q • N.read p (basis _ i) e
    change N.read p (basis _ i) (Front.reverse e.1, e.2) =
      mate (D.read p (basis _ i) (Front.reverse e.1, e.2)) at hre
    change N.read p (basis _ i) e = mate (D.read p (basis _ i) e) at he
    rw [hre, he, ← RowSign.mate_sign x, hs]
    let M := RowMate.mateOp x.θ.boundary.symmetry
    let v := D.read p (basis _ i) e
    change M (q • v) = q • M v
    calc
      _ = conj q • M v := map_smulₛₗ M q v
      _ = _ := by simp only [q, map_pow, map_neg, map_one]
  · exact hread j k ha.1 ha.2 p i

/-- The inverse boost on the ordered read has the spin matrix of the cell's clock sign. -/
theorem read_rotate (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (hread : ∀ j k (hfirst : floor n ≤ (Cell.mk j true false k).scaleIndex)
      (hband : (Cell.mk j true false k).band.Nonempty) (side : Bool)
      (i : Allowed (digits (Cell.mk j true false k).scaleIndex)), ∀ᵐ e ∂ν,
        (x.F.boost A).symm ((G j k hfirst hband).read side (basis _ i) e) =
          ∑ l : Fin (2 * i.1.2.2.1 + 1), spinEntry (restLift A hA) i.1.2.2.1 i.1.2.2.2 l •
            (G j k hfirst hband).read side (basis _ (withMagnetic i l)) e)
    (R : ℝ) (a : Cell) (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty) :
    ∀ i : Allowed (digits a.scaleIndex),
      ∀ᵐ e ∂(I.released.placement R).labelMeasure.prod (volume : Measure ℝ),
        (x.F.boost A).symm ((bandAxes I common (ordered x labels (n := n) G) R a ha).read a.parity
          (basis _ i) e) =
          ∑ l : Fin (2 * i.1.2.2.1 + 1), signedSpinEntry a (restLift A hA) i.1.2.2.1 i.1.2.2.2 l •
            (bandAxes I common (ordered x labels (n := n) G) R a ha).read a.parity (basis _ (withMagnetic i l)) e := by
  refine cast_axes (common R) (ordered x labels (n := n) G {a with parity := false} rfl ha.1 ha.2)
    (fun (ρ : Measure Front.Fine) D => ∀ i : Allowed (digits a.scaleIndex), ∀ᵐ e ∂ρ.prod (volume : Measure ℝ),
      (x.F.boost A).symm (D.read a.parity (basis _ i) e) =
        ∑ l : Fin (2 * i.1.2.2.1 + 1), signedSpinEntry a (restLift A hA) i.1.2.2.1 i.1.2.2.2 l •
          D.read a.parity (basis _ (withMagnetic i l)) e) ?_
  rcases a with ⟨j, s, p, k⟩
  intro i
  cases s
  · let D := G j k ha.1 ha.2
    let N := axes x labels D
    let U := x.F.boost A
    have hcomm (v : x.H.E) : U.symm (mate v) = mate (U.symm v) := by
      apply U.injective
      rw [U.apply_symm_apply, ← BindingSourceMate.rotation x A hA (U.symm v), U.apply_symm_apply]
    have hmag := ae_all_iff.mpr fun l : Fin (2 * i.1.2.2.1 + 1) =>
      axes_read_mate x labels D p (withMagnetic i l)
    filter_upwards [axes_read_mate x labels D p i, hmag, hread j k ha.1 ha.2 p i]
      with e he hm hs
    let W (l : Fin (2 * i.1.2.2.1 + 1)) := spinEntry (restLift A hA) i.1.2.2.1 i.1.2.2.2 l
    change U.symm (N.read p (basis _ i) e) =
      ∑ l, conj (W l) • N.read p (basis _ (withMagnetic i l)) e
    change N.read p (basis _ i) e = mate (D.read p (basis _ i) e) at he
    change ∀ l, N.read p (basis _ (withMagnetic i l)) e = mate (D.read p (basis _ (withMagnetic i l)) e) at hm
    change U.symm (D.read p (basis _ i) e) = ∑ l, W l • D.read p (basis _ (withMagnetic i l)) e at hs
    rw [he, hcomm, hs]
    let M := RowMate.mateOp x.θ.boundary.symmetry
    let v (l : Fin (2 * i.1.2.2.1 + 1)) := D.read p (basis _ (withMagnetic i l)) e
    change M (∑ l, W l • v l) = ∑ l, conj (W l) • N.read p (basis _ (withMagnetic i l)) e
    refine (map_sum M _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
    exact (map_smulₛₗ M (W l) (v l)).trans (congrArg (conj (W l) • ·) (hm l).symm)
  · exact hread j k ha.1 ha.2 p i

/-- The physical mate relation survives transport to any release placement. -/
theorem read_mate (R : ℝ) (a : Cell) (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty) (side : Bool)
    (i : Allowed (digits a.scaleIndex)) :
    ∀ᵐ e ∂(I.released.placement R).labelMeasure.prod (volume : Measure ℝ),
      (bandAxes I common (ordered x labels (n := n) G) R a.mate ha).read side (basis _ i) e =
        mate ((bandAxes I common (ordered x labels (n := n) G) R a ha).read side (basis _ i) e) := by
  let D := ordered x labels (n := n) G {a with parity := false} rfl ha.1 ha.2
  let N := ordered x labels (n := n) G {a.mate with parity := false} rfl ha.1 ha.2
  refine Eq.rec (motive := fun ρ h =>
    let D' : Axes x.H ρ {a with parity := false} := h ▸ D
    let N' : Axes x.H ρ {a.mate with parity := false} := h ▸ N
    ∀ᵐ e ∂ρ.prod (volume : Measure ℝ), N'.read side (basis _ i) e = mate (D'.read side (basis _ i) e))
    ?_ (common R).symm
  exact OccupiedMateAxes.ordered_read_mate x labels G a ha.1 ha.2 side i

end QG.Scalar.Binding.OccupiedBandActions
