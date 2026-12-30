import QG.Scalar.Scattering.PairComparison.PairLowerData
import QG.Scalar.Scattering.PairComparison.PairClockEntries
import QG.Scalar.Scattering.PairComparison.PairShiftMotion
import QG.Scalar.Scattering.Collision.Mixed.SmoothMixedCollision

/-! Choose the two lower flows from the original datum retained by the
smooth collision construction. The installed spectrum may already be
indexed by the final adjusted datum. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {τ : ℝ}

theorem exists_pairLowerData (g : GeneratorLaw p A false) (h₀ : A.adjust = 0)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A) (ϑ : Cutoff) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, Nonempty (PairLowerData p A ϑ B) := by
  obtain ⟨E,hE,h⟩ := exists_pairClockInsertion p A canonicalActiveBands ϑ h₀ hA hS hrows g
  refine ⟨E,hE,fun B hB => ?_⟩
  let T := lowerClockCarrier x ϑ
  have hT := lowerClockCarrier_skew x ϑ
  obtain ⟨R,hi⟩ := h B hB T hT
  have hb : B ≤ c.mass/2 := R.bands.energy.2.le.trans (min_le_left _ _)
  obtain ⟨S,hs,hS'⟩ := exists_pairShift x ϑ hB.1 hb
  exact ⟨⟨hB.1,hb,S,pairClockFlow p A hA T hT B R.V R.skew,hs,
    R.entries hA hS hrows hT,hS',hi⟩⟩

theorem SmoothMixedCollision.pairLaw (D : SmoothMixedCollision c A τ)
    (g : GeneratorLaw p (adjusted A D.adjustment) false) : GeneratorLaw p A false := by
  unfold GeneratorLaw at g
  rw [adjusted_reference] at g
  exact g

theorem SmoothMixedCollision.pairLower (D : SmoothMixedCollision c A τ)
    (g : GeneratorLaw p (adjusted A D.adjustment) false) (h₀ : A.adjust = 0) (ϑ : Cutoff) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, Nonempty (PairLowerData p A ϑ B) := by
  obtain ⟨_,_,_,_,hrows,_⟩ := D.installation p
  exact exists_pairLowerData (D.pairLaw g) h₀ D.ratio_eq D.mark hrows ϑ

end QG.Scalar.Scattering
