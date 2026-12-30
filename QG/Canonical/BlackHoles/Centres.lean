import QG.Canonical.BlackHoles.Launch
import QG.Canonical.BlackHoles.BandGuard

/-! Volumes I and IV · Use the displaced ground in the actual field identification and both
faces of every mark. The test with (J-2)/2 expresses the factor two and the additive
margin. -/

noncomputable section
open Filter
namespace QG.Canonical.BH
open QG.ScalarModel QG.ScalarModel.BH

variable {c : Constants} {x : Realized c} {f : Factors x}
  {w : Field x} {e : Background x} {J : ℝ}

def protectedCentres (w : Field x) (e : Background x) (J : ℝ) :=
  weakMargin w e ((J - 2) / 2)

/-- One bound before the family quantifier. The scale threshold may
depend on the good family, as in the displacement test. -/
theorem protectedCentres.bound (h : protectedCentres w e J) :
    ∃ B ≥ (0 : ℝ), 2 * B + 2 < J ∧ ∀ D, GoodFamily e D → ∀ᶠ L in atTop,
      ∀ d ∈ D, ∀ k, Mark d k →
        let u := L • dilate L (toAmp c (follow e k))
        let v := x.J.symm (w.W u x.o)
        ∃ z, Amplitude z ∧
          (∀ b, Annular b → v ∈ (w.freeΦ b).operator.domain ∧
            rawMean (w.freeΦ b) v = 2 * (pairAmp z b).im) ∧
          Amplitude (weightedAmp z (frequency c)) ∧
            normAmp (weightedAmp z (frequency c))^2 ≤ B := by
  obtain ⟨δ, hδ, fam⟩ := h
  have nonneg : 0 ≤ (J - 2) / 2 - δ := by
    obtain ⟨L, atL⟩ := (fam {[]} (Or.inr ⟨[], emptyRegular e, rfl⟩)).exists
    obtain ⟨z, _, _, _, hz⟩ := atL [] rfl [] (Or.inl rfl)
    exact (sq_nonneg _).trans hz
  exact ⟨_, nonneg, by linarith, fam⟩

theorem protectedCentres.weak (h : protectedCentres w e J) : weakMargin w e J := by
  obtain ⟨B, hB, hJ, fam⟩ := h.bound
  refine ⟨J - B, by linarith, ?_⟩
  rwa [sub_sub_cancel]

theorem protectedCentres.strict (h : protectedCentres w e J) : 2 < J := by
  obtain ⟨B, hB, hJ, _⟩ := h.bound
  linarith

/-- A good sector must clear the second moment by more than one.
The converse would drop the band weights and the triple test. -/
theorem protectedCentres.coarse (h : protectedCentres w e J) (s : Schedule)
    {n : ℕ} {base : ℝ} {k : Shell n} (hs : Guard.sharp c s base J k) :
    1 < Guard.B c k := by
  linarith [h.strict, coarse_of_sharp c s k hs]

def selectorLaw (d : HighClock x f J) :=
  let g := d.data.guard
  (∀ a ≥ (0 : ℝ), g.w a = 2 + Real.log (Real.log (Real.exp (Real.exp 1) + a))) ∧
    0 ≤ g.guardOp ∧ g.guardOp ≤ g.Pg

end QG.Canonical.BH
