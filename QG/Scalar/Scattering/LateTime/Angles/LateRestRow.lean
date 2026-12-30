import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationChart
import QG.Scalar.Scattering.LowerClock.LowerClockBandMeasurable

/-! Logarithmic first jets of the unit-rest angular row. The price is
an integral in the incident shape, so a narrow quartic band is charged
only on its actual angular support. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical.ActiveBands

variable {m l : ℕ} {δ e C : ℝ}

def lateRestCurve (K : KernelRS (2+m) (2+l)) (p : Shell (2+m)) (q : Shell (2+l))
    (i : Spins (2+m)) (j : Spins (2+l)) (y : ℝ) : ℂ :=
  ((Real.exp y ^ (m+l) : ℝ) : ℂ) * K (Real.exp y • p) (Real.exp y • q) i j

def LateRestJet (δ e C : ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ y, Real.exp y ∈ Icc δ e →
    ContDiffAt ℝ 1 f y ∧ ‖f y‖ ≤ C ∧ ‖deriv f y‖ ≤ C

def LateRestRow (K : KernelRS (2+m) (2+l)) (δ e C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ q : Shell (2+l), total q = (1,0) → (∀ a, q a ≠ 0) →
    ∃ g : Shell (2+m) → ℝ, Integrable g (occupationRestMeasure m) ∧
      (∫ p, g p ∂occupationRestMeasure m) ≤ C ∧
      ∀ᵐ p ∂occupationRestMeasure m, 0 ≤ g p ∧ OffPairPoles (2+m) (2+l) p q ∧
        ∀ i j, LateRestJet δ e (g p) (lateRestCurve K p q i j)

theorem LateRestJet.mono {δ' e' C' : ℝ} {f : ℝ → ℂ} (h : LateRestJet δ e C f)
    (hd : δ ≤ δ') (he : e' ≤ e) (hc : C ≤ C') : LateRestJet δ' e' C' f := by
  intro y hy
  obtain ⟨hs,h₁,h₂⟩ := h y ⟨hd.trans hy.1,hy.2.trans he⟩
  exact ⟨hs,h₁.trans hc,h₂.trans hc⟩

theorem LateRestRow.mono {K : KernelRS (2+m) (2+l)} (h : LateRestRow K δ e C)
    {δ' e' C' : ℝ} (hd : δ ≤ δ') (he : e' ≤ e) (hc : C ≤ C') :
    LateRestRow K δ' e' C' := by
  refine ⟨h.1.trans hc,fun q hq hn => ?_⟩
  obtain ⟨g,hi,hg,hp⟩ := h.2 q hq hn
  exact ⟨g,hi,hg.trans hc,hp.mono fun _ h => ⟨h.1,h.2.1,
    fun i j => (h.2.2 i j).mono hd he le_rfl⟩⟩

/-- One upper energy for all bands at a fixed arity, with a polynomial
bound on their sum after fixing a lower input mass. -/
def LateRestPrices (A : CollisionData) (c : Constants) (d : Data) (m l : ℕ) : Prop :=
  ∃ e > (0 : ℝ), ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1,
    ∃ F : ℕ → ℝ, Summable F ∧ (∑' j, F j) ≤ C/δ^b ∧
      ∀ j, LateRestRow (block d A c j (2+m) (2+l)) δ e (F j)

end QG.Scalar.Scattering
