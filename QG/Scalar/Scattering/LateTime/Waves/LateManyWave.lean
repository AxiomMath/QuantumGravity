import QG.Scalar.Scattering.LateTime.Waves.FieldMany
import QG.Scalar.Scattering.LateTime.Waves.LatePhaseWave

/-! A regular numerator before the final free inversion. Its size
and its variation after removing the nominal phase have separate
bounds. All spatial groups have positive sign. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {n N : ℕ}
    {t E D L E' D' L' : ℝ}

/-- The support and two bounds on a coefficient in Cartesian coordinates. -/
structure LateManyProfile (c : Constants) (E D L : ℝ) {n : ℕ} (u : Sector n) : Prop where
  size : ∀ k i, ‖u k i‖ ≤ D
  support : ∀ k i, u k i ≠ 0 → ‖k‖ ≤ 1 ∧ (freeTotal c.hbar k).1 ≤ E
  lip : ∀ k l i, ‖u k i - u l i‖ ≤ L * ‖k-l‖

def LateManyRow (c : Constants) (t E D L : ℝ) {n : ℕ} (u : Sector n) : Prop :=
  ∃ f : SignedPhasePartition n → Sector n,
    (∀ p, LateManyProfile c E D L (f p)) ∧ (∀ p, ¬ FieldMany p → f p = 0) ∧
    u =ᵐ[volume] signedPhaseSector c t f

def LateManyWave (x : Realized c) (N : ℕ) (t E D L : ℝ) (u : x.H.E) : Prop :=
  finiteCount x N u ∧ ∀ n ≤ N, LateManyRow c t E D L (x.F.wave n u)

theorem LateManyProfile.mono {u : Sector n} (h : LateManyProfile c E D L u)
    (he : E ≤ E') (hd : D ≤ D') (hl : L ≤ L') : LateManyProfile c E' D' L' u :=
  ⟨fun k i => (h.size k i).trans hd, fun k i hu =>
    ⟨(h.support k i hu).1, (h.support k i hu).2.trans he⟩,
    fun k l i => (h.lip k l i).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))⟩

theorem LateManyRow.mono {u : Sector n} (h : LateManyRow c t E D L u)
    (he : E ≤ E') (hd : D ≤ D') (hl : L ≤ L') : LateManyRow c t E' D' L' u := by
  obtain ⟨f,hf,hs,hu⟩ := h
  exact ⟨f,fun p => (hf p).mono he hd hl,hs,hu⟩

theorem LateManyWave.mono {u : x.H.E} (h : LateManyWave x N t E D L u)
    (he : E ≤ E') (hd : D ≤ D') (hl : L ≤ L') : LateManyWave x N t E' D' L' u :=
  ⟨h.1,fun n hn => (h.2 n hn).mono he hd hl⟩

end QG.Scalar.Scattering
