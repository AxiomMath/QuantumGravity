import QG.Scalar.Fields.Probes.Moments.ResponseGraphCore
import QG.Scalar.Fields.Probes.Moments.ResponseBandLimit

/-! The response limit from bounds on the actual signed Stone insertions
and centered second forms. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition

variable {c : Constants} {x : Realized c}

/-- The same-dilation slope domain can be supplied on finite incident
bands, uniformly in the band width. The constants can depend on the
fixed scale and finite experiment. -/
def ResponseFiniteBandStoneBounds (w : Field x) (s : TestsAtMarks) (L C : ℝ) : Prop :=
  ∀ (front rear : List (ResponseLetter x)) (f : Amp),
    responseExperimentLetters w L s = front ++ Sum.inr f :: rear →
    ∀ (n : ℕ) (v z : x.H.E), x.F.energy.P (band freq n) v = v →
    Graph (x.F.energy.power (23 / 15)) v z →
    ∃ d, Graph (w.Φ f).operator (responseWordUnitary w 0 rear v) d ∧ ‖d‖ ≤ C * ‖z‖

/-- On every fixed marked experiment the actual one-insertion bounds give
the same-scale slope and the two large-strength slope estimates used by
the endpoint theorem. The low incident comparison and the two centered
second forms on the remaining bands are explicit finite-law inputs. -/
theorem response_of_physical_insertions (w : Field x) (e : Canonical.Background x)
    (S : Boson.Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hFixed : ∀ s, FixedList s → ∀ L : ℝ, 1 ≤ L → ∃ C ≥ (0 : ℝ),
      ResponseFiniteBandStoneBounds w s L C)
    (h : ∀ s, FixedList s → ∀ L b, SmallSignal L b →
      let D (l : ℝ) (v : x.H.E) := deriv (fun r => quantumResponse w s l r v) 0
      ∃ (δ : ℕ → ℝ) (q₁ q₂ C₁ C₂ M₁ M₂ : ℝ),
        Tendsto δ atTop (𝓝 0) ∧
        0 ≤ q₁ ∧ 0 ≤ q₂ ∧ q₂ ≤ 46 / 15 ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
        ∀ᶠ n in atTop, 0 ≤ δ n ∧
          (∀ v z : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ≤ (L n) ^ (9 / 10 : ℝ)) →
            Graph (x.F.energy.power (46 / 15)) v z →
            ‖Canonical.residual w e s D (L n) (b n) v‖ ≤ δ n * ‖z‖) ∧
          (1 / L n ≤ |b n| → ∀ v y : x.H.E,
            (∀ᵐ r ∂x.F.energy.law v, r ≤ L n) →
            v ∈ (x.F.energy.power (23 / 15)).domain →
            Graph (x.F.energy.power q₁) (x.F.scaling (L n) v) y →
            ResponseWordInsertionBound w v (C₁ * (L n) ^ (3 / 2 : ℝ) * ‖y‖)
              (responseExperimentLetters w (L n) s)) ∧
          (1 / L n ≤ |b n| → ∀ v y : x.H.E,
            (∀ᵐ r ∂x.F.energy.law v, L n ≤ r) →
            v ∈ (x.F.energy.power (23 / 15)).domain →
            Graph (x.F.energy.power q₂) (x.F.scaling (L n) v) y →
            ResponseWordInsertionBound w v (C₂ * (L n) ^ (23 / 15 : ℝ) * ‖y‖)
              (responseExperimentLetters w (L n) s)) ∧
          (|b n| < 1 / L n → ∀ a v z : x.H.E,
            (∀ᵐ r ∂x.F.energy.law v, r ∈ Ioc ((L n) ^ (9 / 10 : ℝ)) (L n)) →
            Graph (x.F.energy.power (46 / 15)) v z →
            ResponseSecondFormBound w e s (L n) (b n) a v
              (M₁ * (L n) ^ (5 / 2 : ℝ) * ‖a‖ * ‖v‖)) ∧
          (|b n| < 1 / L n → ∀ a v z : x.H.E,
            (∀ᵐ r ∂x.F.energy.law v, L n < r) →
            Graph (x.F.energy.power (46 / 15)) v z →
            ResponseSecondFormBound w e s (L n) (b n) a v (M₂ * ‖a‖ * ‖z‖))) :
    Canonical.Response w e := by
  apply response_of_physical_bands w e S hF
  intro s hs
  let D (l : ℝ) (v : x.H.E) := deriv (fun r => quantumResponse w s l r v) 0
  let K : ℝ := ((s.map fun a => 4 * a.1.length + 1).sum + 2 : ℕ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  refine ⟨D, ?_, ?_⟩
  · intro L hL
    obtain ⟨C, hC, hInsert⟩ := hFixed s hs L hL
    exact (responseSlope_of_finiteBandInsertions w s (zero_lt_one.trans_le hL) hC hInsert).1
  · intro L b hSmall
    obtain ⟨δ, q₁, q₂, C₁, C₂, M₁, M₂, hδ, hq₁, hq₂, hq₂', hC₁, hC₂, hM₁, hM₂, hBand⟩ :=
      h s hs L b hSmall
    refine ⟨δ, q₁, q₂, K * C₁, K * C₂, M₁, M₂, hδ, hq₁, hq₂, hq₂',
      mul_nonneg hK hC₁, mul_nonneg hK hC₂, hM₁, hM₂, ?_⟩
    filter_upwards [hBand, hSmall.1.eventually (eventually_ge_atTop (1 : ℝ))] with n hn hLn
    obtain ⟨hn, hLow, hMid, hHigh, hSecondMid, hSecondHigh⟩ := hn
    have hLpos := zero_lt_one.trans_le hLn
    refine ⟨hn, hLow, ?_, ?_, hSecondMid, hSecondHigh⟩
    · intro hb v y hv hDom hy
      have hC : 0 ≤ C₁ * (L n) ^ (3 / 2 : ℝ) * ‖y‖ := by positivity
      have hD := responseSlope_norm_le_of_wordInsertions w hLpos s v hC (hMid hb v y hv hDom hy)
      simpa only [D, responseExperimentLetters_length, K, mul_assoc] using hD
    · intro hb v y hv hDom hy
      have hC : 0 ≤ C₂ * (L n) ^ (23 / 15 : ℝ) * ‖y‖ := by positivity
      have hD := responseSlope_norm_le_of_wordInsertions w hLpos s v hC (hHigh hb v y hv hDom hy)
      simpa only [D, responseExperimentLetters_length, K, mul_assoc] using hD

end QG.Scalar.Fields
