import QG.Scalar.Fields.Flight.Ward.FlightFrameWardFractions

/-! A time frequency far below the characteristic ray needs the
lower shell test only when the carrier misses on the low side.
The two original frequency ranges hold at every carrier width. -/

noncomputable section

namespace QG.Scalar.Fields

open Records Set

set_option autoImplicit false

def FlightFrameWardBand (δ T : ℝ) (k : ℤ) (s l : ℝ) : Prop :=
  (0 ≤ k ∨ |dialCenteredFreq T k| < δ*(1+s^2)) ∨
    1+s^2 < δ*|dialCenteredFreq T k| ∧ l^2 ≤ 4*(s^2+10)

theorem flight_frame_ward_band {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) :
    ∃ δ > (0:ℝ), ∃ K : Set (ℝ × ℝ), IsCompact K ∧
      (∀ q ∈ K, ∀ d : ℝ, ε ≤ d → d ≤ M → q.2 + q.1*d ≠ 0) ∧
      ∀ {T l s : ℝ}, 0 < T → 2 ≤ l → s^2 ≤ 3*l^2 + 10 →
        ∀ k : ℤ, FlightFrameWardBand δ T k s l →
        let w := dialCenteredFreq T k
        let D := l^2 + |w|
        (l^2/D, w/D) ∈ K ∧ 0 < D ∧
        ∀ d : ℝ, w + l^2*d = D * (w/D + l^2/D*d) := by
  obtain ⟨δ,hδ,K,hK,away,test⟩ := flight_frame_ward_fractions hε hM
  refine ⟨δ,hδ,K,hK,away,?_⟩
  intro T l s hT hl hs k hk
  by_cases h : l^2 ≤ 4*(s^2+10)
  · apply test hT hl hs h k
    rcases hk with (hk|hk)|hk
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk.1)
  have hll : l^2 ≤ 3*l^2+10 := by linarith only [sq_nonneg l]
  apply test hT hl hll (by linarith only [sq_nonneg l]) k
  rcases hk.resolve_right (fun q => h q.2) with hk|hk
  · exact Or.inl hk
  · have hsl : s^2 ≤ l^2 := by linarith only [h,sq_nonneg s]
    exact Or.inr (Or.inl (hk.trans_le
      (mul_le_mul_of_nonneg_left (add_le_add_right hsl _) hδ.le)))

end QG.Scalar.Fields
