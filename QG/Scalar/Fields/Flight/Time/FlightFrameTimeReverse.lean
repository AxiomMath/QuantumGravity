import QG.Scalar.Geometry.Flow.EinsteinTransport

/-! The reverse tangent gives the adjoint for the imaginary physical amplitude pairing. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false

theorem flight_frame_time_reverse {c : Constants} (F : EinsteinFlow c)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ d > (0:ℝ), ∃ K ≥ (1:ℝ), ∀ {x : Amp}, SmoothEnergy x → xNorm 6 x ≤ d →
    ∀ {t : ℝ}, |t| ≤ τ →
      let A := fun v => F.tangent x v t
      let B := fun v => F.tangent (F.flow x t) v (-t)
      CoreOperator c K A ∧ CoreOperator c K B ∧
      ∀ v w, AmpCore c v → AmpCore c w →
        (pairAmp (toAmp c (A v)) (toAmp c w)).im =
          (pairAmp (toAmp c v) (toAmp c (B w))).im := by
  obtain ⟨d₀, hd₀, _, ρ, hρ, _, K, hK, hInterval⟩ := F.reversible_intervals
  let d := min d₀ (ρ / τ)
  have hd : 0 < d := lt_min hd₀ (div_pos hρ hτ)
  have hτd : τ ≤ ρ / d := by
    apply (le_div_iff₀ hd).2
    rw [mul_comm]
    exact (le_div_iff₀ hτ).1 (min_le_right d₀ (ρ / τ))
  refine ⟨d, hd, K, hK, ?_⟩
  intro x hx hxNorm t ht A B
  obtain ⟨T, S, htT, htT₂, htS, htS₂, hForward, hReverse, hBack⟩ :=
    hInterval (δ := d) ⟨hd, min_le_left _ _⟩ hx hxNorm (ht.trans hτd)
  have hA : CoreOperator c K A := hForward.core hReverse hK htT htS₂ hBack
  have hB : CoreOperator c K B :=
    hReverse.core hForward hK (t := -t) (by rwa [abs_neg]) (by rwa [abs_neg])
      (by rw [neg_neg])
  refine ⟨hA, hB, ?_⟩
  intro v w hv hw
  have hInv : A (B w) =ᵐ[volume] w := by
    simpa only [neg_neg] using hReverse.inverse hForward (t := -t) (by rwa [abs_neg])
      (by rw [abs_neg]; exact htT.le) hBack hw.1
  have hAmp : toAmp c (A (B w)) =ᵐ[volume] toAmp c w :=
    hInv.mono fun k hk => by simp only [toAmp, weightedAmp, hk]
  have hPair := hForward.symplectic htT.le hv (hB.maps w hw)
  change (pairAmp (toAmp c (A v)) (toAmp c (A (B w)))).im = _ at hPair
  rw [realFrame_pair_congr Filter.EventuallyEq.rfl hAmp] at hPair
  exact hPair

end QG.Scalar.Fields
