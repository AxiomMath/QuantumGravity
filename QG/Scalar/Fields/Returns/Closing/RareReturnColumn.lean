import QG.Scalar.Fields.Returns.Closing.RareReturnWord
import QG.Scalar.Fields.Returns.Laws.RareSingle
import QG.Spectral.Powers

/-! Cancellation and energy-graph transport of the two comoving Stone columns. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

private theorem free_wave {H : Hilbert} (S : Sectors H) (h t : ℝ) (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, S.wave n ((S.fock h).free t v) k =
      character h (-t, 0) (freeTotal h k) • S.wave n v k := by
  rw [← translations_time (S.fock h) t, translations_spectral]
  exact S.charge_bounded (charBB h (-t, 0)) n v

/-- The ordinary one-particle columns of a closing pulse sum to zero after
free transport. This equality is on the full Fock space. -/
theorem rareReturn_single_cancel {H : Hilbert} (S : Sectors H)
    {h : ℝ} (hh : 0 < h) (t : ℝ) {f : Amp} (hf : Amplitude f) {a₁ a₂ : H.E}
    (h₁ : S.wave 1 a₁ =ᵐ[volume] rareSingleSector f)
    (h₂ : S.wave 1 a₂ =ᵐ[volume] rareSingleSector (-freeFlight t f))
    (h₁₀ : ∀ n, n ≠ 1 → S.wave n a₁ =ᵐ[volume] 0)
    (h₂₀ : ∀ n, n ≠ 1 → S.wave n a₂ =ᵐ[volume] 0) :
    (S.fock h).free t a₁ + a₂ = 0 := by
  apply S.ext
  intro n
  refine (S.wave_add n _ _).trans (EventuallyEq.trans ?_ (wave_zero S n).symm)
  by_cases hn : n = 1
  · subst n
    have hExp := free_wave S h t 1 (S.expVec f)
    rw [S.onFreeFlight hh t hf] at hExp
    filter_upwards [free_wave S h t 1 a₁, h₁, h₂, hExp, S.exponential hf 1,
      S.exponential (freeFlight_valid t hf) 1] with k ha₁ hf₁ hf₂ hExp hex₁ hex₂
    rw [← rareSingleSector_exponential] at hex₁ hex₂
    rw [Pi.add_apply, ha₁, hf₁, hf₂, ← hex₁, ← hExp, hex₂]
    funext i
    simp [rareSingleSector]
  · filter_upwards [free_wave S h t n a₁, h₁₀ n hn, h₂₀ n hn] with k ha₁ hf₁ hf₂
    simp only [Pi.add_apply, ha₁, hf₁, hf₂, Pi.zero_apply, smul_zero, add_zero]

variable {c : Constants} {x : Realized c}

/-- A column estimate at each kick gives the estimate on the exact exit
derivative. Free transport preserves the power graph and its norm.
Here `p₁` and `p₂` are the pair columns at their kick dates. -/
theorem rareReturn_twoKick_column_rate (w : Field x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (z : Label) (hz : Annular (amplitude c.hbar z))
    (T : ℝ) {L : ℝ} (hL : 0 < L) (j : ℝ) {v₁ v₂ : x.H.E}
    (h₁ : Graph (w.Φ (L • dilate L (amplitude c.hbar z))).operator x.o v₁)
    (h₂ : Graph (w.Φ (L • dilate L (-freeFlight T (amplitude c.hbar z)))).operator x.o v₂)
    {a₁ a₂ p₁ p₂ y₁ y₂ : x.H.E}
    (ha₁ : S.wave 1 a₁ =ᵐ[volume] rareSingleSector (amplitude c.hbar z))
    (ha₂ : S.wave 1 a₂ =ᵐ[volume] rareSingleSector (-freeFlight T (amplitude c.hbar z)))
    (ha₁₀ : ∀ n, n ≠ 1 → S.wave n a₁ =ᵐ[volume] 0)
    (ha₂₀ : ∀ n, n ≠ 1 → S.wave n a₂ =ᵐ[volume] 0)
    (he₁ : Graph (x.F.energy.power (j / 2))
      ((x.F.scaling L).symm (x.energyMap (Complex.I • v₁)) - (L : ℂ) • a₁ - p₁) y₁)
    (he₂ : Graph (x.F.energy.power (j / 2))
      ((x.F.scaling L).symm (x.energyMap (Complex.I • v₂)) - (L : ℂ) • a₂ - p₂) y₂) :
    ∃ d y : x.H.E,
      HasDerivAt (fun b : ℝ => (x.F.scaling L).symm
        (x.energyMap (exitRun w (closingPulse c T z hz) L b x.o))) d 0 ∧
      Graph (x.F.energy.power (j / 2)) (d - (x.F.free T p₁ + p₂)) y ∧
      ‖y‖ ≤ ‖y₁‖ + ‖y₂‖ := by
  let V := x.energyMap.trans (x.F.scaling L).symm
  let R := x.F.free T
  have ha : R a₁ + a₂ = 0 := by
    dsimp only [R]
    rw [hF]
    exact rareReturn_single_cancel S c.quantum T hz.1 ha₁ ha₂ ha₁₀ ha₂₀
  have hg := boundedPreserves (powerMeas (j / 2)) (forwardBB c.hbar T) he₁
  change Graph (x.F.energy.power (j / 2))
    (R (V (Complex.I • v₁) - (L : ℂ) • a₁ - p₁)) (R y₁) at hg
  refine ⟨R (V (Complex.I • v₁)) + V (Complex.I • v₂), R y₁ + y₂,
    rareReturn_twoKick_derivative w S hF z hz T hL h₁ h₂, ?_, ?_⟩
  · have hError := graphMem.mpr
      ((x.F.energy.power (j / 2)).graph.add_mem (graphMem.mp hg) (graphMem.mp he₂))
    convert hError using 1
    change R (V (Complex.I • v₁)) + V (Complex.I • v₂) - (R p₁ + p₂) =
      R (V (Complex.I • v₁) - (L : ℂ) • a₁ - p₁) +
        (V (Complex.I • v₂) - (L : ℂ) • a₂ - p₂)
    rw [map_sub R, map_sub R, map_smul R (L : ℂ) a₁]
    have hScale : (L : ℂ) • R a₁ + (L : ℂ) • a₂ = 0 := by
      rw [← smul_add, ha, smul_zero]
    rw [eq_neg_of_add_eq_zero_left hScale]
    abel
  · have hNorm : ‖R y₁‖ = ‖y₁‖ := by
      dsimp only [R]
      rw [← translations_time x.F T]
      exact (translations x.F.charge c.hbar (-T, 0)).norm_map y₁
    exact (norm_add_le _ _).trans (by rw [hNorm])

end QG.Scalar.Fields
