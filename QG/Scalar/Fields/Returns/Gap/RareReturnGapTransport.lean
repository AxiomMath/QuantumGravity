import QG.Scalar.Fields.Returns.Closing.RareReturnPairTransport

/-! Transfer two local graph estimates for the same installed splitting map. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- Free propagation preserves the specified maximal power graph norm.
The two kick-date approximations therefore cost the sum of their bounds. -/
theorem rareReturn_gapColumn_of_openings (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)) (D : RareGapCut)
    (L p M₁ M₂ : ℝ) {a₁ a₂ p₁ p₂ : x.H.E}
    (h₁ : S.wave 2 p₁ =ᵐ[volume] rareReturn_openingPairSector c 0
      (rareGapFilter x.θ.boundary.cut.cut D L) (amplitude c.hbar z))
    (h₂ : S.wave 2 p₂ =ᵐ[volume] rareReturn_openingPairSector c 0
      (rareGapFilter x.θ.boundary.cut.cut D L) (-freeFlight T (amplitude c.hbar z)))
    (h₁₀ : ∀ n, n ≠ 2 → S.wave n p₁ =ᵐ[volume] 0)
    (h₂₀ : ∀ n, n ≠ 2 → S.wave n p₂ =ᵐ[volume] 0)
    (he₁ : x.F.energy.graphBound p (rareReturn_mapDefect x L a₁ - p₁) (M₁ / L))
    (he₂ : x.F.energy.graphBound p (rareReturn_mapDefect x L a₂ - p₂) (M₂ / L)) :
    RareReturnGapColumnEstimate x S (closingPulse c T z hz) D L T p (M₁ + M₂) a₁ a₂ := by
  let q := x.F.free T p₁ + p₂
  obtain ⟨hq, hq₀⟩ := rareReturn_openingPairSector_close S c T z hz
    0 (rareGapFilter x.θ.boundary.cut.cut D L) h₁ h₂ h₁₀ h₂₀
  have hqEq : q = (S.fock c.hbar).free T p₁ + p₂ := by dsimp only [q]; rw [hF]
  obtain ⟨y₁, hy₁, hb₁⟩ := he₁
  obtain ⟨y₂, hy₂, hb₂⟩ := he₂
  have hf₁ := boundedPreserves (powerMeas p) (forwardBB c.hbar T) hy₁
  change Graph (x.F.energy.power p)
    (x.F.free T (rareReturn_mapDefect x L a₁ - p₁)) (x.F.free T y₁) at hf₁
  refine ⟨q, hqEq.symm ▸ hq, hqEq.symm ▸ hq₀, x.F.free T y₁ + y₂, ?_, ?_⟩
  · have hsum := graphMem.mpr ((x.F.energy.power p).graph.add_mem
      (graphMem.mp hf₁) (graphMem.mp hy₂))
    convert hsum using 1
    simp only [rareReturn_twoKickMapDefect, q, map_sub]
    abel
  · calc
      _ ≤ ‖x.F.free T y₁‖ + ‖y₂‖ := norm_add_le _ _
      _ ≤ M₁/L + M₂/L := by
        rw [← translations_time x.F T, LinearIsometryEquiv.norm_map]
        exact add_le_add hb₁ hb₂
      _ = _ := (add_div _ _ _).symm

/-- Kick-date comparison with both physical filters implies the exact
realized derivative estimate in the maximal free-energy graph. -/
theorem rareReturn_filtered_derivative_of_openings (w : Field x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (D : RareGapCut) {L : ℝ} (hL : 0 < L)
    (j M₁ M₂ : ℝ) {v₁ v₂ a₁ a₂ p₁ p₂ : x.H.E}
    (hv₁ : Graph (w.Φ (L • dilate L (amplitude c.hbar z))).operator x.o v₁)
    (hv₂ : Graph (w.Φ (L • dilate L (-freeFlight T (amplitude c.hbar z)))).operator x.o v₂)
    (ha₁ : S.wave 1 a₁ =ᵐ[volume] rareSingleSector (amplitude c.hbar z))
    (ha₂ : S.wave 1 a₂ =ᵐ[volume] rareSingleSector (-freeFlight T (amplitude c.hbar z)))
    (ha₁₀ : ∀ n, n ≠ 1 → S.wave n a₁ =ᵐ[volume] 0)
    (ha₂₀ : ∀ n, n ≠ 1 → S.wave n a₂ =ᵐ[volume] 0)
    (hp₁ : S.wave 2 p₁ =ᵐ[volume] rareReturn_openingPairSector c
      (rareShearFilter x.θ.boundary.cut.cut L) (rareGapFilter x.θ.boundary.cut.cut D L)
      (amplitude c.hbar z))
    (hp₂ : S.wave 2 p₂ =ᵐ[volume] rareReturn_openingPairSector c
      (rareShearFilter x.θ.boundary.cut.cut L) (rareGapFilter x.θ.boundary.cut.cut D L)
      (-freeFlight T (amplitude c.hbar z)))
    (hp₁₀ : ∀ n, n ≠ 2 → S.wave n p₁ =ᵐ[volume] 0)
    (hp₂₀ : ∀ n, n ≠ 2 → S.wave n p₂ =ᵐ[volume] 0)
    (he₁ : x.F.energy.graphBound (j / 2)
      ((x.F.scaling L).symm (x.energyMap (Complex.I • v₁)) - (L : ℂ) • a₁ - p₁) (M₁ / L))
    (he₂ : x.F.energy.graphBound (j / 2)
      ((x.F.scaling L).symm (x.energyMap (Complex.I • v₂)) - (L : ℂ) • a₂ - p₂) (M₂ / L)) :
    let d := closingPulse c T z hz
    x.F.energy.graphBound (j / 2)
      (rareReturn_exitDerivative w d L -
        rareReturn_filteredPairColumn S d (closingPulse_closing c T z hz) D L) ((M₁ + M₂) / L) := by
  let d := closingPulse c T z hz
  let P := rareReturn_filteredPairColumn S d (closingPulse_closing c T z hz) D L
  have hP : (S.fock c.hbar).free T p₁ + p₂ = P := by
    obtain ⟨h, h₀⟩ := rareReturn_openingPairSector_close S c T z hz
      (rareShearFilter x.θ.boundary.cut.cut L) (rareGapFilter x.θ.boundary.cut.cut D L)
      hp₁ hp₂ hp₁₀ hp₂₀
    obtain ⟨hP, hP₀⟩ := rareReturn_filteredPairColumn_spec S d (closingPulse_closing c T z hz) D L
    apply S.ext
    intro n
    by_cases hn : n = 2
    · subst n
      exact h.trans hP.symm
    · exact (h₀ n hn).trans (hP₀ n hn).symm
  obtain ⟨y₁, hy₁, hb₁⟩ := he₁
  obtain ⟨y₂, hy₂, hb₂⟩ := he₂
  obtain ⟨v, y, hv, hy, hb⟩ :=
    rareReturn_twoKick_column_rate w S hF z hz T hL j hv₁ hv₂ ha₁ ha₂ ha₁₀ ha₂₀ hy₁ hy₂
  have hvEq : rareReturn_exitDerivative w d L = v := hv.deriv
  have hFreeP : x.F.free T p₁ + p₂ = P := by rw [hF, hP]
  refine ⟨y, ?_, ?_⟩
  · change Graph (x.F.energy.power (j / 2)) (rareReturn_exitDerivative w d L - P) y
    rwa [hvEq, ← hFreeP]
  · rw [add_div]
    exact hb.trans (add_le_add hb₁ hb₂)

end QG.Scalar.Fields
