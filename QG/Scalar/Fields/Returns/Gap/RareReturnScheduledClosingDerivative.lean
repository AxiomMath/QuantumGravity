import QG.Scalar.Fields.Returns.Gap.RareReturnScheduledClosingDates

/-! The scheduled colour bounds feed the half-order closing derivative. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- The scheduled colour estimates discharge the four colour terms in the
registered half-order opening premise, given the four surrounding-factor
estimates on the actual inputs. -/
theorem rareReturn_scheduledClosing_halfOrder_of_installation {factors : Factors x}
    (hAssigned : Assigned x factors) (hLow : Canonical.NewSupports factors)
    (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (z : Label) (hz : Annular (amplitude c.hbar z))
    (hs : ScalarOnly (amplitude c.hbar z)) (T : ℝ) (D : RareGapCut) (d : ℕ)
    (V : Fin 2 → ℝ → Unitary x.H x.H) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hfSupp : ∀ k, ‖k‖ ∉ Icc r R → amplitude c.hbar z k = 0)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) {K₁ K₂ : ℝ → ℝ}
    (hK₁ : subpower atTop id K₁ 0) (hK₂ : subpower atTop id K₂ 0)
    (hRates : RareReturnScheduledClosingColourBounds S c A B D d V r R
      (normAmp (amplitude c.hbar z)) (1/2) K₁ K₂) (C₁ C₂ : Fin 2 → ℕ → ℝ)
    (hC₁ : ∀ i, subpower atTop L (C₁ i) 0) (hC₂ : ∀ i, subpower atTop L (C₂ i) 0)
    (hInstall : ∀ᶠ n in atTop,
      let f (i : Fin 2) := if i = 0 then amplitude c.hbar z else -freeFlight T (amplitude c.hbar z)
      let g i := L n • dilate (L n) (f i)
      let X (v : x.H.E) := V 1 1 (V 0 1 v)
      let install (v : x.H.E) := (x.F.scaling (L n)).symm
        (factors.radial (factors.regular (factors.placement v)) - X v)
      (∀ (i : Fin 2) (a : x.H.E), S.wave 1 a =ᵐ[volume] rareSingleSector (g i) →
        (∀ m, m ≠ 1 → S.wave m a =ᵐ[volume] 0) →
        x.F.energy.graphBound (1/2) (install a) (C₁ i n/L n)) ∧
      (∀ (i : Fin 2) (q : x.H.E),
        Graph (((A.form (shift (g i))).quadraticPart).stoneSpectrum S B).operator S.vac q →
        let b := (((-1/c.hbar : ℝ) : ℂ) * Complex.I) • q
        x.F.energy.graphBound (1/2) (install b) (C₂ i n/L n))) :
    let hist := closingPulse c T z hz
    let hd := closingPulse_closing c T z hz
    ∃ E : ℕ → ℝ, subpower atTop L E 0 ∧ ∀ᶠ n in atTop,
      x.F.energy.graphBound (1/2)
        (rareReturn_exitDerivative w hist (L n) - rareReturn_filteredPairColumn S hist hd D (L n))
        (E n/L n) := by
  let P₁ (_ : Fin 2) n := K₁ (L n)
  let P₂ (_ : Fin 2) n := K₂ (L n)
  have hP₁ (i : Fin 2) : subpower atTop L (P₁ i) 0 :=
    fun ε hε => hL.eventually (hK₁ ε hε)
  have hP₂ (i : Fin 2) : subpower atTop L (P₂ i) 0 :=
    fun ε hε => hL.eventually (hK₂ ε hε)
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hAnn : ∀ᵐ k ∂volume, amplitude c.hbar z k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R :=
    ae_of_all _ fun k hk => not_not.mp (fun h => hk (congrFun (hfSupp k h) sc))
  have hDates := rareReturn_scheduledClosing_dates S A B D d V hz.1 hs hfSupp T hRates
  apply rareReturn_matchedClosing_halfOrder_opening w S z hz T D L hL P₁ P₂ C₁ C₂ hP₁ hP₂ hC₁ hC₂
  filter_upwards [hL.eventually hDates, hInstall] with n hDatesN hInstallN
  obtain ⟨hLarge,hM,hCut,hSingle,hShear⟩ := hDatesN
  obtain ⟨hInstallSingle,hInstallShear⟩ := hInstallN
  apply rareReturn_matchedClosing_derivative hAssigned hLow w A S B hx z hz hs T D
    (zero_lt_one.trans_le hLarge) (1/2) hr hR hAnn hM hCut V
    (fun i => P₁ i n) (fun i => P₂ i n) (fun i => C₁ i n) (fun i => C₂ i n)
  · intro i a ha ha₀
    refine ⟨?_, hInstallSingle i a ha ha₀⟩
    rw [hF]
    exact hSingle i a ha ha₀
  · intro i q hq
    refine ⟨?_, hInstallShear i q hq⟩
    rw [hF]
    exact hShear i q hq

end QG.Scalar.Fields
