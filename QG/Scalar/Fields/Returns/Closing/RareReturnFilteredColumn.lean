import QG.Scalar.Fields.Returns.Closing.RareReturnExpansion
import QG.Scalar.Fields.Returns.Closing.RareReturnKickPower

/-! The certified Rare conclusion from the two physical estimates on the
actual exit derivative and the remaining nonlinear column. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Filter MeasureTheory
open scoped Topology

variable {c : Constants} {x : Realized c}

def rareReturn_exitDerivative (w : Field x) (d : History) (L : ℝ) : x.H.E :=
  deriv (fun b : ℝ => (x.F.scaling L).symm (x.energyMap (exitRun w d L b x.o))) 0

/-- The derivative in the Rare interface is the sum of the two actual
Stone columns with the installed wait transported to the signed free wait. -/
theorem rareReturn_exitDerivative_stone {f : Factors x} (hAssigned : Assigned x f)
    (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (z : Label) (hz : Annular (amplitude c.hbar z))
    (T : ℝ) {L : ℝ} (hL : 0 < L) :
    let f₁ := L • dilate L (amplitude c.hbar z)
    let f₂ := L • dilate L (-freeFlight T (amplitude c.hbar z))
    let V := x.energyMap.trans (x.F.scaling L).symm
    ∃ u v : x.H.E, Graph (w.Φ f₁).operator x.o u ∧ Graph (w.Φ f₂).operator x.o v ∧
      rareReturn_exitDerivative w (closingPulse c T z hz) L =
        x.F.free T (V (Complex.I • u)) + V (Complex.I • v) := by
  obtain ⟨u, v, hu, hv, hd⟩ :=
    rareReturn_twoKick_derivative_of_assigned hAssigned w A S B hx z hz T hL
  exact ⟨u, v, hu, hv, hd.deriv⟩

private theorem filteredPair_exists (S : Sectors x.H) (d : History) (hd : closing c d)
    (D : RareGapCut) (L : ℝ) :
    ∃ u : x.H.E,
      (S.wave 2 u =ᵐ[volume] filteredRarePairSector c d
        (rareShearFilter x.θ.boundary.cut.cut L) (rareGapFilter x.θ.boundary.cut.cut D L)) ∧
      ∀ m, m ≠ 2 → S.wave m u =ᵐ[volume] 0 :=
  exists_filteredRarePairVector S c d hd
    (rareShearFilter_measurable _ _) (rareGapFilter_measurable _ _ _)
    (ae_of_all _ (rareShearFilter_contract _ _)) (ae_of_all _ (rareGapFilter_contract _ _ _))

/-- The two specified filters determine a unique vector on the given carrier. -/
def rareReturn_filteredPairColumn (S : Sectors x.H) (d : History) (hd : closing c d)
    (D : RareGapCut) (L : ℝ) : x.H.E :=
  (filteredPair_exists S d hd D L).choose

theorem rareReturn_filteredPairColumn_spec (S : Sectors x.H) (d : History) (hd : closing c d)
    (D : RareGapCut) (L : ℝ) :
    (S.wave 2 (rareReturn_filteredPairColumn S d hd D L) =ᵐ[volume]
      filteredRarePairSector c d (rareShearFilter x.θ.boundary.cut.cut L)
        (rareGapFilter x.θ.boundary.cut.cut D L)) ∧
    ∀ m, m ≠ 2 → S.wave m (rareReturn_filteredPairColumn S d hd D L) =ᵐ[volume] 0 :=
  (filteredPair_exists S d hd D L).choose_spec

private theorem subpower_zero_add {L F G : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hF : subpower atTop L F 0) (hG : subpower atTop L G 0) :
    subpower atTop L (fun n => |F n| + |G n|) 0 := by
  intro ε hε
  have h₂ : 0 < ε/2 := half_pos hε
  filter_upwards [hL.eventually (eventually_ge_atTop 1), hF (ε/2) h₂, hG (ε/2) h₂,
    ((tendsto_rpow_atTop h₂).comp hL).eventually_ge_atTop 2] with n hLn hFn hGn hLn₂
  have hpos : 0 < L n := zero_lt_one.trans_le hLn
  have hs : 0 ≤ |F n| + |G n| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [abs_of_nonneg hs, zero_add]
  have he : (L n)^(ε/2) * (L n)^(ε/2) = (L n)^ε := by
    rw [← Real.rpow_add hpos, show ε/2+ε/2 = ε by ring]
  rw [zero_add] at hFn hGn
  calc
    _ ≤ (L n)^(ε/2) + (L n)^(ε/2) := add_le_add hFn hGn
    _ = 2 * (L n)^(ε/2) := by ring
    _ ≤ _ := he ▸ mul_le_mul_of_nonneg_right hLn₂ (Real.rpow_nonneg hpos.le _)

set_option maxHeartbeats 1300000 in
/-- The Rare field for the exact two-kick list follows from two separately
specified physical estimates. The first identifies the actual derivative
with the canonical filtered pair. The second subtracts that derivative
and the exact nonlinear canonical single from the physical exit. -/
theorem rare_of_twoKick_derivative_and_nonlinear_remainder
    (w : Field x) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (e : Canonical.Background x) (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    (D : RareGapCut) {r : Amp} (hr : Canonical.ReturnWave e (closingPulse c T z hz) r)
    (L b : ℕ → ℝ) (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop (𝓝 0))
    (hPair :
      let d := closingPulse c T z hz
      let hd := closingPulse_closing c T z hz
      ∀ j ∈ Set.Ico (0 : ℝ) 1, ∃ E : ℕ → ℝ, subpower atTop L E 0 ∧
        ∀ᶠ n in atTop,
          x.F.energy.graphBound (j/2)
            (rareReturn_exitDerivative w d (L n) - rareReturn_filteredPairColumn S d hd D (L n))
            (E n / L n))
    (hNonlinear :
      let d := closingPulse c T z hz
      ∀ j ∈ Set.Ico (0 : ℝ) 1, ∃ (C : ℝ) (E : ℕ → ℝ), subpower atTop L E 0 ∧
        ∀ᶠ n in atTop, ∃ v₀ q : ℂ, ‖q‖ = 1 ∧ ∃ u₁ y : x.H.E,
          (S.wave 1 u₁ =ᵐ[volume]
            rareSingleSector (L n • toAmp c (Canonical.follow e (scaled (b n) d)))) ∧
          (∀ m, m ≠ 1 → S.wave m u₁ =ᵐ[volume] 0) ∧
          let V := (x.F.scaling (L n)).symm (x.energyMap (exitRun w d (L n) (b n) x.o))
          let s := countScale L b n
          Graph (x.F.energy.power (j/2))
            (q • V - v₀ • x.F.o - (u₁ + (b n : ℂ) • rareReturn_exitDerivative w d (L n))) y ∧
          ‖y‖ ≤ C * s^2 + E n * (|b n| / L n + b n^2 + |b n| * s)) :
    Rare w (closingPulse c T z hz) r L b := by
  let d := closingPulse c T z hz
  let hd := closingPulse_closing c T z hz
  apply rare_of_twoKick_filtered_remainder w S hF e T z hz D hr L b hsmall hs
  intro d' cut' j hj
  obtain ⟨P, hP, hPair⟩ := hPair j hj
  obtain ⟨C, E, hE, hRest⟩ := hNonlinear j hj
  refine ⟨C, (fun n => |P n| + |E n|), subpower_zero_add hsmall.1 hP hE, ?_⟩
  filter_upwards [hPair, hRest, hsmall.1.eventually (eventually_gt_atTop 0)] with n hn hrn hLn
  obtain ⟨p, hp, hpn⟩ := hn
  obtain ⟨v₀, q, hq, u₁, y, h₁, h₀, hy, hyn⟩ := hrn
  let u₂ := rareReturn_filteredPairColumn S d hd D (L n)
  obtain ⟨h₂, h₂₀⟩ := rareReturn_filteredPairColumn_spec S d hd D (L n)
  refine ⟨v₀, q, hq, u₁, u₂, y + (b n : ℂ) • p, h₁, h₀, h₂, h₂₀, ?_, ?_⟩
  · have hPb : Graph (x.F.energy.power (j/2))
        ((b n : ℂ) • (rareReturn_exitDerivative w d (L n) - u₂)) ((b n : ℂ) • p) :=
      graphMem.mpr ((x.F.energy.power (j/2)).graph.smul_mem (b n : ℂ) (graphMem.mp hp))
    have h := graphMem.mpr ((x.F.energy.power (j/2)).graph.add_mem (graphMem.mp hy) (graphMem.mp hPb))
    convert h using 1
    simp only [smul_sub, u₂]
    abel
  · let s := countScale L b n
    have hs₀ : 0 ≤ s := mul_nonneg hLn.le (sq_nonneg _)
    have hBase : 0 ≤ |b n| / L n + b n^2 + |b n| * s := by positivity
    have hp₀ : 0 ≤ P n := by
      have hdiv : 0 ≤ P n / L n := (norm_nonneg _).trans hpn
      simpa only [zero_mul] using (le_div_iff₀ hLn).mp hdiv
    have hDirect : |b n| / L n ≤ |b n| / L n + b n^2 + |b n| * s := by
      nlinarith only [sq_nonneg (b n), mul_nonneg (abs_nonneg (b n)) hs₀]
    calc
      _ ≤ ‖y‖ + ‖(b n : ℂ) • p‖ := norm_add_le _ _
      _ ≤ (C * s^2 + E n * (|b n| / L n + b n^2 + |b n| * s)) + |b n| * (P n / L n) := by
        rw [norm_smul, Complex.norm_real]
        exact add_le_add hyn (mul_le_mul_of_nonneg_left hpn (abs_nonneg _))
      _ ≤ C * s^2 + (|P n| + |E n|) * (|b n| / L n + b n^2 + |b n| * s) := by
        rw [abs_of_nonneg hp₀, show |b n| * (P n / L n) = P n * (|b n| / L n) by ring]
        have h₁ := mul_le_mul_of_nonneg_left hDirect hp₀
        have h₂ := mul_le_mul_of_nonneg_right (le_abs_self (E n)) hBase
        linarith

end QG.Scalar.Fields
