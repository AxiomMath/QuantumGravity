import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramUncut
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicEinsteinTaylor
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialProfiles
import QG.Scalar.Scattering.UpperClock.Operators.UpperReserveBlocks
import QG.Scalar.Scattering.Reserves.ReserveLargeAssembly

/-! The differentiated Einstein action and the physical reserve on one
stage schedule. The two polynomial transfer widths are paid before the
dyadic trial starts. -/

noncomputable section
open Set Filter QG.Recognition
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.CellRegion Canonical.RadialDelay
open Canonical.CellReserve (Blocks reserveStart coarseEdge)

variable {c : Constants}

/-- The degree-`j^4` Einstein list depends on the stage, before any
physical radius or fine mesh is chosen. -/
def trialOrderedEinsteinTerms (c : Constants) (j : ℕ) : List TrialRealTaylorTerm :=
  trialEinsteinTaylorTerms c (trialEinsteinStrongShear c)
    (trialStrongCoordinates (2 * bandScale j ^ 16 / c.length)) (j ^ 4)

theorem trialOrderedEinsteinTerms_degree (c : Constants) (j : ℕ)
    (p : TrialRealTaylorTerm) (hp : p ∈ trialOrderedEinsteinTerms c j) :
    p.degree ≤ j ^ 4 := by
  unfold trialOrderedEinsteinTerms trialEinsteinTaylorTerms at hp
  obtain ⟨n, rfl⟩ := List.mem_ofFn.mp hp
  exact Nat.le_of_lt_succ n.isLt

/-- The two-copy ordered stage uses exactly the installed strong-coordinate
Taylor coefficients, specialized to its selected stage. -/
theorem trialOrderedEinsteinTerms_eq_dyadic {M : Canonical.RadialDelay.UpperMesh} (d : Design c M) (i : ℕ) :
    trialOrderedEinsteinTerms c (d.windows.stage (scale i)) =
      trialDyadicEinsteinTaylorTerms d i (trialEinsteinStrongShear c) := rfl

/-- Choose the actual profiles, the two stage polynomials, the window schedule
and the canonical mesh and reserve blocks in that order. At every active
radius the installed exterior guard can be applied to the uncut ordered
word. The reserve floor is also above an arbitrary fixed threshold. -/
theorem exists_trialOrderedEinsteinSetup (x : Realized c)
    (ϑ : Canonical.LogMass.Cutoff) (C₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ > 0, ∃ a₀ > 0, ∃ bmin > 0,
      ∀ {a : ℝ} (ha : 0 < a), a ≤ a₀ → a ≤ 4 →
      ∀ (b L : ℕ → ℝ) (J : ℕ) (hJ : 3 ≤ J)
        (hb : ∀ j ≥ J, 0 < b j) (_hbmin : ∀ j ≥ J, bmin ≤ b j)
        (hbj : ∀ j ≥ J, b j ≤ (j : ℝ)^18) (hL : ∀ j ≥ J, 0 < L j),
      ∀ {B εM high δ : ℝ}, 0 < B → 0 < εM → 0 < high → δ ∈ Ioo 0 1 →
      ∀ (fastStart : ℕ) (floor : ℝ) (cost : ℕ → ℝ),
        ∃ (S : ∀ j : {j : ℕ // J ≤ j},
            TrialOrderedGramStageData x trialProfiles ha C₀ b₀ ε (hJ.trans j.property)
              (hb j j.property) (hbj j j.property) (hL j j.property) (trialOrderedEinsteinTerms c j))
          (W : Windows) (m : ℕ) (M : Canonical.RadialDelay.UpperMesh) (C : Blocks M),
          W.high = high ∧ W.δ = δ ∧ W.fastStart = fastStart ∧ (∀ r, 3 ≤ W.stage r) ∧
          (∀ r, W.stage (2*r) ≤ W.stage r + 1) ∧
          M.B = B ∧ M.ε = εM ∧ C.a = a ∧ C.trialPower = m ∧
          1 ≤ C.Eres ∧ floor < C.Eres ∧
          (∀ r ≥ C.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1 + r)) ∧
          ∀ r ≥ scale m, ∃ hj : J ≤ W.stage r,
            let j := ⟨W.stage r, hj⟩
            (S j).onset ≤ r ∧
              trialOrderedGramCutWidth c j 1 (S j).saturation (S j).slack (j.val ^ 4) ≤ r ∧ cost j ≤ r := by
  obtain ⟨b₀, hb₀, a₀, ha₀, bmin, hbmin, hStage⟩ :=
    exists_trialOrderedGramStageFamily x trialProfiles C₀ ϑ hε
  refine ⟨b₀, hb₀, a₀, ha₀, bmin, hbmin, ?_⟩
  intro a ha ha₀' ha₄ b L J hJ hb hmin hbj hL B εM high δ hB hM hhigh hδ fastStart floor cost
  obtain ⟨S⟩ := hStage ha ha₀' b L (trialOrderedEinsteinTerms c) J hJ hb hmin hbj hL
  obtain ⟨W, m₀, hHigh', hδ', hFast, hStageMin, hStep, hPay⟩ :=
    exists_trialOrderedGram_cutWindows c J hJ (fun j => max (S j).onset (cost j))
      (fun j => (S j).saturation) (fun j => (S j).slack) (fun j => j.val ^ 4) hhigh hδ fastStart
  obtain ⟨slowFrom, hSlow⟩ := eventually_atTop.mp W.slow
  let floor' := max (max (max B floor) 1) slowFrom
  have hf : Tendsto (fun m => reserveStart a m) atTop atTop := by
    simpa only [reserveStart, mul_assoc, div_eq_mul_inv, mul_left_comm, mul_comm] using
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
        (show 0 < a / 4 by positivity))
  obtain ⟨m, hm₀, hm⟩ :=
    ((eventually_ge_atTop m₀).and (hf.eventually (eventually_gt_atTop floor'))).exists
  have hmB : B < reserveStart a m :=
    ((le_max_left B floor).trans ((le_max_left _ _).trans (le_max_left _ _))).trans_lt hm
  have hm₁ : 1 ≤ reserveStart a m := (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hm).le
  obtain ⟨M, C, hMB, hMε, hCa, hCm⟩ :=
    Canonical.CellReserve.exists_upperReserveBlocks B a εM m hB ⟨ha, ha₄⟩ hM hmB hm₁
  have hRes : C.Eres = reserveStart a m := by rw [Blocks.Eres, hCa, hCm]
  refine ⟨S, W, m, M, C, hHigh', hδ', hFast, hStageMin, hStep, hMB, hMε, hCa, hCm,
    hRes.symm ▸ hm₁, hRes.symm ▸ ((le_max_right B floor).trans ((le_max_left _ _).trans (le_max_left _ _))).trans_lt hm,
    ?_, ?_⟩
  · intro r hr
    exact hSlow r (((le_max_right _ _).trans hm.le).trans (hRes ▸ hr))
  · intro r hr
    obtain ⟨hj, hOnset, hWidth⟩ := hPay r
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm₀).trans hr)
    exact ⟨hj, (le_max_left _ _).trans hOnset, hWidth, (le_max_right _ _).trans hOnset⟩

end QG.Scalar.Scattering
