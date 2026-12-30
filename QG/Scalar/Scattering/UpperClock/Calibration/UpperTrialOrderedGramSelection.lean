import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramStage
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageSchedule

/-! Choose the low-energy budget before the stage polynomials, and
the stage polynomials before the physical dyadic radii. -/

noncomputable section
open Filter Set QG.Recognition
open scoped Polynomial InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private trialOrderedHeight trialOrderedBiasCorrection trialOrderedDamping trialOrderedGuard
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

/-- The actual two-copy row has an arbitrarily small cubic budget and
its entire signed word fits inside the physical transfer allowance.
The fixed-stage choice of the two polynomials precedes the onset. -/
theorem exists_trialOrderedGram_stageBudget {c : Constants} (x : Realized c)
    (F : Profiles) (C₀ : ℝ) (ϑ : Canonical.LogMass.Cutoff) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ > 0, ∃ a₀ > 0, ∃ bmin > 0,
      ∀ {a : ℝ} (ha : 0 < a), a ≤ a₀ →
      ∀ {b : ℝ} (hb : 0 < b), bmin ≤ b →
      ∀ (j : ℕ) (hj : 3 ≤ j) (hbj : b ≤ (j : ℝ)^18),
      ∀ (L : ℝ) (hL : 0 < L) (ps : List TrialRealTaylorTerm) (N : ℕ),
      (∀ p ∈ ps, p.degree ≤ N) →
        ∃ (p H : ℝ[X]) (R : ℝ) (hR : 1 ≤ R), p.eval 0 = 0 ∧
          (∀ k ≤ j, ∀ t ∈ Icc (-(b₀*a^3)) (b₀*a^3),
            |iteratedDeriv k p.eval t - iteratedDeriv k id t| ≤
              Real.exp (-8*(j : ℝ)^4)*b₀*a^3) ∧
          (∀ k ≤ j, ∀ t ∈ Icc (-C₀) C₀,
            |iteratedDeriv k H.eval t -
               iteratedDeriv k (fun u => Real.smoothTransition (trialOrderedHeight b*u/a^3-1)) t| ≤
              Real.exp (-8*(j : ℝ)^4)) ∧
          ∀ r : ℝ, ∀ hr : R ≤ r,
            let T := trialOrderedGramSoft x F j hj ha (hR.trans hr) hb hbj p H L hL ps
            IsSelfAdjoint T ∧ decaysOnFree x T ∧
              (∀ V : Set Space3, MeasurableSet V →
                Commute T (x.F.charge.P (Prod.snd ⁻¹' V))) ∧
              ‖T‖ ≤ ε*a^3 ∧ TrialTransferUp x.F.energy T 1 ∧ 1 < c.mass*a*r/4 := by
  obtain ⟨b₀, hb₀, a₀, ha₀, bmin, hbmin, _, hbudget⟩ := exists_trialOrderedEnergy_smallBudget c hε
  refine ⟨b₀, hb₀, a₀, ha₀, bmin, hbmin, ?_⟩
  intro a ha ha' b hb hbmin' j hj hbj L hL ps N hN
  obtain ⟨p, H, R, hR, hp₀, hp, hH, hstage⟩ :=
    exists_trialOrderedGramStage_transferBudget x F j hj ha hb hbj L hL ps C₀ hb₀ ϑ N hN
  refine ⟨p, H, R, hR, hp₀, hp, hH, fun r hr => ?_⟩
  obtain ⟨hs, hd, hQ, hnorm, htransfer, hroom⟩ := hstage r hr
  exact ⟨hs, hd, hQ, hnorm.trans (hbudget ha ha' hbmin' hj), htransfer, hroom⟩

/-- Fixed-stage data for the ordered contribution on the original Fock space. Choose these
data before the physical dyadic radii. -/
structure TrialOrderedGramStageData {c : Constants} (x : Realized c)
    (F : Profiles) {a : ℝ} (ha : 0 < a) (C₀ b₀ ε : ℝ)
    {j : ℕ} (hj : 3 ≤ j) {b : ℝ} (hb : 0 < b) (hbj : b ≤ (j : ℝ)^18)
    {L : ℝ} (hL : 0 < L) (ps : List TrialRealTaylorTerm) where
  saturation : ℝ[X]
  slack : ℝ[X]
  onset : ℝ
  onset_le : 1 ≤ onset
  saturation_zero : saturation.eval 0 = 0
  saturation_jets : ∀ k ≤ j, ∀ t ∈ Icc (-(b₀*a^3)) (b₀*a^3),
    |iteratedDeriv k saturation.eval t - iteratedDeriv k id t| ≤
      Real.exp (-8*(j : ℝ)^4)*b₀*a^3
  slack_jets : ∀ k ≤ j, ∀ t ∈ Icc (-C₀) C₀,
    |iteratedDeriv k slack.eval t -
      iteratedDeriv k (fun u => Real.smoothTransition (trialOrderedHeight b*u/a^3-1)) t| ≤
      Real.exp (-8*(j : ℝ)^4)
  physical : ∀ r : ℝ, ∀ hr : onset ≤ r,
    let T := trialOrderedGramSoft x F j hj ha (onset_le.trans hr) hb hbj saturation slack L hL ps
    IsSelfAdjoint T ∧ decaysOnFree x T ∧
      (∀ V : Set Space3, MeasurableSet V → Commute T (x.F.charge.P (Prod.snd ⁻¹' V))) ∧
      ‖T‖ ≤ ε*a^3 ∧ TrialTransferUp x.F.energy T 1 ∧ 1 < c.mass*a*r/4

/-- Once the reserve budgets, localization widths and Taylor lists are
given at each stage, choose one set of ordered data at each late stage
uniformly over all subsequent radii in that stage. -/
theorem exists_trialOrderedGramStageFamily {c : Constants} (x : Realized c)
    (F : Profiles) (C₀ : ℝ) (ϑ : Canonical.LogMass.Cutoff) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ > 0, ∃ a₀ > 0, ∃ bmin > 0,
      ∀ {a : ℝ} (ha : 0 < a), a ≤ a₀ →
      ∀ (b L : ℕ → ℝ) (ps : ℕ → List TrialRealTaylorTerm) (J : ℕ),
      ∀ (hJ : 3 ≤ J) (hb : ∀ j ≥ J, 0 < b j) (_hmin : ∀ j ≥ J, bmin ≤ b j)
        (hbj : ∀ j ≥ J, b j ≤ (j : ℝ)^18) (hL : ∀ j ≥ J, 0 < L j),
      Nonempty (∀ j : {j : ℕ // J ≤ j},
        TrialOrderedGramStageData x F ha C₀ b₀ ε (hJ.trans j.property)
          (hb j j.property) (hbj j j.property) (hL j j.property) (ps j)) := by
  obtain ⟨b₀, hb₀, a₀, ha₀, bmin, hbmin, hstage⟩ := exists_trialOrderedGram_stageBudget x F C₀ ϑ hε
  refine ⟨b₀, hb₀, a₀, ha₀, bmin, hbmin, ?_⟩
  intro a ha ha₀' b L ps J hJ hb hmin hbj hL
  classical
  refine ⟨fun j => Classical.choice ?_⟩
  let N := ((ps j).map TrialRealTaylorTerm.degree).sum
  have hN (t : TrialRealTaylorTerm) (ht : t ∈ ps j) : t.degree ≤ N :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨t, ht, rfl⟩)
  obtain ⟨p, H, R, hR, hp₀, hp, hH, h⟩ :=
    hstage ha ha₀' (hb j j.property) (hmin j j.property) j (hJ.trans j.property)
      (hbj j j.property) (L j) (hL j j.property) (ps j) N hN
  exact ⟨⟨p, H, R, hR, hp₀, hp, hH, h⟩⟩

end QG.Scalar.Scattering
