import QG.Scalar.Measurements.Survey.Estimation.PilotPlanTable
import QG.Scalar.Measurements.Survey.Estimation.PilotRefinementFits
import QG.Scalar.Measurements.Survey.Estimation.PilotRiskRates
import QG.Canonical.StationPlacement

/-! Support of the installed pilot on the actual prior member. -/

noncomputable section
open scoped Classical Topology

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical QG.Canonical.Stations
open QG.Canonical.StationSources
open QG.Scalar.Laboratory.PilotChordInverse (leftArm rightArm)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {S : History → Tangent}
  {N : ℕ} {L C : ℝ}

theorem stationPilotSupport {a : ℝ} (ha : 0 < a) :
  ∀ᶠ N : ℕ in atTop, ∀ {L C : ℝ} {D : PilotPrediction w P N L C} (A : PilotPlanTable D),
  (∀ i : Fin 6, i.val < 2 → ∀ u : ↥D.grid, ∀ β : P.box,
    Flight P A.disk (D.arms i u.val) N C β (A.sites i u)) →
  (∀ i : Fin 6, 2 ≤ i.val → ∀ u : ↥D.grid, ∀ β : P.box, dist β.val u.val.val ≤ a/N →
    Flight P A.disk (D.arms i u.val) N C β (A.sites i u)) →
  ∀ {k : Scale N} {B : Slots P k} (R : Reader w S B A.plan),
  (∀ r ∈ A.plan.records, ∀ j, R.allow r j = true) →
  ∀ β : P.box, ∀ r ∈ A.plan.records, refinementError A.plan 0 β r ≤ pilotDecay N (22/8) →
    refinementError A.plan 1 β r ≤ pilotDecay N (29/8) →
    ¬R.vetoed five r ∧ A.plan.supported β r := by
  have hLimit : Tendsto (fun n : ℕ => pilotDecay n (7/4)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 7/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), hLimit.eventually_le_const ha] with N hN hSmall
  intro L C D A hRim hGrazing k B R hAllow β r hr h₀ h₁
  have hCollar : pilotDecay N (22/8) ≤ a/(N:ℝ) := calc
    _ = pilotDecay N (7/4) * pilotDecay N 1 := by rw [pilotDecay_mul hN]; norm_num
    _ ≤ a * pilotDecay N 1 := mul_le_mul_of_nonneg_right hSmall (pilotDecay_pos hN 1).le
    _ = _ := by simp [pilotDecay, Real.rpow_neg (Nat.cast_nonneg N), div_eq_mul_inv]
  have hClose₁ : dist β.val (D.predict (leftArm 1) r).val ≤ a/(N:ℝ) := by
    rw [dist_comm, dist_eq_norm]
    exact h₀.trans hCollar
  have hClose₂ : dist β.val (D.predict (leftArm 2) r).val ≤ a/(N:ℝ) := by
    rw [dist_comm, dist_eq_norm]
    exact h₁.trans ((pilotDecay_antitone hN (by norm_num : (22:ℝ)/8 ≤ 29/8)).trans hCollar)
  refine ⟨?_, ?_⟩
  · rintro (hVeto | ⟨j, _, hVeto⟩)
    · exact A.plan_no_veto r hVeto
    · simp only [hAllow r hr j, Bool.true_eq_false] at hVeto
  · intro i _
    let point := D.predictedGridPoint i r
    change Flight P A.disk (D.arms i point.val) N C β (A.sites i point)
    by_cases hi : i.val < 2
    · exact hRim i hi point β
    · apply hGrazing i (Nat.le_of_not_gt hi) point β
      change dist β.val (D.predict i r).val ≤ a/(N:ℝ)
      have hCases : i = leftArm 1 ∨ i = rightArm 1 ∨ i = leftArm 2 ∨ i = rightArm 2 := by
        have hVal : i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
        rcases hVal with h | h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
      rcases hCases with rfl | rfl | rfl | rfl
      · exact hClose₁
      · simpa only [D.predict_pair] using hClose₁
      · exact hClose₂
      · simpa only [D.predict_pair] using hClose₂

theorem stationGrazingFlight (D : Arm w L) (disk : Fin 5) (β : P.box)
    (y p : ℝ → Space3) (u : ℝ → ℝ) (date : Bool → ℝ) (E : Bool → BumpFrame w)
    (Y : Bool → Set Space3)
    (hSite : ∀ side j, tensorSite ((E side).tensor j) ⊆ Y side)
    (hFit : ∀ side, StationPlacement.fits (P.D β.val) P.collar (Ioc 0 (P.D β.val).rim)
      (P.disks disk) (C*b/N) (bumpDates u (date side)) (fun _ => Y side)) :
    Flight P disk D N C β (.grazing y p u date E) := by
  intro side j
  obtain ⟨ε, hε, hFits⟩ := hFit side
  exact ⟨ε, hε, fun t ht => ⟨(hFits t ht).1, (hSite side j).trans (hFits t ht).2⟩⟩

end QG.Scalar.Measurements.Stations
