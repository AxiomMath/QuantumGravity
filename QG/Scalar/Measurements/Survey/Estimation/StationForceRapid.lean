import QG.Scalar.Measurements.Survey.Estimation.StationForceLaw
import QG.Scalar.Measurements.Survey.Estimation.StationForceRimRate
import QG.Scalar.Measurements.Survey.Estimation.StationForceGrazingRate

/-! Rapid integrated force errors on the good prefixes of the six-arm law. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.StationFlags
open QG.Canonical.Stations QG.Canonical.StationSources
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.NativePilotAdmission (grazingQuadratureVector)
open QG.Scalar.Laboratory.NativePilotTree (histories)
open scoped Classical Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private history_mem from QG.Scalar.Measurements.Survey.Apparatus.NativePilotTree
open private pilot_sum_histories_six from QG.Scalar.Measurements.Survey.Estimation.PilotCyclicLaw

theorem stationForceRapid (D : Canonical.PilotSettings.Design) {A R C : ℝ}
    (hA : 1 ≤ A) (hR : 0 ≤ R) (hC : 2*A^6+4 ≤ C) :
    ∃ δ : ℕ → ℝ, (∀ N, 0 < δ N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {w : Field x}
      {e : Canonical.Background x} {b : ℝ} {χ : Test} {P : Prior e χ b Barriers.modes}
      {L : ℝ} {S : History → Tangent} {Φ : Geometry.EinsteinFlow c},
    QG.Scalar.Integration.PilotBounds Φ e S → ∀ (T : PilotPlan w P N L C), T.design = D →
    ∀ (β : P.box) (F : Sectors x.H), x.F = F.fock c.hbar →
    ∀ (he : ∀ i r, T.authorized i r), (∀ i r, pairedFlight S T i r) →
    ∀ U : ∀ i r, Fin (T.arms i r).P → ℝ → Unitary x.H x.H,
    (∀ i r, StationPilotPath S T β i r (U i r)) →
    ∀ bad : Fin 6 → Record → Prop,
    (∀ i (r : ↥(histories T i.val)), ¬bad i r.val →
      let a := T.arms i r.val
      let g := returnedAxis S P a β.val
      (∫ t in a.start..a.stop, |a.h t|) ≤ A ∧
      match T.sites i r.val with
      | .rim _ _ _ => (∀ t ∈ tsupport a.h, normAmp (g t) ≤ R) ∧
          2*R^2*(∫ t in a.start..a.stop, |a.h t|) ≤ D.saturationRadius-1
      | .grazing _ _ u date E => ∀ side t, t ∈ bumpDates u (date side) →
          let G := pilotBandAxes (S [(P.z β.val,t)]) (E side) (T.K i)
          (∀ j, Amplitude (G j)) ∧ stationSynthesisBound G A ∧
            ‖grazingQuadratureVector ((E side).coefficients t)‖ ≤ A ∧ normAmp (g t) ≤ A) →
    let d := fun i r => stationForceDisplacement S P β (T.arms i r) (T.arms i r).stop
    let V := fun i r j => U i r j (T.arms i r).stop
    let Y := pilotIdealKernel T S β F d he
    pilotRecordDistance T (pilotCyclicWeight Y) (pilotCyclicWeight (pilotOrdinaryKernel T V he)) ≤
      δ N + 2*(∑ i : Fin 6, ∑ r : ↥(histories T i.val),
        if bad i r.val then pilotPrefixWeight Y i.val r.val else 0) := by
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hC₁ : 1 ≤ C := by linarith [pow_nonneg hA₀ 6]
  obtain ⟨rim, hRimPos, hRimRapid, hRimEventually⟩ :=
    stationForceRimRate D hR hA₀ hC₁
  obtain ⟨grazing, hGrazingPos, hGrazingRapid, hGrazingEventually⟩ :=
    stationForceGrazingRate hA hC
  let err (N : ℕ) := rim N + grazing N
  have hErr (N : ℕ) : 0 < err N := add_pos (hRimPos N) (hGrazingPos N)
  refine ⟨fun N => 12 * err N, fun N => mul_pos (by norm_num) (hErr N), ?_, ?_⟩
  · intro p hp
    obtain ⟨B, hB, hRim⟩ := hRimRapid p hp
    obtain ⟨M, hM, hGrazing⟩ := hGrazingRapid p hp
    refine ⟨12 * (B + M), by positivity, ?_⟩
    filter_upwards [hRim, hGrazing] with N hBnd hMnd
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12), mul_assoc, add_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hBnd hMnd))
      (by norm_num)
  filter_upwards [hRimEventually, hGrazingEventually] with N hRim hGrazing
  intro c x w e b χ P L S Φ hΦ T hD β F hF he hp U hU bad hGood d V Y
  let budget (i : Fin 6) (r : Record) := if bad i r then 1 else err N
  have hLaw := (stationForceLaw hΦ T β F hF he hp U hU).2 budget
  refine (hLaw ?_).trans ?_
  · intro i r
    by_cases hBad : bad i r.val
    · exact Or.inl (by simp only [budget, ite_eq_left hBad, le_refl])
    simp only [budget, ite_eq_right hBad]
    apply Or.inr
    obtain ⟨hIntegral, hSiteBounds⟩ := hGood i r hBad
    have hContinuous := stationForceContinuous hΦ T β i r.val (hp i r.val)
    cases hSite : T.sites i r.val with
    | rim f y p =>
      rw [hSite] at hSiteBounds
      obtain ⟨ε, hε, hTest, hCost⟩ :=
        hRim (S := S) T hD β F hF i r.val ⟨f, y, p, hSite⟩ hContinuous
          hIntegral hSiteBounds.1 hSiteBounds.2
      exact ⟨ε, hε, hTest, hCost.trans (le_add_of_nonneg_right (hGrazingPos N).le)⟩
    | grazing y p u date E =>
      rw [hSite] at hSiteBounds
      obtain ⟨ε, hε, hTest, hCost⟩ :=
        hGrazing (S := S) T β F hF i r.val hSite hContinuous hIntegral hSiteBounds
      exact ⟨ε, hε, hTest, hCost.trans (le_add_of_nonneg_left (hRimPos N).le)⟩
  have hMass (i : Fin 6) : ∑ r : ↥(histories T i.val), pilotPrefixWeight Y i.val r.val = 1 := by
    have h := pilot_prefix_marginal Y (k := 6) i.isLt.le le_rfl (fun _ => 1)
    simp only [mul_one, pilot_sum_histories_six] at h
    exact h.symm.trans (pilot_cyclic_normalized Y)
  have hLevel (i : Fin 6) :
      (∑ r : ↥(histories T i.val), 2 * pilotPrefixWeight Y i.val r.val * budget i r.val) ≤
        2 * err N + 2 * ∑ r : ↥(histories T i.val),
          if bad i r.val then pilotPrefixWeight Y i.val r.val else 0 := by
    calc
      _ ≤ ∑ r : ↥(histories T i.val), ((2 * err N) * pilotPrefixWeight Y i.val r.val +
          2 * (if bad i r.val then pilotPrefixWeight Y i.val r.val else 0)) := by
        apply Finset.sum_le_sum
        intro r _
        by_cases hBad : bad i r.val
        · have hWeight := pilot_prefixWeight_nonneg Y i.val r.val (history_mem r)
          simp only [budget, ite_eq_left hBad, mul_one]
          exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg zero_le_two (hErr N).le) hWeight)
        · simp only [budget, ite_eq_right hBad, mul_zero, add_zero]
          exact le_of_eq (mul_right_comm _ _ _)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hMass, mul_one]
  calc
    _ ≤ ∑ i : Fin 6, (2 * err N + 2 * ∑ r : ↥(histories T i.val),
        if bad i r.val then pilotPrefixWeight Y i.val r.val else 0) :=
      Finset.sum_le_sum fun i _ => hLevel i
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum _ (fun i : Fin 6 =>
        ∑ r : ↥(histories T i.val), if bad i r.val then pilotPrefixWeight Y i.val r.val else 0) 2]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring

end QG.Scalar.Measurements.Stations
