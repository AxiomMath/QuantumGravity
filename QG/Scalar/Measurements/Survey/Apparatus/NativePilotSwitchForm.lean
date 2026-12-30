import QG.Scalar.Measurements.Survey.Apparatus.NativePilotZeroSector
import QG.Scalar.Laboratory.Resets.CylinderNumberLimit

/-! Use a direct bound on the reached form in the pilot price. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Interval Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open QG.ScalarModel QG.ScalarModel.Null QG.Recognition QG.Spectral QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.NativePilotGrant
  (sectorStock SectorMoments veto_sector_moments quote_of_sector_moments)
open private sectorUnitary from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrant
open private root_columns_of_finite_mean stateMean_eq_column_lintegrals rootMoment_eq_lintegral
  from QG.Scalar.Measurements.Survey.Apparatus.NativePilotZeroSector

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
variable {e : QG.Canonical.Background x} {Harm : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b Harm} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}
  {i : Fin 6} {r : Record} {ρ stock : State x.H}

/-- Norm variation controls the sum of perturbation jumps on every
ordered mesh inside the original physical switch. -/
theorem pilotSwitch_mesh_variation {H : Hilbert} {B : ℝ → Op H} {a b : ℝ}
    (trace : SwitchTrace B a b) {d : ℕ → ℝ} {n : ℕ}
    (hDates : ∀ k ≤ n, d k ∈ Icc a b) (hOrder : ∀ k < n, d k ≤ d (k + 1)) :
    (∑ k ∈ Finset.range n, ‖B (d (k + 1)) - B (d k)‖) ≤
      ∫ s in d 0..d n, ‖deriv B s‖ := by
  have hStart {t : ℝ} (ht : t ∈ Icc a b) : IntervalIntegrable (deriv B) volume a t := by
    apply trace.finite.mono_set
    rw [uIcc_of_le ht.1, uIcc_of_le trace.ordered]
    exact Icc_subset_Icc_right ht.2
  have hStep (k : ℕ) (hk : k < n) : IntervalIntegrable (deriv B) volume (d k) (d (k + 1)) :=
    (hStart (hDates k hk.le)).symm.trans (hStart (hDates (k + 1) hk))
  calc
    _ ≤ ∑ k ∈ Finset.range n, ∫ s in d k..d (k + 1), ‖deriv B s‖ := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn := Finset.mem_range.mp hk
      have hDifference : B (d (k+1)) - B (d k) = ∫ s in d k..d (k + 1), deriv B s := by
        rw [← intervalIntegral.integral_interval_sub_left
          (hStart (hDates (k+1) hkn)) (hStart (hDates k hkn.le)),
          ← trace.primitive _ (hDates (k+1) hkn), ← trace.primitive _ (hDates k hkn.le)]
        abel
      rw [hDifference]
      exact intervalIntegral.norm_integral_le_integral_norm (hOrder k hkn)
    _ = _ := intervalIntegral.sum_integral_adjacent_intervals fun k hk => (hStep k hk).norm

/-- The strong step limit inherits a common bound for the true energy
form, on the original Hilbert space. -/
theorem pilotRootBound_of_step_limit {H : Hilbert} (A : Spectrum H)
    {u : ℕ → H.E} {v : H.E} {M : ℝ} (hM : 0 ≤ M) (hu : Tendsto u atTop (𝓝 v))
    (hStep : ∀ n, ∃ p, Graph A.root (u n) p ∧ ‖p‖ ^ 2 ≤ M) :
    ∃ p, Graph A.root v p ∧ ‖p‖ ^ 2 ≤ M := by
  choose p hp hpn using hStep
  obtain ⟨z, _, hzM, r, s, hr, hs, hrs⟩ := firstNumberForm_le_of_tendsto hM hu
    (fun n => ⟨p n, p n, hp n, hp n,
      (inner_self_eq_norm_sq_to_K _).trans (Complex.ofReal_pow _ _).symm⟩) hpn
  rw [graphUnique hs hr, (inner_self_eq_norm_sq_to_K r).trans (Complex.ofReal_pow _ _).symm] at hrs
  exact ⟨r, hr, (Complex.ofReal_injective hrs).le.trans hzM⟩

/-- A direct energy estimate for the reached columns gives the sector
first moment, retaining the actual decomposition of the incoming stock. -/
theorem pilotSector_mean_of_form_bound {j : Fin (T.arms i r).P} {t M : ℝ}
    (ha : T.authorized i r) (hincoming : stock.mean x.D.energy ≠ ⊤) (hM : 0 ≤ M)
    (hForm : ∀ v p, Graph x.D.energy.root v p →
      ∃ q, Graph x.D.energy.root ((T.arms i r).U j t v) q ∧ ‖q‖ ^ 2 ≤ ‖p‖ ^ 2 + M * ‖v‖ ^ 2) :
    MeanBound (sectorStock T i r stock j t) x.D.energy (stateMean stock x.D.energy + M) := by
  obtain ⟨p, hp, hSum⟩ := root_columns_of_finite_mean x.D.positive hincoming
  have hTotal := hSum.add (stock.trace_one.mul_left M)
  rw [mul_one] at hTotal
  refine ⟨?_, by unfold stateMean; positivity⟩
  rw [stateMean_eq_column_lintegrals, ← hTotal.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hTotal.summable]
  apply ENNReal.tsum_le_tsum
  intro n
  obtain ⟨q, hq, hb⟩ := hForm _ _ (hp n)
  change (∫⁻ e, ENNReal.ofReal e ∂x.D.energy.law (sectorUnitary T i r j t (stock.vec n))) ≤ _
  rw [sectorUnitary, ite_eq_left ha, rootMoment_eq_lintegral x.D.positive hq]
  exact ENNReal.ofReal_le_ofReal hb

/-- The authorized zero-weight sector has a switch trace from the original
price. Its direct form estimate suffices to admit the unchanged prefix. -/
theorem pilotQuote_of_switch_form {base : ℝ} (price : PilotPrice T ρ base)
    (hL : 0 < L) (hr : r ∈ T.records.image (fun r => prefixRecord r i))
    (reached : PilotAdmission.Reached T ρ i r stock) (levels : PilotAdmission.PhaseLevels T i r)
    (hForm : let a := T.arms i r
      ∀ (j : Fin a.P), a.weights j = 0 →
        SwitchTrace (a.H j) (L * a.start) (L * a.stop) →
        ∀ t ∈ Icc (L * a.start) (L * a.stop), ∃ M : ℝ, 0 ≤ M ∧
          ∀ v p, Graph x.D.energy.root v p →
            ∃ q, Graph x.D.energy.root (a.U j t v) q ∧ ‖q‖ ^ 2 ≤ ‖p‖ ^ 2 + M * ‖v‖ ^ 2) :
    PilotAdmission.Quote T i r levels ρ stock
      ((base + C * c.hbar * (N : ℝ) ^ 4 / (L * b) + C * c.hbar * (N : ℝ) ^ 4 / (L * b)) /
        PilotAdmission.prefixWeight T ρ i r) := by
  have hIncoming := incoming_finite_of_price price hL hr reached
  apply quote_of_sector_moments levels reached price hr
  refine ⟨hIncoming, fun t ht => ⟨?_, QG.Scalar.Integration.pilot_weighted_charge_at_stop price hL hr reached ht⟩⟩
  intro j
  by_cases hj : (T.arms i r).weights j = 0
  · by_cases ha : T.authorized i r
    · have hSwitch : SwitchTrace ((T.arms i r).H j)
          (L * (T.arms i r).start) (L * (T.arms i r).stop) := by
        simpa only [pilotDrive, ite_eq_left ha] using (price.1 i r hr j).switch
      obtain ⟨M, hM, hBound⟩ := hForm j hj hSwitch t ht
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (pilotSector_mean_of_form_bound ha hIncoming hM hBound).1
    · exact ((veto_sector_moments ha stock hIncoming).evolved t ht).1 j
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (sector_mean_bound_at_stop price hL hr reached hj ht).1

end QG.Scalar.Laboratory.NativePilotAdmission
