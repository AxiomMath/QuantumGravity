import QG.Scalar.Laboratory.Paths.PathCutEnergy
import QG.Scalar.Laboratory.Paths.PathPaidReset
import QG.Scalar.Laboratory.Paths.PathWaitCentreBound
import QG.Scalar.Laboratory.Paths.PathWaitCentred
import QG.Scalar.Laboratory.Paths.PathWaitCutMean

/-! The weighted path price from a single centred application before the signed wait. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Witness QG.Spectral

variable {c : Constants} {x : Realized c} {l : Layout} {r : ℝ}
    {w : Field x} {R : Reset l r c}

/-- The inverse at output order one half. This is precisely the corresponding
instance of the inverse estimate on the registered cut. -/
def PathInverse (x : Realized c) : Prop :=
  ∃ K ≥ (0 : ℝ), ∀ v y : x.H.E, Graph (x.D.energy.power (QG.Scalar.Integration.lateInverseOrder (1/2))) v y →
    x.F.energy.graphBound (1/2) (x.J.symm v) (K * ‖y‖)

/-- The sharper registered inverse is sufficient whenever it is available. -/
theorem PathInverse.first (inverse : PathInverse x) : PathFirstInverse x := by
  obtain ⟨K, hK, inv⟩ := inverse
  refine ⟨K, hK, ?_⟩
  intro v y hy
  obtain ⟨u, hu, hun⟩ := powerMono x.D.positive
    (show QG.Scalar.Integration.lateInverseOrder (1/2) ≤ 1 by norm_num [QG.Scalar.Integration.lateInverseOrder]) hy
  obtain ⟨z, hz, hzn⟩ := inv v u hu
  exact ⟨z, hz, hzn.trans (mul_le_mul_of_nonneg_left hun hK)⟩

/-- The centre can depend on the scale, perturbation and path. Only the
physical operator on the original loaded input occurs in this test. -/
def PathPaidReset.loadedRms (P : PathPaidReset w R) : Prop :=
  ∀ sizes h b, ErrorClass sizes h b → ∃ D ≥ (0 : ℝ), ∀ᶠ n in atTop,
    ∀ (p : 8 < sizes n) (i : Path), ∃ a : ℝ,
      appliesRms (inFrame (load w l r (sizes n) (h n) i) (P.stock (sizes n) p))
        x.D.energy.operator a (D * Real.sqrt (sizes n))

private theorem waitInput {H : Hilbert} (U V : Unitary H H) (ρ : State H) :
    inFrame (U.trans V) ρ = inFrame V (inFrame U ρ) := by
  rfl

set_option maxHeartbeats 400000 in
/-- A centred estimate at time zero suffices for the full interval. Apply
the inverse order to the difference from the scalar phase, and charge the
phase itself with the ordinary mean already paid at the last load. -/
theorem PathPaidReset.waitPrice_of_first
    (P : PathPaidReset w R) (inverse : PathFirstInverse x) (loaded : P.loadedRms) :
    P.waitPrice := by
  intro sizes h b err T hT
  obtain ⟨K, hK, inv⟩ := inverse
  obtain ⟨B, hB, hpre⟩ := P.prices sizes h b err
  obtain ⟨D, hD, hrms⟩ := loaded sizes h b err
  obtain ⟨C, hC, column⟩ := pathWait_centred_half x
    (show 0 ≤ B + 1 + D ^ 2 by positivity) (show 0 ≤ T + 1 by positivity) hK inv
  obtain ⟨M, hM, cost⟩ := pathWait_cutMean_of_centred_half x hB.le hC hD
  have ht : Tendsto (fun n => |sizes n * b n|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero] using continuous_abs.continuousAt.tendsto.comp err.2.1
  refine ⟨M, hM, ?_⟩
  filter_upwards [hpre, hrms, ht.eventually_lt_const zero_lt_one] with n hn hn' hb p τ hτ i
  have hL : 1 ≤ sizes n := by linarith
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨cut, real⟩ := (hn p).2 i
  obtain ⟨a, ha⟩ := hn' p i
  let ρ := inFrame (load w l r (sizes n) (h n) i) (P.stock (sizes n) p)
  have centre := pathWait_centre_le x hL hB.le ρ real ha
  have dt : |τ / sizes n + b n| * sizes n ≤ T + 1 := by
    nth_rw 2 [← abs_of_pos hL₀]
    rw [← abs_mul, add_mul,
      div_mul_cancel₀ _ hL₀.ne', mul_comm (b n)]
    exact (abs_add_le ..).trans (add_le_add hτ hb.le)
  rw [waitInput]
  exact cost hL a (τ / sizes n + b n) ρ cut ha (column hL a (τ / sizes n + b n) centre dt)

theorem PathPaidReset.waitPrice_of_loadedRms
    (P : PathPaidReset w R) (inverse : PathInverse x) (loaded : P.loadedRms) :
    P.waitPrice :=
  P.waitPrice_of_first inverse.first loaded

/-- Theorem 7 at the physical arguments, with the Newton tests, upper
form and one inverse order. The only further field test on the path is
the centred RMS on the four loaded states before the wait. -/
theorem entanglement_of_opening_and_loadedRms {f : Factors x} (hf : Assigned x f)
    (w : Field x) (e : Canonical.Background x) (kicks : NewtonKicks w e)
    (rays : ∀ p q a E, calibrationData p q a E → NewtonCalibrationTerminalRMS w e p q a E)
    (S : Sectors x.H) (A : Shear c) (b : WhiteBasis)
    (hc : x.θ.boundary = A.boundary S b) (hs : x.F = S.fock c.hbar)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (form : ∀ v : x.H.E, (∫⁻ u, ENNReal.ofReal u ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C₀ * (∫⁻ u, ENNReal.ofReal u ∂x.F.energy.law v))
    (inverse : PathInverse x)
    (loaded : ∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ R : Reset l r c,
      (pathPaidReset hf w R S A b hc hs hC₀ form).loadedRms) :
    Canonical.Entanglement w c.G := by
  apply entanglement_of_opening_and_waitPrice hf w e kicks rays S A b hc hs hC₀ form
  intro l
  filter_upwards [loaded l] with r hr R
  exact PathPaidReset.waitPrice_of_loadedRms _ inverse (hr R)

end QG.Scalar.Laboratory
