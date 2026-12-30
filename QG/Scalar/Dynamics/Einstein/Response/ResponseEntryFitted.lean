import QG.Scalar.Dynamics.Einstein.Response.HistoryQuadratic
import QG.Scalar.Dynamics.Einstein.Response.ResponseShareJet

/-! Matching an entry jet to the classical endpoint in the zeroth energy norm. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Radiation QG.Canonical.BH.RegularFlow
open QG.Scalar.Dynamics.Einstein (MiddleInput)
open QG.Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry
  (xNorm_zero xNorm_nonneg xNorm_le_coordinates coordinates_norm_le_xNorm
    x_add x_smul coordinates_add coordinates_smul)
open QG.Scalar.Geometry.Dirichlet (x_sub coordinates_sub)
open QG.Scalar.Laboratory (newton_energy_label)

set_option autoImplicit false

private theorem response_fitted_of_small {c : Constants} {sys : Realized c} {L b G : ℕ → ℝ}
    {x v : ℕ → Amp} {u : Amp} (hEntry : BroadEntry c L b x)
    (hLinear : Amplitude u ∧ ∀ m, Amplitude (weightAmp (labelWeight m) u))
    (hQuadratic : MiddleInput G v)
    (hRemainder : BroadSmall b (fun n => x n - (b n • u + (b n)^2 • v n)))
    (e : Canonical.Background sys) (d : History) (hs : SmallSignal L b)
    (hfirst : coordinates 0 (toEnergy c u) =
      deriv (fun t => coordinates 0 (Canonical.follow e (scaled t d))) 0)
    (hsecond : Tendsto (fun n => coordinates 0 (toEnergy c (v n))) atTop
      (𝓝 ((1/2 : ℝ) • iteratedDeriv 2 (fun t => coordinates 0 (Canonical.follow e (scaled t d))) 0))) :
    Tendsto (fun n => xNorm 0 (toEnergy c (x n) - Canonical.follow e (scaled (b n) d)) /
      (b n)^2) atTop (𝓝 0) := by
  let E (t : ℝ) := coordinates 0 (Canonical.follow e (scaled t d))
  let r (n : ℕ) := x n - (b n • u + (b n)^2 • v n)
  have hu := (newton_energy_label c 0 hLinear.1 (hLinear.2 1)).1
  have hv (n : ℕ) := (newton_energy_label c 0 (hQuadratic.valid n) (hQuadratic.weighted n 1)).1
  have hr (n : ℕ) := newton_energy_label c 0 (hRemainder.valid n) (hRemainder.weighted n 1)
  have hNe : ∀ᶠ n in atTop, b n ≠ 0 := hs.2.eventually self_mem_nhdsWithin
  have hError : Tendsto (fun n => ((b n)^2)⁻¹ • coordinates 0 (toEnergy c (r n)))
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    have hRoot := Real.sqrt_pos.mpr c.quantum
    filter_upwards [hNe, hRemainder.small 1 (ε / 2 / Real.sqrt c.hbar)
      (div_pos (half_pos hε) hRoot)] with n hn hBound
    have hInv := inv_nonneg.mpr (sq_nonneg (b n))
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hInv]
    calc
      _ ≤ ((b n)^2)⁻¹ * (Real.sqrt c.hbar * (ε / 2 / Real.sqrt c.hbar * (b n)^2)) :=
        mul_le_mul_of_nonneg_left ((coordinates_norm_le_xNorm (hr n).1).trans <|
          (hr n).2.trans (mul_le_mul_of_nonneg_left hBound hRoot.le)) hInv
      _ = ε / 2 := by field_simp [hn, hRoot.ne']
      _ < ε := half_lt_self hε
  have hCoords (n : ℕ) : coordinates 0 (toEnergy c (x n)) =
      b n • deriv E 0 + (b n)^2 • coordinates 0 (toEnergy c (v n)) +
        coordinates 0 (toEnergy c (r n)) := by
    have hExpand : toEnergy c (x n) =
        (b n • toEnergy c u + (b n)^2 • toEnergy c (v n)) + toEnergy c (r n) := calc
      _ = toEnergy c ((b n • u + (b n)^2 • v n) + r n) := by
        congr 1
        dsimp only [r]
        abel
      _ = _ := by
        funext k
        simp only [toEnergy, weightedAmp, Pi.add_apply, Pi.smul_apply, smul_add,
          smul_comm (Real.sqrt (c.hbar * ‖k‖)) (b n),
          smul_comm (Real.sqrt (c.hbar * ‖k‖)) ((b n)^2)]
    have hLinear := x_smul (b n) hu
    have hQuadratic := x_smul ((b n)^2) (hv n)
    rw [hExpand, coordinates_add (x_add hLinear hQuadratic) (hr n).1,
      coordinates_add hLinear hQuadratic, coordinates_smul _ hu, coordinates_smul _ (hv n), hfirst]
  have hModel : Tendsto (fun n => ((b n)^2)⁻¹ •
      (coordinates 0 (toEnergy c (x n)) - b n • deriv E 0)) atTop
      (𝓝 ((1/2 : ℝ) • iteratedDeriv 2 E 0)) := by
    have hSum := hsecond.add hError
    simp only [add_zero] at hSum
    refine hSum.congr' ?_
    filter_upwards [hNe] with n hn
    rw [hCoords n, add_assoc, add_sub_cancel_left, smul_add, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 hn), one_smul]
  obtain ⟨ε, hε, _, hFamily, _⟩ := scaled_history_smooth e d
  have hHistX : ∀ᶠ n in atTop, X 0 (Canonical.follow e (scaled (b n) d)) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin hs.2).eventually (Metric.ball_mem_nhds _ hε)).mono
      fun _ hn => hFamily.1 _ hn 0
  have hExact : Tendsto (fun n => ((b n)^2)⁻¹ • (E (b n) - b n • deriv E 0)) atTop
      (𝓝 ((1/2 : ℝ) • iteratedDeriv 2 E 0)) :=
    response_history_quadratic e d hs.2 hHistX (by
      simpa only [sub_self, xNorm_zero, zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  have hDiff : Tendsto
      (fun n => ((b n)^2)⁻¹ • (coordinates 0 (toEnergy c (x n)) - E (b n))) atTop (𝓝 0) := by
    simpa only [sub_self, ← smul_sub, sub_sub_sub_cancel_right] using hModel.sub hExact
  have hNorm := (tendsto_zero_iff_norm_tendsto_zero.mp hDiff).const_mul
    (Real.sqrt (Fintype.card Component))
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hNorm)
  filter_upwards [hHistX] with n hn
  have hx := (newton_energy_label c 0 (hEntry.input.valid n) (hEntry.input.weighted n 1)).1
  have hInv := inv_nonneg.mpr (sq_nonneg (b n))
  rw [Real.norm_of_nonneg (div_nonneg (xNorm_nonneg _ _) (sq_nonneg _)), div_eq_inv_mul]
  dsimp only [E]
  rw [← coordinates_sub hx hn, norm_smul, Real.norm_of_nonneg hInv]
  exact (mul_le_mul_of_nonneg_left (xNorm_le_coordinates (x_sub hx hn)) hInv).trans_eq (by ring)

/-- The prescribed linear coordinate and the limiting quadratic coordinate
identify the endpoint up to an o(b²) remainder in the energy norm. -/
theorem ResponseEntryJet.fitted {c : Constants} {sys : Realized c} {W : Windows} {L b : ℕ → ℝ}
    {x v : ℕ → Amp} {u : Amp} (h : ResponseEntryJet c W L b x u v)
    (e : Canonical.Background sys) (d : History) (hs : SmallSignal L b)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0))
    (hfirst : coordinates 0 (toEnergy c u) =
      deriv (fun t => coordinates 0 (Canonical.follow e (scaled t d))) 0)
    (hsecond : Tendsto (fun n => coordinates 0 (toEnergy c (v n))) atTop
      (𝓝 ((1/2 : ℝ) • iteratedDeriv 2 (fun t => coordinates 0 (Canonical.follow e (scaled t d))) 0))) :
    Tendsto (fun n => xNorm 0 (toEnergy c (x n) - Canonical.follow e (scaled (b n) d)) /
      (b n)^2) atTop (𝓝 0) :=
  response_fitted_of_small h.entry h.linear h.quadratic
    (broad_small_of_input (broad_jet_small hsmall) h.error) e d hs hfirst hsecond

/-- A share jet with the classical first and second coordinates fits the
canonical endpoint in the order-zero energy norm. -/
theorem ResponseShareJet.fitted {c : Constants} {sys : Realized c} {W : Windows} {δ a : ℝ}
    {L b : ℕ → ℝ} {x v : ℕ → Amp} {u : Amp} (h : ResponseShareJet c W δ a L b x u v)
    (e : Canonical.Background sys) (d : History) (hs : SmallSignal L b)
    (hfirst : coordinates 0 (toEnergy c u) =
      deriv (fun t => coordinates 0 (Canonical.follow e (scaled t d))) 0)
    (hsecond : Tendsto (fun n => coordinates 0 (toEnergy c (v n))) atTop
      (𝓝 ((1/2 : ℝ) • iteratedDeriv 2 (fun t => coordinates 0 (Canonical.follow e (scaled t d))) 0))) :
    Tendsto (fun n => xNorm 0 (toEnergy c (x n) - Canonical.follow e (scaled (b n) d)) /
      (b n)^2) atTop (𝓝 0) :=
  response_fitted_of_small h.entry h.linear h.quadratic h.error e d hs hfirst hsecond

end QG.Scalar.Fields
