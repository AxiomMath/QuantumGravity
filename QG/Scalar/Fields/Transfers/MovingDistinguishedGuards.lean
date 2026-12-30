import QG.Scalar.Fields.Transfers.MovingDistinguishedMassGate

/-! The measured hard cap and normalized soft strong guard of the trial. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral Recognition

variable {H : Hilbert}

/-- The strong measurement in shell units. Taking its square root and
dividing by the Sobolev weight gives the physical divided-ladder weight
on the region where the common soft cutoff equals one. -/
def movingStrongGuardWeight (h r : ℝ) (ζ : Space3 → ℝ) (k : Space3) : ℝ :=
  (h/r) * ‖k‖ * (((1+(r*‖k‖)^2) : ℝ) * ζ k)^2

theorem movingStrongGuardWeight_measurable (h r : ℝ) {ζ : Space3 → ℝ}
    (hζ : Measurable ζ) : Measurable (movingStrongGuardWeight h r ζ) :=
  (measurable_norm.const_mul (h/r)).mul
    ((((measurable_norm.const_mul r).pow_const 2).const_add 1 |>.mul hζ).pow_const 2)

theorem movingStrongGuardWeight_divided {h r : ℝ} (hh : 0 ≤ h) (hr : 0 < r)
    {ζ : Space3 → ℝ} {k : Space3} (hk : ζ k = 1) :
    Real.sqrt (movingStrongGuardWeight h r ζ k) / (1+(r*‖k‖)^2) =
      Real.sqrt ((h/r)*‖k‖) := by
  rw [movingStrongGuardWeight,hk,mul_one,Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]
  exact mul_div_cancel_right₀ _ (by positivity)

private theorem movingUpperEnergyWeight_bounds {h R : ℝ} (hh : 0 ≤ h) {cut : Space3 → ℝ}
    (hc : ∀ k, |cut k| ≤ 1) (hR : 0 ≤ R) (hs : ∀ k, R < ‖k‖ → cut k = 0) (k : Space3) :
    movingUpperEnergyWeight h cut k ∈ Icc 0 (h*R) := by
  constructor
  · unfold movingUpperEnergyWeight
    positivity
  by_cases hk : ‖k‖ ≤ R
  · have hc' : cut k ^ 2 ≤ 1 := by
      simpa only [one_pow] using
        (sq_le_sq (a := cut k) (b := (1 : ℝ))).mpr (by simpa only [abs_one] using hc k)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hk hh) hc' (sq_nonneg _) (by positivity)).trans_eq
      (mul_one _)
  · simp [movingUpperEnergyWeight,hs k (lt_of_not_ge hk),mul_nonneg hh hR]

private theorem movingStrongGuardWeight_bounds {h r R : ℝ} (hh : 0 ≤ h) (hr : 0 < r)
    {ζ : Space3 → ℝ} (hζ : ∀ k, |ζ k| ≤ 1) (hR : 0 ≤ R)
    (hs : ∀ k, R < ‖k‖ → ζ k = 0) (k : Space3) :
    movingStrongGuardWeight h r ζ k ∈ Icc 0 ((h/r)*R*(1+(r*R)^2)^2) := by
  constructor
  · unfold movingStrongGuardWeight
    positivity
  by_cases hk : ‖k‖ ≤ R
  · have hz : 0 ≤ r*‖k‖ := by positivity
    have hscale : (r*‖k‖)^2 ≤ (r*R)^2 :=
      pow_le_pow_left₀ hz (mul_le_mul_of_nonneg_left hk hr.le) _
    have hp : |(1+(r*‖k‖)^2)*ζ k| ≤ 1+(r*R)^2 := by
      rw [abs_mul,abs_of_nonneg (by positivity)]
      calc
        _ ≤ (1+(r*‖k‖)^2) * 1 :=
          mul_le_mul_of_nonneg_left (hζ k) (by positivity)
        _ ≤ _ := by rw [mul_one]; linarith
    have hp' : ((1+(r*‖k‖)^2)*ζ k)^2 ≤ (1+(r*R)^2)^2 :=
      (sq_le_sq (a := (1+(r*‖k‖)^2)*ζ k) (b := 1+(r*R)^2)).mpr (by
        rw [abs_of_nonneg (show 0 ≤ 1+(r*R)^2 by positivity)]
        exact hp)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hk (div_nonneg hh hr.le)) hp'
      (sq_nonneg _) (by positivity)
  · simp [movingStrongGuardWeight,hs k (lt_of_not_ge hk)]
    positivity

/-- Construct the two measured endpoint gates with hard cap (2rsigma)
and normalized strong cap (64a). Negative hard spectral points may be
discarded since the measured hard energy is nonnegative. -/
def movingTrialDistinguishedGuard {h r σ a R T : ℝ}
    (hh : 0 ≤ h) (hr : 0 < r) (hσ : 0 < σ) (ha : 0 < a)
    {cut ζ : Space3 → ℝ} (hc : Measurable cut) (hζ : Measurable ζ)
    (hcB : ∀ k, |cut k| ≤ 1) (hζB : ∀ k, |ζ k| ≤ 1)
    (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hcS : ∀ k, R < ‖k‖ → cut k = 0) (hζS : ∀ k, T < ‖k‖ → ζ k = 0)
    {g χ : ℝ → ℝ} (hg : Measurable g) (hχ : Measurable χ)
    (hgB : ∀ t, g t ∈ Icc (0 : ℝ) 1) (hχB : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hgS : ∀ t ≥ 2, g t = 0) (hχS : ∀ t ≥ 64, χ t = 0) :
    MovingDistinguishedGuard where
  hard := movingUpperEnergyWeight h cut
  soft := movingStrongGuardWeight h r ζ
  hardMeas := movingUpperEnergyWeight_measurable h hc
  softMeas := movingStrongGuardWeight_measurable h r hζ
  hardBound := h*R
  softBound := (h/r)*T*(1+(r*T)^2)^2
  hardLeg := movingUpperEnergyWeight_bounds hh hcB hR hcS
  softLeg := movingStrongGuardWeight_bounds hh hr hζB hT hζS
  hardCap := 2*r*σ
  softCap := 64*a
  hardCap_nonneg := by positivity
  softCap_nonneg := by positivity
  hardProfile x := if 0 ≤ x then (g (x/(r*σ)) : ℂ) else 0
  softProfile x := (χ (x/a) : ℂ)
  hardNorm := 1
  hardNorm_nonneg := zero_le_one
  hardProfile_meas := ((hg.comp (measurable_id.div_const (r*σ))).complex_ofReal).ite
    measurableSet_Ici measurable_const
  hardProfile_bound x := by
    split
    · rw [Complex.norm_real,Real.norm_of_nonneg (hgB _).1]
      exact (hgB _).2
    · simp
  hardProfile_support x hx := by
    split
    next h₀ =>
      have hx' : 2*r*σ < x := lt_of_not_ge (fun h₁ => hx ⟨h₀,h₁⟩)
      have he : 2 ≤ x/(r*σ) := (le_div_iff₀ (mul_pos hr hσ)).mpr (by nlinarith [hx'.le])
      rw [hgS _ he,Complex.ofReal_zero]
    next => rfl
  softProfile_borel := ⟨(hχ.comp (measurable_id.div_const a)).complex_ofReal,1,fun x => by
    rw [Complex.norm_real,Real.norm_of_nonneg (hχB _).1]
    exact (hχB _).2⟩
  softProfile_support x hx := by
    rw [hχS _ ((le_div_iff₀ ha).mpr hx.le),Complex.ofReal_zero]

/-- A shell endpoint with unit-height profiles has the exact cap price.
For the physical guard this is the square root of ((64a)^d 2rsigma). -/
theorem movingDistinguishedGuard_price_le (G : MovingDistinguishedGuard) (S : Sectors H)
    (hG : G.hardNorm ≤ 1) (hProfile : ∀ x, ‖G.softProfile x‖ ≤ 1) (d : ℕ) :
    G.price S d ≤ Real.sqrt (G.softCap^d * G.hardCap) := by
  have hs : ‖G.softOp S‖ ≤ 1 :=
    boundedNorm _ G.softProfile_borel zero_le_one hProfile
  unfold MovingDistinguishedGuard.price
  calc
    _ ≤ Real.sqrt (G.softCap^d * G.hardCap) * 1 * 1 := by
      gcongr
    _ = _ := by simp

/-- The physical two-ended cap yields a shell-relative norm budget
by choosing the small hard fraction once for the stage. This choice
is independent of the radius and the spectator occupation. -/
theorem movingDistinguished_choose_hard_fraction {C M ε δ : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hε : 0 < ε) (hδ : 0 < δ) (d e : ℕ) :
    ∃ σ ∈ Ioo (0 : ℝ) δ, ∀ r > 0,
      M * Real.sqrt (C^d * (2*r*σ)) * Real.sqrt (C^e * (2*r*σ)) ≤ ε*r := by
  let K := M * Real.sqrt (C^d) * Real.sqrt (C^e)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let σ := min (δ/2) (ε/(2*(1+K)))
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  refine ⟨σ,⟨hσ,(min_le_left _ _).trans_lt (by linarith)⟩,fun r hr => ?_⟩
  have hσ' : 2*(1+K)*σ ≤ ε := by
    have h := min_le_right (δ/2) (ε/(2*(1+K)))
    simpa only [σ,mul_comm] using (le_div_iff₀ (by positivity : 0 < 2*(1+K))).mp h
  rw [Real.sqrt_mul (pow_nonneg hC d),Real.sqrt_mul (pow_nonneg hC e)]
  have hn : Real.sqrt (2*r*σ) * Real.sqrt (2*r*σ) = 2*r*σ := by
    rw [← pow_two,Real.sq_sqrt (by positivity)]
  rw [show M * (Real.sqrt (C^d) * Real.sqrt (2*r*σ)) *
    (Real.sqrt (C^e) * Real.sqrt (2*r*σ)) =
    K * (Real.sqrt (2*r*σ) * Real.sqrt (2*r*σ)) by dsimp [K]; ring,hn]
  have h := mul_le_mul_of_nonneg_right hσ' hr.le
  nlinarith [mul_nonneg hσ.le hr.le]

end QG.Scalar.Fields
