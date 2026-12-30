import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionWeight
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellHardConversion

/-! Capped powers of the physical outside energy pay any fixed
positive gap between the incident and outgoing exponents. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private impulse_shell_projection_norm from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseShell
open private boundedSmul from QG.Spectral.Continuous

/-- A bounded cutoff of the outside-energy power, flat on the entire
discarded tail. The cutoff does not depend on the incident vector. -/
def shellSubtractionWeight (b : ℝ) (m : ℕ) (e : ℝ) : ℂ :=
  (((1 + min (max e 0) (max b 0)) ^ m : ℝ) : ℂ)

private theorem shellSubtractionWeight_le (b : ℝ) (m : ℕ) (e : ℝ) :
    ‖shellSubtractionWeight b m e‖ ≤ (1 + max b 0)^m := by
  unfold shellSubtractionWeight
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (add_le_add_right (min_le_right _ _) 1) m

private theorem shellSubtractionWeight_borel (b : ℝ) (m : ℕ) :
    IsBoundedBorel (shellSubtractionWeight b m) :=
  ⟨by unfold shellSubtractionWeight; fun_prop, _, shellSubtractionWeight_le b m⟩

private theorem shell_subtraction_weight_on_cap {H : Hilbert} (X : Spectrum H)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (m : ℕ) (v : H.E) (hv : X.P (Iic a) v = v) :
    ‖X.bounded (shellSubtractionWeight b m) v‖ ≤ (1+a)^m * ‖v‖ := by
  let f := shellSubtractionWeight b m
  let g := f * ind (Iic a)
  have hB : IsBoundedBorel g := bbMul (shellSubtractionWeight_borel b m) (indBB measurableSet_Iic)
  have hEq := boundedMul X (shellSubtractionWeight_borel b m) (indBB (measurableSet_Iic (a := a))) v
  rw [boundedInd X measurableSet_Iic, hv] at hEq
  change ‖X.bounded f v‖ ≤ _
  rw [hEq]
  apply (X.bounded g).le_of_opNorm_le
  apply boundedNorm X hB (by positivity)
  intro e
  by_cases he : e ∈ Iic a
  · simp only [g, Pi.mul_apply, ind, indicator_of_mem he, Pi.one_apply, mul_one, f,
      shellSubtractionWeight, Complex.norm_real, Real.norm_of_nonneg
        (by positivity : 0 ≤ (1 + min (max e 0) (max b 0))^m)]
    exact pow_le_pow_left₀ (by positivity) (add_le_add_right ((min_le_left _ _).trans
      (max_le he ha)) 1) m
  · simp only [g, Pi.mul_apply, ind, indicator_of_notMem he, mul_zero, norm_zero]
    positivity

private theorem shell_subtraction_weight_tail {H : Hilbert} (X : Spectrum H)
    {b : ℝ} (hb : 0 ≤ b) (m : ℕ) (v : H.E) :
    (1+b)^m * ‖X.P (Ioi b) v‖ ≤ ‖X.bounded (shellSubtractionWeight b m) v‖ := by
  let f := shellSubtractionWeight b m
  let g := ind (Ioi b) * f
  have hMul := boundedMul X (indBB (measurableSet_Ioi (a := b))) (shellSubtractionWeight_borel b m) v
  rw [boundedInd X measurableSet_Ioi] at hMul
  have hg : g = (↑((1+b)^m) : ℂ) • ind (Ioi b) := by
    funext e
    by_cases he : e ∈ Ioi b
    · have he' : b < e := he
      simp [g, f, ind, he, shellSubtractionWeight, max_eq_left (hb.trans he'.le), max_eq_left hb,
        min_eq_right he'.le]
    · simp [g, ind, he]
  change _ = X.bounded g v at hMul
  rw [hg, boundedSmul X _ (indBB measurableSet_Ioi), boundedInd X measurableSet_Ioi] at hMul
  have hNorm : ‖X.P (Ioi b) (X.bounded f v)‖ ≤ ‖X.bounded f v‖ :=
    impulse_shell_projection_norm X measurableSet_Ioi _
  rw [hMul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (1+b)^m)] at hNorm
  exact hNorm

private theorem shell_subtraction_outside_commutes (c : Constants) {J : Set ℝ} (hJ : MeasurableSet J)
    (b : ℝ) (m : ℕ) (I : Set ℝ) (hI : MeasurableSet I) :
    Function.Commute ((base c).F.energy.P I)
      ((impulseOutsideEnergy completedSectors c hJ).bounded (shellSubtractionWeight b m)) := by
  classical
  let E : Spectrum completedHilbert := (base c).F.energy
  let X := impulseOutsideEnergy completedSectors c hJ
  have hEvents (F : Set ℝ) (hF : MeasurableSet F) : Commute (E.P I) (X.P F) := by
    apply ContinuousLinearMap.ext
    intro v
    apply completedSectors.ext
    intro n
    have hE (z : completedHilbert.E) :
        ∀ᵐ k ∂volume, completedSectors.wave n (E.P I z) k =
          if (freeTotal c.hbar k).1 ∈ I then completedSectors.wave n z k else 0 :=
      energy_wave (x := base c) hI n z
    have hX (z : completedHilbert.E) := impulseOutside_spectral_event completedSectors c hJ hF z n
    filter_upwards [hE (X.P F v), hE v, hX (E.P I v), hX v] with k h₁ h₂ h₃ h₄
    change completedSectors.wave n (E.P I (X.P F v)) k = completedSectors.wave n (X.P F (E.P I v)) k
    rw [h₁, h₃, h₂, h₄]
    split_ifs <;> rfl
  have hOp := bounded_commutes_of_events X (E.P I) hEvents (shellSubtractionWeight_borel b m)
  exact fun v => DFunLike.congr_fun hOp.eq v

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K A : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ} {V : Unitary completedHilbert completedHilbert}

theorem shell_subtraction_outside_tail
    (h : FromRows c s visible first stage K A near T C B V) (hB : 0 < B)
    {J : Set ℝ} (hJ : MeasurableSet J) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ)
    {L : ℝ} (hL : 0 ≤ L)
    (hForm : let W := (impulseOutsideEnergy completedSectors c hJ).bounded (shellSubtractionWeight b m)
      ∀ i {I : Set ℝ}, ShellSubtractionInterval B I →
        ∀ g : Interval c s visible first stage (K i) near (T i) (2*C) I,
          ∀ v ∈ collisionCore (base c), ∀ y, Graph g.generator.operator v y →
            |(⟪W v, W (Complex.I • y)⟫_ℂ).re| ≤ L * ‖W v‖^2)
    (v : completedHilbert.E) (hv : (impulseOutsideEnergy completedSectors c hJ).P (Iic a) v = v)
    (sign : Bool) :
    let X := impulseOutsideEnergy completedSectors c hJ
    let Z := if sign then V else V.symm
    ‖Z v - X.P (Iic b) (Z v)‖ ≤ (Real.exp (L * |-1 / c.hbar|))^8 * ((1+a)/(1+b))^m * ‖v‖ := by
  intro X Z
  let W := X.bounded (shellSubtractionWeight b m)
  let D := (Real.exp (L * |-1 / c.hbar|))^8
  have hD : 0 ≤ D := by positivity
  have hPos : 0 < (1+b)^m := by positivity
  have hBoth := shell_subtraction_weighted_propagation h hB W
    (shell_subtraction_outside_commutes c hJ b m) hL hForm v
  have hBound : ‖W (Z v)‖ ≤ D * ‖W v‖ := by
    cases sign
    · exact hBoth.2
    · exact hBoth.1
  have hTail := (shell_subtraction_weight_tail X hb m (Z v)).trans
    (hBound.trans (mul_le_mul_of_nonneg_left (shell_subtraction_weight_on_cap X ha b m v hv) hD))
  rw [shell_impulse_projection_error X measurableSet_Iic, compl_Iic, div_pow]
  calc
    _ ≤ (D * ((1+a)^m * ‖v‖)) / (1+b)^m := (le_div_iff₀' hPos).mpr hTail
    _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv ((1+a)^m)]; ring

end QG.Scalar.Dynamics.Radiation

namespace QG.Scalar.Dynamics.Radiation

open scoped InnerProductSpace

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K A : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ} {V : Unitary completedHilbert completedHilbert}

/-- Uniform outside-energy form prices on the four original interval
types. The price at a given order precedes every physical scale. -/
def ShellSubtractionOutsideForms
    (c : Constants) (s : Schedule) (visible first : ℕ) (stage : ℕ → ℕ)
    (K : Bool → ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert)
    (T : Bool → ℕ → Op completedHilbert) (C B θ : ℝ)
    (J : ℝ → Set ℝ) (hJ : ∀ d, MeasurableSet (J d)) : Prop :=
  ∀ m : ℕ, ∃ L ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop,
    let W := (impulseOutsideEnergy completedSectors c (hJ d)).bounded
      (shellSubtractionWeight (c.mass * d^(1-θ)) m)
    ∀ i {I : Set ℝ}, ShellSubtractionInterval B I →
      ∀ g : Interval c s visible first stage (K i) near (T i) (2*C) I,
        ∀ v ∈ collisionCore (base c), ∀ y, Graph g.generator.operator v y →
          |(⟪W v, W (Complex.I • y)⟫_ℂ).re| ≤ L * ‖W v‖^2

theorem shell_subtraction_rapid_outside
    (h : FromRows c s visible first stage K A near T C B V) (hB : 0 < B)
    {θ θ' : ℝ} (hGap : θ < θ') (hθ' : θ' < 1)
    {J : ℝ → Set ℝ} (hJ : ∀ d, MeasurableSet (J d))
    (hForms : ShellSubtractionOutsideForms c s visible first stage K near T C B θ J hJ)
    (N : ℝ) :
    ∃ D ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop, ∀ (v : completedHilbert.E) (sign : Bool),
      let X := impulseOutsideEnergy completedSectors c (hJ d)
      let Z := if sign then V else V.symm
      X.P (Iic (c.mass*d^(1-θ'))) v = v →
      ‖Z v - X.P (Iic (c.mass*d^(1-θ))) (Z v)‖ ≤ D*d^(-N)*‖v‖ := by
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hGap' : 0 < θ'-θ := sub_pos.mpr hGap
  obtain ⟨m, hm⟩ := exists_nat_ge (N / (θ'-θ))
  have hm' := (div_le_iff₀ hGap').mp hm
  obtain ⟨L, hL, hLForms⟩ := hForms m
  let F := (Real.exp (L * |-1 / c.hbar|))^8
  have hF : 0 ≤ F := by positivity
  refine ⟨F * 2^m, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hLForms,
      shell_impulse_eventual_rpow_le (A := 1) (B := c.mass)
        (show (0 : ℝ) < 1-θ' by linarith) hMass] with d hd hForm hLarge
  intro v sign X Z hv
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  let a := c.mass*d^(1-θ')
  let b := c.mass*d^(1-θ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hOne : 1 ≤ a := by simpa only [Real.rpow_zero, one_mul] using hLarge
  have hRatio : (1+a)/(1+b) ≤ 2 * d^(θ-θ') := by
    calc
      _ ≤ (2*a)/b := div_le_div₀ (by positivity) (by simpa only [two_mul] using add_le_add_left hOne a) hb (by linarith)
      _ = _ := by
        dsimp only [a, b]
        rw [show 2 * (c.mass*d^(1-θ')) = c.mass * (2*d^(1-θ')) by ring,
          mul_div_mul_left _ _ hMass.ne', mul_div_assoc, ← Real.rpow_sub hd₀,
          show (1-θ')-(1-θ) = θ-θ' by ring]
  have hPower : ((1+a)/(1+b))^m ≤ 2^m * d^(-N) := by
    have hRaise := pow_le_pow_left₀ (show 0 ≤ (1+a)/(1+b) by positivity) hRatio m
    rw [mul_pow, show (d ^ (θ-θ')) ^ m = d^((θ-θ')*(m : ℝ)) by
      rw [Real.rpow_mul hd₀.le, Real.rpow_natCast]] at hRaise
    exact hRaise.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hd (by linarith)) (by positivity))
  have hTail := shell_subtraction_outside_tail h hB (hJ d) ha hb.le m hL hForm v hv sign
  exact hTail.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPower hF)
    (norm_nonneg _)).trans_eq (by ring))

end QG.Scalar.Dynamics.Radiation
