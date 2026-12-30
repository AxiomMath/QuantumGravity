import QG.Scalar.Dynamics.Einstein.Opening.OpeningChargeWeights
import QG.Scalar.Dynamics.Einstein.Opening.OpeningLocalVelocity
import QG.Scalar.Dynamics.Einstein.Opening.OpeningScalarPrice

/-! Separate the term transporting mass between frequencies from
the two radial terms of the same ordered generator. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private middle_velocity_ae_zero from QG.Scalar.Dynamics.Einstein.Rotations.MiddleSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {N : ℕ} {c : Constants} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ) {L : ℝ} {f : Amp}

def openingProfile (L : ℝ) (f : Amp) (i : ℕ) : ℝ :=
  let R := idealColourCutRadius w i
  let u := w.J i
  newtonColourLogFactor δ a u (newtonProfileCentre c L (r j) (1/R) f) *
    newtonColourAffineFactor δ u (newtonProfileCentre c L (r j) (u^32/R) f)

def openingNearForce (hL : 1 ≤ L) (hf : Amplitude f) (i : ℕ) : Amp :=
  (openingProfile w δ a j L f i)^2 • newtonCubicVelocity C w i hL hf

theorem opening_profile_bound (L : ℝ) (f : Amp) (i : ℕ) :
    |openingProfile w δ a j L f i| ≤ 1 := by
  unfold openingProfile
  dsimp only
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (newtonColourLogFactor_abs_le_one ..)).trans (newtonColourAffineFactor_abs_le_one ..)

theorem opening_near_zero (hL : 1 ≤ L) (hf : Amplitude f) (i : ℕ)
    (hp : openingProfile w δ a j L f i = 0) :
    openingNearForce C w δ a j hL hf i = 0 ∧ broadNearDirection C w δ a j hL hf i = 0 := by
  constructor
  · rw [openingNearForce,hp,zero_pow (by decide : (2:ℕ) ≠ 0),zero_smul]
  · unfold broadNearDirection newtonCubicDirection
    dsimp only
    unfold openingProfile at hp
    dsimp only at hp
    rw [hp,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,zero_mul,mul_zero,neg_zero,
      zero_div,zero_smul,zero_smul,add_zero]

theorem opening_near_diagonal (hL : 1 ≤ L) (hf : Amplitude f) (i : ℕ) :
    ∃ b : Space3 → ℝ, ∀ k, broadNearDirection C w δ a j hL hf i k =
      openingNearForce C w δ a j hL hf i k + Complex.I • ((b k : ℂ) • f k) := by
  let R := idealColourCutRadius w i
  let u := w.J i
  let χ := newtonColourLogFactor δ a u
  let ψ := newtonColourAffineFactor δ u
  let q := newtonProfileCentre c L (r j) (1/R) f
  let z := newtonProfileCentre c L (r j) (u^32/R) f
  let φ := χ q * ψ z
  let α := newtonCubicScalar C w i L f / L^2
  let U := newtonChargeWeight c L (r j) (1/R)
  let V := newtonChargeWeight c L (r j) (u^32/R)
  let b := -(L*(2*φ*α*1))/c.hbar
  refine ⟨fun k => b * (χ q * deriv ψ z * V k + deriv χ q * ψ z * U k),?_⟩
  intro k
  change (b • ((χ q * deriv ψ z) • (Complex.I • weightAmp V f) +
      (deriv χ q * ψ z) • (Complex.I • weightAmp U f)) +
        openingNearForce C w δ a j hL hf i) k = _
  rw [Pi.add_apply,add_comm]
  congr 1
  funext l
  simp only [Pi.smul_apply, Pi.add_apply, weightAmp, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring

theorem opening_near_valid (hL : 1 ≤ L) (hf : Amplitude f)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f)) (i : ℕ) :
    let u := openingNearForce C w δ a j hL hf i
    let g := broadNearDirection C w δ a j hL hf i
    (Amplitude u ∧ ∀ m, Amplitude (weightAmp (labelWeight m) u)) ∧
    (Amplitude g ∧ ∀ m, Amplitude (weightAmp (labelWeight m) g)) := by
  let P (v : Amp) := Amplitude v ∧ ∀ m, Amplitude (weightAmp (labelWeight m) v)
  have add {x y : Amp} (hx : P x) (hy : P y) : P (x+y) := by
    refine ⟨amplitude_add hx.1 hy.1,?_⟩
    intro m
    rw [weighted_amp_add]
    exact amplitude_add (hx.2 m) (hy.2 m)
  have scale (t : ℝ) {x : Amp} (hx : P x) : P (t • x) := by
    refine ⟨line_valid hx.1 _,?_⟩
    intro m
    rw [weightAmp_real_smul]
    exact line_valid (hx.2 m) t
  have charge (t : ℝ) : P (Complex.I • weightAmp (newtonChargeWeight c L (r j) t) f) := by
    have h := opening_charge_weights c L (r j) t hf hw
    exact ⟨h.1,fun m => (h.2 m).1⟩
  obtain ⟨_,_,hv⟩ := broad_velocity_weight C w
  have hU : P (openingNearForce C w δ a j hL hf i) :=
    scale _ ⟨(hv hL i 0 hf).1,fun m => (hv hL i m hf).2.1⟩
  exact ⟨hU,add (scale _ (add (scale _ (charge _)) (scale _ (charge _)))) hU⟩

theorem opening_near_support (hL : 1 ≤ L) (hf : Amplitude f) (i : ℕ) :
    ∀ᵐ k ∂volume, 6*L + L/c.length < ‖k‖ → broadNearDirection C w δ a j hL hf i k = 0 := by
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hJ : 1 ≤ r j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hLamp : L * (Real.sqrt (r j))⁻¹ ≤ L :=
    mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hJ))
  filter_upwards [middle_velocity_ae_zero C w i hL hf] with k hk h
  have hFreq : L < frequency c k :=
    (div_lt_iff₀' hc).mp ((le_add_of_nonneg_left (by positivity : 0 ≤ 6*L)).trans_lt h)
  have hW (t : ℝ) : weightAmp (newtonChargeWeight c L (r j) t) f k = 0 := by
    rw [weightAmp,newtonChargeWeight,ite_eq_right (not_le.mpr (hLamp.trans_lt hFreq)),
      Complex.ofReal_zero,zero_smul]
  have hLarge := (le_add_of_nonneg_right (by positivity : 0 ≤ L/c.length)).trans_lt h
  simp only [broadNearDirection,newtonCubicDirection,broadProfileDirection,Pi.smul_apply,
    Pi.add_apply,hW,hk hLarge,smul_zero,add_zero]

end QG.Scalar.Dynamics.Einstein
