import QG.Scalar.Dynamics.Einstein.Opening.OpeningSymbol
import QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

/-! The retained opening velocity in physical displacement coordinates. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open private newtonChargeWeight_dilate from QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling
open private dilate_add_amp dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem opening_dilate_one (f : Amp) : dilate 1 f = f := by
  funext k i
  simp [dilate]

private theorem opening_dilate_real_smul (l a : ℝ) (f : Amp) :
    dilate l (a • f) = a • dilate l f :=
  dilate_smul_amp l (a : ℂ) f

private theorem opening_dilate_sum (l : ℝ) (I : Finset ℕ) (f : ℕ → Amp) :
    dilate l (∑ i ∈ I, f i) = ∑ i ∈ I, dilate l (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    funext k i
    simp [dilate]
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, dilate_add_amp, ih]

private theorem opening_charge_dilate (c : Constants) {l : ℝ} (hl : 0 < l)
    (B t : ℝ) (f : Amp) :
    dilate l (weightAmp (newtonChargeWeight c l B t) f) =
      l • weightAmp (newtonChargeWeight c 1 B t) (dilate l (l • f)) := by
  have hWeight (k : Space3) : newtonChargeWeight c l B t (l • k) =
      l^2 * newtonChargeWeight c 1 B t k := by
    rw [newtonChargeWeight_dilate c hl]
    simp only [newtonChargeWeight, one_mul]
  funext k i
  simp only [dilate, weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
    hWeight, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

private theorem opening_centre_dilate (c : Constants) {l : ℝ} (hl : 0 < l)
    (B t : ℝ) (f : Amp) :
    newtonProfileCentre c l B t f =
      newtonProfileCentre c 1 B t (dilate l (l • f)) := by
  have hInput : dilate l (l • f) = (l : ℂ) • dilate l f :=
    dilate_smul_amp l (l : ℂ) f
  have hPair (g : Amp) : pairAmp (dilate l (l • f)) g =
      (l : ℂ) * pairAmp (dilate l f) g :=
    (congrArg (fun p => pairAmp p g) hInput).trans
      (by rw [pair_smul_left, Complex.conj_ofReal])
  unfold newtonProfileCentre
  rw [← dilate_pair hl f (weightAmp (newtonChargeWeight c l B t) f),
    opening_charge_dilate c hl]
  change (pairAmp (dilate l f) ((l : ℂ) • _)).re = _
  rw [pair_smul_right, hPair]

private theorem opening_profile_dilate (c : Constants) {l : ℝ} (hl : 0 < l)
    (B t u : ℝ) (f : Amp) (χ ψ : ℝ → ℝ) (x z : ℝ) :
    dilate l (broadProfileDirection χ ψ x z
      (Complex.I • weightAmp (newtonChargeWeight c l B t) f)
      (Complex.I • weightAmp (newtonChargeWeight c l B u) f)) =
    l • broadProfileDirection χ ψ x z
      (Complex.I • weightAmp (newtonChargeWeight c 1 B t) (dilate l (l • f)))
      (Complex.I • weightAmp (newtonChargeWeight c 1 B u) (dilate l (l • f))) := by
  simp only [broadProfileDirection, dilate_add_amp, opening_dilate_real_smul,
    dilate_smul_amp, opening_charge_dilate c hl, smul_add]
  rw [smul_comm Complex.I l, smul_comm Complex.I l,
    smul_comm (χ x * deriv ψ z) l, smul_comm (deriv χ x * ψ z) l]

variable {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)

private theorem opening_cubic_scalar_dilate (i : ℕ) (l : ℝ) (f : Amp) :
    newtonCubicScalar C w i l f = newtonCubicScalar C w i 1 (dilate l (l • f)) := by
  simp only [newtonCubicScalar, one_smul, opening_dilate_one]

private theorem opening_cubic_velocity_dilate (i : ℕ) {l : ℝ} (hl : 1 ≤ l)
    {f : Amp} (hf : Amplitude f) :
    let X := dilate l (l • f)
    let hX : Amplitude X := dilate_valid (zero_lt_one.trans_le hl) (line_valid hf l)
    dilate l (newtonCubicVelocity C w i hl hf) =
      newtonCubicVelocity C w i (L := 1) le_rfl hX := by
  intro X hX
  have hVelocity {Y : Amp} (hY : Amplitude Y) (h : Y = X) :
      idealColourVelocity completedSectors c (newtonCubicBlock C w i) hX =
        idealColourVelocity completedSectors c (newtonCubicBlock C w i) hY := by
    subst Y
    rfl
  simp only [newtonCubicVelocity, dilate_inverse (zero_lt_one.trans_le hl),
    inv_one, opening_dilate_one]
  exact hVelocity _ (by rw [one_smul, opening_dilate_one])

private theorem opening_near_dilate (δ a : ℝ) (j i : ℕ) {l : ℝ} (hl : 1 ≤ l)
    {f : Amp} (hf : Amplitude f) :
    let X := dilate l (l • f)
    let hX : Amplitude X := dilate_valid (zero_lt_one.trans_le hl) (line_valid hf l)
    dilate l (broadNearDirection C w δ a j hl hf i) =
      broadNearDirection C w δ a j (l := 1) le_rfl hX i := by
  intro X hX
  have hp := zero_lt_one.trans_le hl
  have hCoeff (φ α : ℝ) :
      (-(l * (2 * φ * (α / l^2) * 1)) / c.hbar) * l =
        -(1 * (2 * φ * α * 1)) / c.hbar := by
    field_simp [hp.ne', c.quantum.ne']
  simp only [broadNearDirection, opening_centre_dilate c hp, opening_cubic_scalar_dilate C w i l f,
    one_pow, div_one, newtonCubicDirection, dilate_add_amp]
  congr 1
  · conv_lhs =>
      rw [opening_dilate_real_smul, opening_profile_dilate c hp, smul_smul, hCoeff]
  · conv_lhs =>
      rw [opening_dilate_real_smul, opening_cubic_velocity_dilate C w i hl hf]

/-- The opening speed at physical scale is exactly the scale-one speed
at the laboratory input, with the same two finite shell lists. -/
theorem broad_speed_dilate (δ a : ℝ) (j : ℕ) (M T : Finset ℕ)
    {l : ℝ} (hl : 1 ≤ l) {f : Amp} (hf : Amplitude f) :
    let X := dilate l (l • f)
    let hX : Amplitude X := dilate_valid (zero_lt_one.trans_le hl) (line_valid hf l)
    dilate l (openingSpeed C w δ a j M T hl hf) =
      openingSpeed C w δ a j M T (L := 1) le_rfl hX := by
  intro X hX
  simp only [openingSpeed, middleSpeed, dilate_add_amp, opening_dilate_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => opening_near_dilate C w δ a j i hl hf
  · exact Finset.sum_congr rfl fun i _ => opening_cubic_velocity_dilate C w i hl hf

end QG.Scalar.Dynamics.Radiation
