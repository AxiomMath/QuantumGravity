import QG.Scalar.Dynamics.Einstein.Fluctuations.JointColumns
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInput
import QG.Scalar.Dynamics.Einstein.Opening.OpeningLoadEnergy
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoad

/-! Energy and ordinary number localization at the entrance to the square cut. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private xWeight_zero_eq from QG.Scalar.Geometry.Flow.AmplitudeCurve
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private colour_count_error_mono from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoad

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

private theorem opening_square_entrance_count {c : Constants} {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ {d : ℝ}, ℓ^(99/100 : ℝ) ≤ d →
      ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight 10) f) →
      normAmp (weightAmp (labelWeight 10) f) ≤ D →
      ∀ {v : completedHilbert.E},
        (completedSectors.jointEnergy c.hbar 1).graphBound 8 v ℓ →
      let u := completedSectors.scaling ℓ (completedSectors.displacement (ℓ • f) v)
      ‖u - (completedSectors.fock c.hbar).number.P (Iic (d^3)) u‖ ≤ (ℓ^3)⁻¹ := by
  obtain ⟨C, hC, hWeyl⟩ := QG.Scalar.Integration.RegisteredQuiet.jointWeyl_power completedSectors c.quantum 8
  let K := (C * (1 + D)^2)^8
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop K] with ℓ hℓ hK
  intro d hd f hf hfWeight hfNorm v hv u
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have hd₀ := (Real.rpow_pos_of_pos hℓ₀ _).trans_le hd
  have hLabel : 1 + normAmp (weightAmp (labelWeight 10) (ℓ • f)) ≤ (1 + D) * ℓ := by
    rw [weightAmp_real_smul, normAmp_real_smul _ hfWeight, abs_of_pos hℓ₀]
    calc
      _ ≤ ℓ + ℓ * D := add_le_add hℓ (mul_le_mul_of_nonneg_left hfNorm hℓ₀.le)
      _ = _ := by ring
  have hScaled : Amplitude (weightAmp (labelWeight 10) (ℓ • f)) := by
    rw [weightAmp_real_smul]
    exact line_valid hfWeight ℓ
  obtain ⟨z, hz, hzNorm⟩ := hv
  obtain ⟨a, ha, haNorm⟩ := hWeyl (line_valid hf ℓ) hScaled hz
  have hWeylNorm : ‖a‖ ≤ ℓ^18 := haNorm.trans (calc
    _ ≤ (C * ((1 + D) * ℓ)^2)^8 * ℓ :=
      mul_le_mul (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.sqrt_nonneg _)) hLabel 2) hC.le) 8)
        hzNorm (norm_nonneg _) (by positivity)
    _ = K * ℓ^17 := by dsimp only [K]; ring
    _ ≤ ℓ * ℓ^17 := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = ℓ^18 := by ring)
  let N := (completedSectors.fock c.hbar).number
  let w := completedSectors.displacement (ℓ • f) v
  obtain ⟨y, hy, hyNorm⟩ := (QG.Scalar.Integration.JointOrders.marginals c.quantum (by norm_num) ha).1
  have hCut : N.P (Iic (d^3)) u = completedSectors.scaling ℓ (N.P (Iic (d^3)) w) :=
    QG.Scalar.Integration.fock_number_scaling (completedSectors.fock c.hbar) hℓ₀ measurableSet_Iic w
  change ‖completedSectors.scaling ℓ w - N.P (Iic (d^3)) u‖ ≤ _
  rw [hCut, ← map_sub, LinearIsometryEquiv.norm_map]
  have hRest : w - N.P (Iic (d^3)) w = N.P (Ioi (d^3)) w := by
    rw [← compl_Iic, sub_eq_iff_eq_add, add_comm]
    exact (outer_projection_compl N measurableSet_Iic w).symm
  have hNested : N.P (Ioi (d^3)) w = N.P (Ioi (d^3)) (N.P (Ici (d^3)) w) := by
    have hInter := N.inter (Ioi (d^3)) (Ici (d^3)) measurableSet_Ioi measurableSet_Ici
    rw [inter_eq_left.mpr Ioi_subset_Ici_self] at hInter
    exact DFunLike.congr_fun hInter w
  have hFloor : ℓ^(7/8 : ℝ) ≤ d :=
    (Real.rpow_le_rpow_of_exponent_le hℓ (by norm_num : (7/8 : ℝ) ≤ 99/100)).trans hd
  have hBudget : ‖y‖ * ℓ^3 ≤ (d^3)^8 := calc
    _ ≤ ℓ^18 * ℓ^3 := mul_le_mul_of_nonneg_right (hyNorm.trans hWeylNorm) (by positivity)
    _ = ℓ^21 := by ring
    _ = (ℓ^(7/8 : ℝ))^24 := by
      rw [← Real.rpow_mul_natCast hℓ₀.le, ← Real.rpow_natCast ℓ 21]
      norm_num
    _ ≤ d^24 := pow_le_pow_left₀ (Real.rpow_nonneg hℓ₀.le _) hFloor 24
    _ = (d^3)^8 := by rw [← pow_mul]
  calc
    ‖w - N.P (Iic (d^3)) w‖ = ‖N.P (Ioi (d^3)) (N.P (Ici (d^3)) w)‖ := by
      rw [hRest, hNested]
    _ ≤ ‖N.P (Ici (d^3)) w‖ := (fromSpectral N).toEvents.contract measurableSet_Ioi _
    _ ≤ ((d^3)^8)⁻¹ * ‖y‖ := QG.Scalar.Integration.RegisteredQuiet.ordinary_tail N (m := 8) (by positivity) hy
    _ = ‖y‖ / (d^3)^8 := by rw [div_eq_mul_inv, mul_comm]
    _ ≤ 1 / ℓ^3 := (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by simpa only [one_mul] using hBudget)
    _ = (ℓ^3)⁻¹ := one_div _

/-- The displaced column admits the narrow energy and cubic number cuts
with inverse-square norm loss at the moving energy floor. -/
theorem opening_square_entrance {c : Constants} {L b : ℕ → ℝ}
    {f : ℕ → Amp} {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0)) (hx : MiddleInput b f)
    (hv : JointColumn (completedSectors.jointEnergy c.hbar 1) L v)
    (hLower : ∀ᶠ n in atTop, L n ^ (-1/100 : ℝ) ≤ normAmp (toEnergy c (f n))^2) :
    ∀ᶠ n in atTop,
      let d := L n * normAmp (toEnergy c (f n))^2
      let u := completedSectors.scaling (L n) (completedSectors.displacement (L n • f n) (v n))
      let E : Spectrum completedHilbert := (base c).F.energy
      ∃ x : completedHilbert.E, ‖x‖ ≤ ‖v n‖ ∧ E.P (newtonColourBand d (1/4)) x = x ∧
        finiteCount (base c) ⌈d^3⌉₊ x ∧ ‖u - x‖ ≤ (L n ^ 2)⁻¹ := by
  have hBounded (m : ℕ) : ∃ D ≥ (0 : ℝ), ∀ᶠ n in atTop,
      normAmp (weightAmp (labelWeight m) (f n)) ≤ D := by
    obtain ⟨D, hD, hs⟩ := hx.size m
    refine ⟨D, hD, ?_⟩
    filter_upwards [hs, hb.eventually_lt_const zero_lt_one] with n hs hb₁
    exact hs.trans (mul_le_of_le_one_right hD hb₁.le)
  obtain ⟨D₁₀, hD₁₀, hWeight₁₀⟩ := hBounded 10
  obtain ⟨D₁₇, _, hWeight₁₇⟩ := hBounded 17
  have hJoint (m : ℕ) : ∀ᶠ n in atTop,
      (completedSectors.jointEnergy c.hbar 1).graphBound (m : ℝ) (v n) (L n^(1/4 : ℝ)) := by
    obtain ⟨B, _, hGraph⟩ := hv m (1/8) (by norm_num)
    filter_upwards [hGraph, hL.eventually_gt_atTop (0 : ℝ),
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/8)).comp hL).eventually_ge_atTop B]
      with n hGraph hPos hB
    obtain ⟨y, hy, hyNorm⟩ := hGraph
    refine ⟨y, hy, hyNorm.trans ?_⟩
    calc
      _ ≤ L n^(1/8 : ℝ) * L n^(1/8 : ℝ) :=
        mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hPos.le _)
      _ = _ := by rw [← Real.rpow_add hPos]; norm_num
  filter_upwards [hLower, hWeight₁₀, hWeight₁₇, hJoint 8, hJoint 16,
    hL.eventually_ge_atTop (2 : ℝ),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hL).eventually_ge_atTop D₁₇,
    hL.eventually (opening_energy_width (c := c) completedSectors (by norm_num : 0 < (1/4 : ℝ))),
    hL.eventually (opening_square_entrance_count (c := c) hD₁₀)]
    with n hLower hWeight₁₀ hWeight₁₇ hv₈ hv₁₆ hLarge hD₁₇ hEnergy hCount
  intro d u E
  have hLn : 1 ≤ L n := (by norm_num : (1 : ℝ) ≤ 2).trans hLarge
  have hPos := zero_lt_one.trans_le hLn
  have hfEnergy : Amplitude (toEnergy c (f n)) := by
    simpa only [X, xWeight_zero_eq] using (newton_energy_label c 0 (hx.valid n) (hx.weighted n 1)).1
  have hd : L n^(99/100 : ℝ) ≤ d := calc
    _ = L n * L n^(-1/100 : ℝ) := by
      rw [mul_comm, ← Real.rpow_add_one hPos.ne']
      norm_num
    _ ≤ d := mul_le_mul_of_nonneg_left hLower hPos.le
  have hFree := NewtonWeight.joint.free (c := c) (S := completedSectors)
    (by norm_num : (0 : ℝ) ≤ 16) hv₁₆
  have hCutE : ‖u - E.P (newtonColourBand d (1/4)) u‖ ≤ (L n^8)⁻¹ :=
    hEnergy (hx.valid n) (hx.weighted n) hfEnergy hLower (hWeight₁₇.trans hD₁₇) hFree
  have hvCount : (completedSectors.jointEnergy c.hbar 1).graphBound 8 (v n) (L n) := by
    obtain ⟨y, hy, hyNorm⟩ := hv₈
    refine ⟨y, hy, hyNorm.trans ?_⟩
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hLn (by norm_num : (1/4 : ℝ) ≤ 1)
  let N : Spectrum completedHilbert := (base c).F.number
  have hCutN : ‖u - N.P (Iic (⌈d^3⌉₊ : ℝ)) u‖ ≤ (L n^3)⁻¹ :=
    (colour_count_error_mono N (Nat.le_ceil (d^3)) u).trans
      (hCount hd (hx.valid n) (hx.weighted n 10) hWeight₁₀ hvCount)
  obtain ⟨_, hxCount, hxEnergy, hxNorm, hxError⟩ :=
    newton_colour_cut c (d - (1/4)*(d/1000)) (d + (1/4)*(d/1000)) ⌈d^3⌉₊ u
  have huNorm : ‖u‖ = ‖v n‖ := by simp only [u, LinearIsometryEquiv.norm_map]
  refine ⟨_, hxNorm.trans_eq huNorm, hxEnergy, hxCount, hxError.trans ?_⟩
  calc
    _ ≤ (L n^8)⁻¹ + (L n^3)⁻¹ := add_le_add hCutE hCutN
    _ ≤ (L n^3)⁻¹ + (L n^3)⁻¹ := add_le_add
      (inv_anti₀ (pow_pos hPos 3) (pow_le_pow_right₀ hLn (by decide : (3 : ℕ) ≤ 8))) le_rfl
    _ = 2 / L n^3 := by rw [div_eq_mul_inv, two_mul]
    _ ≤ 1 / L n^2 := (div_le_div_iff₀ (pow_pos hPos 3) (pow_pos hPos 2)).mpr (calc
      _ ≤ L n * L n^2 := mul_le_mul_of_nonneg_right hLarge (by positivity)
      _ = _ := by ring)
    _ = _ := one_div _

end QG.Scalar.Dynamics.Einstein
