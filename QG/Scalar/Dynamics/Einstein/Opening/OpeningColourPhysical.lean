import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInstalled
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoad
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayTests
import QG.Scalar.Dynamics.Einstein.Opening.OpeningCountGap
import QG.Scalar.Dynamics.Einstein.Opening.OpeningLoadEnergy

/-! The actual installed colour on a prescribed moving energy interval. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral Fields
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Laboratory (NewtonColourRows newtonColourBand newton_colour_installed newton_ray_weight newton_colour_cut)
open private colour_replace from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInverse
open private colour_count_error_mono from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoad
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
    {C B : ℝ} {V : Unitary completedHilbert completedHilbert}

/-- A single installed interval at the specified energy works for every
incident vector on the order-16 joint ball, for both orientations. -/
theorem opening_colour_physical (installed : Installed c s visible first stage K near T C B V)
    (hC : 0 ≤ C) (hB : 0 < B)
    (rows : ∀ᶠ d : ℝ in atTop, NewtonColourRows c s visible first stage K near T d) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      Amplitude (toEnergy c f) → L^(-1/100:ℝ) ≤ normAmp (toEnergy c f)^2 →
      normAmp (weightAmp (labelWeight 65) f) ≤ L^(1/4:ℝ) →
      (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + L^(-1/100:ℝ) ≤ 1 →
      ∀ {d : ℝ}, L^(99/100:ℝ) ≤ d → |L * normAmp (toEnergy c f)^2 - d| ≤ d/4000 →
      ∃ (A : Set ℝ) (F : Interval c s visible first stage K near T C A),
        MeasurableSet A ∧ newtonColourBand d 4 ⊆ A ∧ A ⊆ Icc (d/4) (4*d) ∧
        ∀ {v : completedHilbert.E},
        (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4:ℝ)) →
        let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
        let t := -1 / c.hbar
        ‖V u - F.flow t u‖ ≤ (L^6)⁻¹ ∧ ‖V.symm u - F.flow (-t) u‖ ≤ (L^6)⁻¹ := by
  obtain ⟨d₀, hInstalled⟩ := eventually_atTop.mp ((newton_colour_installed installed hC hB).and rows)
  filter_upwards [opening_energy_width (c := c) completedSectors (by norm_num : 0 < (1/4:ℝ)),
    opening_count_gap (c := c) completedSectors (D := 1) le_rfl,
    eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99/100)).eventually_ge_atTop d₀,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually_ge_atTop (8:ℝ)]
    with L load count hL hLarge hRate
  intro f hf hW hEnergy hLower h65 hMean d hd hDrift
  have hL₀ := zero_lt_one.trans_le hL
  have hd₀ := (Real.rpow_pos_of_pos hL₀ _).trans_le hd
  obtain ⟨select, form⟩ := hInstalled d (hLarge.trans hd)
  obtain ⟨A, F, hA, inside, hRange, test⟩ := select form
  refine ⟨A, F, hA, inside, hRange, ?_⟩
  intro v hv u t
  let E : Spectrum completedHilbert := (base c).F.energy
  let N : Spectrum completedHilbert := (base c).F.number
  let e := L * normAmp (toEnergy c f)^2
  let lo := e - (1/4:ℝ)*(e/1000)
  let hi := e + (1/4:ℝ)*(e/1000)
  let n := ⌈d^4⌉₊
  let w := E.P (Icc lo hi) (N.P (Iic (n : ℝ)) u)
  have h17 := newton_ray_weight hf hW h65 (by decide : 17 ≤ 65)
  have h18 := newton_ray_weight hf hW h65 (by decide : 18 ≤ 65)
  have hFree := QG.Scalar.Laboratory.NewtonWeight.joint.free (c := c) (S := completedSectors)
    (by norm_num : (0:ℝ) ≤ 16) hv
  have hCutE : ‖u - E.P (Icc lo hi) u‖ ≤ (L^8)⁻¹ :=
    load hf hW hEnergy hLower h17 hFree
  have hFour : L^2 ≤ d^4 := calc
    _ ≤ (L^(99/100:ℝ))^4 := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_mul_natCast hL₀.le]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hL₀.le _) hd 4
  have hCutN : ‖u - N.P (Iic (n : ℝ)) u‖ ≤ (L^8)⁻¹ := by
    have hCut := count hf hW (by simpa only [one_mul] using h18) hMean hv
    rw [one_mul] at hCut
    exact (colour_count_error_mono N (hFour.trans (Nat.le_ceil _)) u).trans hCut
  obtain ⟨_, hn, _, hwN, hwErr⟩ := newton_colour_cut c lo hi n u
  have hErr : ‖u - w‖ ≤ 2*(L^8)⁻¹ :=
    hwErr.trans ((add_le_add hCutE hCutN).trans_eq (two_mul _).symm)
  have hSub : Icc lo hi ⊆ newtonColourBand d 1 := by
    obtain ⟨hLo, hHi⟩ := abs_le.mp (show |e - d| ≤ d/4000 from hDrift)
    dsimp only [lo, hi, newtonColourBand]
    apply Icc_subset_Icc <;> linarith only [hLo, hHi, hd₀.le]
  have hFix : E.P (newtonColourBand d 1) w = w :=
    outer_projection_of_subset E measurableSet_Icc measurableSet_Icc hSub (N.P (Iic (n : ℝ)) u)
  obtain ⟨direct, inverse⟩ := test w hFix hn
  obtain ⟨y, hy, hyN⟩ := hv
  obtain ⟨z, hz, hzN⟩ := powerMono (completedSectors.joint_nonnegative c.quantum zero_le_one)
    (by norm_num : (0:ℝ) ≤ 16) hy
  rw [← (powerZero _ _ _).mp hz] at hzN
  have huNorm : ‖u‖ = ‖v‖ := by simp only [u, LinearIsometryEquiv.norm_map]
  have hwL : ‖w‖ ≤ L := hwN.trans (huNorm.trans_le (hzN.trans (hyN.trans
    ((Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one L)))))
  have hDPow : L^(15/2:ℝ) ≤ d^8 := calc
    _ ≤ L^((99/100:ℝ)*(8:ℕ)) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    _ = (L^(99/100:ℝ))^8 := Real.rpow_mul_natCast hL₀.le _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hL₀.le _) hd 8
  have hInvD : (d^8)⁻¹ ≤ L^(-15/2:ℝ) := by
    rw [neg_div, Real.rpow_neg hL₀.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hL₀ _) hDPow
  have hInvL : (L^8)⁻¹ ≤ L^(-13/2:ℝ) := by
    rw [← Real.rpow_natCast L 8, ← Real.rpow_neg hL₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hScaled : (d^8)⁻¹ * ‖w‖ ≤ L^(-13/2:ℝ) := calc
    _ ≤ L^(-15/2:ℝ)*L :=
      mul_le_mul hInvD hwL (norm_nonneg _) (Real.rpow_nonneg hL₀.le _)
    _ = L^(-15/2:ℝ)*L^(1:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hL₀]; congr 1; norm_num
  have cost : 2*‖u-w‖ + 4*(d^8)⁻¹*‖w‖ ≤ (L^6)⁻¹ := calc
    _ ≤ 2*(2*(L^8)⁻¹) + 4*L^(-13/2:ℝ) := by
      rw [mul_assoc 4]
      exact add_le_add (mul_le_mul_of_nonneg_left hErr (by norm_num))
        (mul_le_mul_of_nonneg_left hScaled (by norm_num))
    _ ≤ 8*L^(-13/2:ℝ) := by linarith only [hInvL]
    _ ≤ L^(1/2:ℝ)*L^(-13/2:ℝ) := mul_le_mul_of_nonneg_right hRate (Real.rpow_nonneg hL₀.le _)
    _ = _ := by
      rw [← Real.rpow_add hL₀, ← Real.rpow_natCast L 6, ← Real.rpow_neg hL₀.le]
      congr 1
      norm_num
  exact ⟨(colour_replace V (F.flow t) u w).trans ((add_le_add le_rfl direct).trans cost),
    (colour_replace V.symm (F.flow (-t)) u w).trans ((add_le_add le_rfl inverse).trans cost)⟩

end QG.Scalar.Dynamics.Einstein
