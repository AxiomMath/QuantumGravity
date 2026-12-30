import QG.Scalar.Fields.Newton.Profiles.NewtonMeetingPlacement

/-! Opening count and meeting placement with a shrinking coherent-mean surplus. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open private carrier_rate from QG.Scalar.Fields.Newton.Profiles.NewtonCarrierBands
open private ray_number_tail from QG.Scalar.Laboratory.Newton.Localizers.NewtonRayInitialCount
open private newton_meeting_placement_of_soft from QG.Scalar.Fields.Newton.Profiles.NewtonMeetingPlacement
open private colour_count_error_mono from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoad
open private ray_blocks from QG.Scalar.Laboratory.Newton.Localizers.NewtonRayVacuum
open private weightAmp_budget labelWeight_nonneg labelWeight_mono
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- A surplus of `L^(-1/100)` above the coherent joint mean suffices
for the quadratic count cut at the original `L⁻⁸` error. -/
theorem opening_count_gap {c : Constants} {H : Hilbert} (S : Sectors H)
    {D : ℝ} (hD : 1 ≤ D) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 18) f) ≤ D * L^(1/4 : ℝ) →
      ∀ {A : ℝ}, (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + L^(-1/100:ℝ) ≤ A →
      ∀ {v : H.E}, (S.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4 : ℝ)) →
        let u := S.scaling L (S.displacement (L • f) v)
        ‖u - (S.fock c.hbar).number.P (Iic (A*L^2)) u‖ ≤ (L^8)⁻¹ := by
  obtain ⟨C,hC,moment⟩ := newton_ray_joint_moment (c := c) S 16
  filter_upwards [eventually_ge_atTop (1:ℝ),
    carrier_rate (κ := 2) (N := 1) zero_lt_one zero_le_two
      (mul_nonneg hC (zero_le_one.trans hD)) zero_le_one] with L hL rate
  intro f hf hfW h18 A hA v hv u
  obtain ⟨z,hz,hzN⟩ := hv
  obtain ⟨y,hy,hyN⟩ := moment hL hf hfW (by simpa only [Nat.cast_ofNat] using hz)
  let a := (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re
  let g (t : ℝ) := ((t/L - L*a : ℝ) : ℂ)^16
  let w := S.displacement (L • f) v
  let E := S.jointEnergy c.hbar 1
  let N := (S.fock c.hbar).number
  let r := A*L^2
  have hL₀ := zero_lt_one.trans_le hL
  let G := L * L^(-1/100:ℝ)
  have hG : 0 < G := mul_pos hL₀ (Real.rpow_pos_of_pos hL₀ _)
  have hInv : 0 ≤ (G^16)⁻¹ := by positivity
  have hg : Measurable g := ((measurable_id.div_const L).sub_const _).complex_ofReal.pow_const 16
  have hDom (t : ℝ) : ‖ind (Ioi r) t‖ ≤ (G^16)⁻¹ * ‖g t‖ := by
    by_cases ht : t ∈ Ioi r
    · have hGap : G ≤ t/L - L*a := by
        rw [le_sub_iff_add_le, le_div_iff₀ hL₀]
        calc
          _ = (a+L^(-1/100:ℝ))*L^2 := by dsimp only [G]; ring
          _ ≤ r := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
          _ ≤ t := (show r < t from ht).le
      simp only [show ind (Ioi r) t = 1 by simp [ind, ht], norm_one,
        g, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact (inv_mul_cancel₀ (pow_ne_zero 16 hG.ne')).symm.trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG.le (hGap.trans (le_abs_self _)) 16) hInv)
    · rw [show ind (Ioi r) t = 0 by simp [ind, ht], norm_zero]
      exact mul_nonneg hInv (norm_nonneg _)
  have hI := indBB (show MeasurableSet (Ioi r) from measurableSet_Ioi)
  obtain ⟨q,hq,hqN⟩ := graphOfDomination hI.1 hg hy hInv (ae_of_all _ hDom)
  rw [graphUnique hq (graphBounded E hI w), boundedInd E measurableSet_Ioi] at hqN
  have hPrice := rate (L^(1/4:ℝ)) (by positivity) le_rfl ‖z‖ (norm_nonneg _)
  rw [one_mul, mul_one, mul_assoc C] at hPrice
  have hMoment : ‖y‖ ≤ (2 + C * (D * L^(1/4:ℝ)))^16 * ‖z‖ := by
    refine hyN.trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (add_nonneg zero_le_two (mul_nonneg hC (Real.sqrt_nonneg _)))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h18 hC)) _) (norm_nonneg _)
  have hGapCost : (G^16)⁻¹ = L^(16/100:ℝ) * (L^16)⁻¹ := by
    dsimp only [G]
    rw [mul_pow, mul_inv_rev, ← Real.rpow_mul_natCast hL₀.le,
      show (-1/100:ℝ) * (16:ℕ) = -(16/100:ℝ) by norm_num, Real.rpow_neg hL₀.le, inv_inv]
  have hLoss : L^(16/100:ℝ) ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (16/100:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one L)
  have hzL : ‖z‖ ≤ L := hzN.trans
    ((Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one L))
  have hCut : N.P (Iic r) u = S.scaling L (N.P (Iic r) w) :=
    QG.Scalar.Integration.fock_number_scaling (S.fock c.hbar) hL₀ measurableSet_Iic w
  change ‖S.scaling L w - N.P (Iic r) u‖ ≤ _
  rw [hCut, ← map_sub, LinearIsometryEquiv.norm_map]
  calc
    _ ≤ ‖E.P (Ioi r) w‖ := ray_number_tail S c.quantum r w
    _ ≤ (G^16)⁻¹ * ‖y‖ := hqN
    _ ≤ L^(16/100:ℝ) * ((L^10)⁻¹ * ‖z‖) := by
      rw [hGapCost, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hMoment (by positivity)).trans hPrice) (by positivity)
    _ ≤ L * ((L^10)⁻¹ * L) :=
      mul_le_mul hLoss (mul_le_mul_of_nonneg_left hzL (by positivity)) (by positivity) hL₀.le
    _ = (L^8)⁻¹ := by field_simp

/-- Both meeting placements retain the count ceiling when the positive
meeting energy is allowed to vary down to zero. -/
theorem opening_meeting_placement (c : Constants) (s : Schedule)
    {R B : ℝ} (hR : 1 ≤ R) (hB : 0 < B) :
    ∀ᶠ L : ℝ in atTop, ∀ {A : ℝ}, A ≤ B → ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 65) f) ≤ R * L^(1/4:ℝ) →
      (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + L^(-1/100:ℝ) ≤ A →
      ∀ {v : completedHilbert.E},
        (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v →
        (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4:ℝ)) →
        ‖v‖ ≤ L^(1/4:ℝ) →
        ∀ {d : ℝ}, 0 < d → d ≤ B*L →
          |L * normAmp (toEnergy c f)^2 - d| ≤ d/1000 →
          ∀ i : Bool, ∃ k : ℕ, k % 2 = (if i then 1 else 0) ∧
            c.length * (6/(2:ℝ)^(k*k)) ≤ (Real.sqrt (8*d/c.mass))⁻¹ ∧
            L^(183/256:ℝ) ≤ (2:ℝ)^(k*k) ∧
            ∀ j : ℕ,
              let E : Spectrum completedHilbert := (base c).F.energy
              let w := newtonColourInput c L f v
              let N := E.bounded (fun t => narrow c s j t * narrow c s j t)
              ∀ x, x = w ∨ x = N w →
                finiteCount (base c) ⌈L^4⌉₊ x ∧
                  ∃ y, ‖x - y‖ ≤ 8 * (L^7)⁻¹ ∧ finiteCount (base c) ⌈A*L^2⌉₊ y ∧
                    E.P (newtonColourBand d 3) y = y ∧ newtonLocalVacuum k y = y := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop B,
    opening_count_gap (c := c) completedSectors hR, newton_ray_leg_cut_scaled c R,
    ray_blocks c hB] with L hL hLarge initial cut blocks
  intro A hAB f hf hfW h65 hMean v hvBand hvGraph hvNorm d hd hdUpper hdNear i
  let e := L * normAmp (toEnergy c f)^2
  let a := L^(1/4:ℝ)
  let v₀ := ((a⁻¹ : ℝ) : ℂ) • v
  let D := completedSectors.displacement (L • f)
  let U := completedSectors.scaling L
  let u := U (D v)
  let Q : Spectrum completedHilbert := (base c).F.number
  let n := ⌈A*L^2⌉₊
  have hL₀ := zero_lt_one.trans_le hL
  have ha : 0 < a := Real.rpow_pos_of_pos hL₀ _
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hn : n ≤ ⌈L^4⌉₊ := by
    apply Nat.ceil_mono
    calc
      A * L^2 ≤ L^2 * L^2 := mul_le_mul_of_nonneg_right
        (hAB.trans (hLarge.trans (le_self_pow₀ hL (by decide)))) (sq_nonneg _)
      _ = _ := by ring
  have h18 : normAmp (weightAmp (labelWeight 18) f) ≤ R * L^(1/4:ℝ) := by
    have h := (weightAmp_budget hf (LabelBounds.measurable_labelWeight 18) (hfW 65)
      zero_le_one fun p => by
        rw [abs_of_nonneg (labelWeight_nonneg _ _), abs_of_nonneg (labelWeight_nonneg _ _),
          one_mul]
        exact labelWeight_mono (by decide : 18 ≤ 65) p).2
    exact h.trans ((one_mul _).trans_le h65)
  have hCount : ‖u - Q.P (Iic (n : ℝ)) u‖ ≤ (L^7)⁻¹ := by
    refine (colour_count_error_mono Q (Nat.le_ceil (A*L^2)) u).trans ?_
    refine (initial hf hfW h18 hMean hvGraph).trans ?_
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (by decide))
  have hv₀Band : (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v₀ = v₀ := by
    rw [show v₀ = ((a⁻¹ : ℝ) : ℂ) • v from rfl, map_smul, hvBand]
  have hv₀Norm : ‖v₀‖ ≤ 1 := by
    rw [show v₀ = ((a⁻¹ : ℝ) : ℂ) • v from rfl, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    exact (mul_le_mul_of_nonneg_left hvNorm (inv_nonneg.mpr ha.le)).trans_eq
      (inv_mul_cancel₀ ha.ne')
  obtain ⟨z₀,hz₀,hSoft⟩ := cut hf hfW h65 v₀ hv₀Band hv₀Norm
  let z := (a : ℂ) • z₀
  have huScale : u = (a : ℂ) • U (D v₀) := by
    simp only [u, v₀, map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne',
      Complex.ofReal_one, one_smul]
  have hz : ‖u - z‖ ≤ (L^7)⁻¹ := by
    rw [huScale, show z = (a : ℂ) • z₀ from rfl, ← smul_sub, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ha]
    have haL : a ≤ L := (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one L)
    calc
      _ ≤ a * (L^8)⁻¹ := mul_le_mul_of_nonneg_left hz₀ ha.le
      _ ≤ L * (L^8)⁻¹ := mul_le_mul_of_nonneg_right haL (by positivity)
      _ = _ := by field_simp
  obtain ⟨k₀,k₁,h₀,h₁,entry,order,lower,cap⟩ := blocks
  let k := if i then k₁ else k₀
  have hk : k % 2 = (if i then 1 else 0) := by cases i <;> first | exact h₀ | exact h₁
  have hGap : 6/(2:ℝ)^(k*k) ≤ 6/(2:ℝ)^(k₁*k₁) := by
    cases i
    · exact order
    · exact le_rfl
  have hEntry : L^(-(3/4):ℝ) ≤ c.length * (6/(2:ℝ)^(k*k)) := by
    cases i
    · exact entry
    · exact entry.trans (mul_le_mul_of_nonneg_left order hc.le)
  have hRadius : L^(183/256:ℝ) ≤ (2:ℝ)^(k*k) :=
    lower.trans ((div_le_div_iff_of_pos_left (by norm_num : (0:ℝ) < 6) (by positivity)
      (by positivity)).mp hGap)
  have hVac₀ : newtonLocalVacuum k z₀ = z₀ := by
    apply (newton_ray_vacuum_iff _ _).mpr
    intro m
    filter_upwards [hSoft m] with p hp hne l
    exact (mul_le_mul_iff_right₀ hc).mp ((hp hne l).le.trans hEntry)
  have hVac : newtonLocalVacuum k z = z := by
    rw [show z = (a : ℂ) • z₀ from rfl, map_smul, hVac₀]
  have hSub : newtonColourBand e 1 ⊆ newtonColourBand d 3 := by
    obtain ⟨hLo,hHi⟩ := abs_le.mp (show |e - d| ≤ d/1000 from hdNear)
    apply Icc_subset_Icc
    · change d - 3 * (d/1000) ≤ e - 1 * (e/1000)
      linarith
    · change e + 1 * (e/1000) ≤ d + 3 * (d/1000)
      linarith
  refine ⟨k,hk,(mul_le_mul_of_nonneg_left hGap hc.le).trans (cap d hd hdUpper),hRadius,?_⟩
  intro j
  exact newton_meeting_placement_of_soft c s j k hn hSub hCount hz hVac

end QG.Scalar.Dynamics.Einstein
