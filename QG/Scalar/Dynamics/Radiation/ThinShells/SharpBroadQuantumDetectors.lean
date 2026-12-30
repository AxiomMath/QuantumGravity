import QG.Scalar.Dynamics.Radiation.ThinShells.BroadHitMenu
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadQuantumModes

/-! Selected occupation projections obtained from quantum reference menus. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)
open private annulus_indicator_valid from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private smul_amp_indicator from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- A totally bounded set of quantum reference columns at each dyad
supplies a finite menu of selected occupation projections. -/
theorem broad_quantum_detectors (c : Constants) (A : ℕ → Set completedHilbert.E)
    (hA : ∀ j, TotallyBounded (A j)) :
    ∃ G, BroadHitMenu c G ∧
      ∀ {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}, Tendsto L atTop atTop →
        BroadInputs (base c) L R D v → ∀ p > (0 : ℝ), ∀ᶠ n in atTop,
        ∀ j, (L n)^(99/100 : ℝ) / 8 ≤ c.mass * r j → c.mass * r j ≤ 8 * L n →
        ∀ f : Amp, Amplitude f →
        (L n)^(-1/16 : ℝ) ≤ normAmp ((newtonHitBand c j).indicator (dilate (L n) f)) →
        (∃ w : completedHilbert.E, boundedEnergy (base c) ((L n)^(1/2 : ℝ)) w ∧
          3/4 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 ∧ ∃ z ∈ A j,
            ‖z - completedSectors.scaling (L n) (completedSectors.displacement (L n • f) w)‖ ≤
              1/16) →
        ∃ P ∈ G j,
          let u := completedSectors.scaling (L n) (completedSectors.displacement (L n • f) (v n))
          ‖u - P u‖ ≤ (L n)^(-p) * D n := by
  have hDyad (j : ℕ) : 1 ≤ r j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hBand (j : ℕ) : MeasurableSet (newtonHitBand c j) :=
    (show Measurable (frequency c) from measurable_const.mul measurable_norm) measurableSet_Icc
  obtain ⟨B₀, hModes⟩ := eventually_atTop.mp broad_quantum_modes
  let E (j : ℕ) : Finset Amp :=
    if hj : B₀ ≤ r j then (hModes (r j) hj (hBand j) (hA j)).choose else ∅
  have hE (j : ℕ) (g : Amp) (hg : g ∈ E j) :
      Amplitude g ∧ pairAmp g g = 1 ∧ ∀ᵐ k ∂volume, k ∉ newtonHitBand c j → g k = 0 := by
    by_cases hj : B₀ ≤ r j
    · simp only [E, dite_eq_left hj] at hg
      exact (hModes (r j) hj (hBand j) (hA j)).choose_spec.1 g hg
    · simp [E, hj] at hg
  let mode (j : ℕ) (g : ↥(E j)) (_ : Fin 1) := g.val
  have hmValid (j : ℕ) (g : ↥(E j)) (i : Fin 1) : Amplitude (mode j g i) :=
    (hE j g.val g.property).1
  have hmOrtho (j : ℕ) (g : ↥(E j)) (i k : Fin 1) :
      pairAmp (mode j g i) (mode j g k) = if i = k then 1 else 0 := by
    rw [ite_eq_left (Subsingleton.elim i k)]
    exact (hE j g.val g.property).2.1
  let cap (j : ℕ) : ℕ := ⌊(r j)^(3/2 : ℝ)⌋₊
  let P (j : ℕ) (g : ↥(E j)) :=
    1 - newton_hit_occupation_cut completedSectors (mode j g) (hmValid j g) (hmOrtho j g) (cap j)
  refine ⟨fun j => range (P j), ?_, ?_⟩
  · intro j
    refine ⟨finite_range _, ?_⟩
    rintro _ ⟨g, rfl⟩
    refine ⟨newton_hit_occupation_complement_star _ _ _ _, ?_,
      newton_hit_detector (mode j g) (hmValid j g) (hmOrtho j g)
        (fun _ => (hE j g.val g.property).2.2) _⟩
    let N := (completedSectors.fock c.hbar).number
    have hZero : P j g * N.P (Iic ((r j)^(3/2 : ℝ))) = 0 :=
      newton_hit_occupation_complement_number _ _ _ c
        (Real.rpow_nonneg (zero_le_one.trans (hDyad j)) _)
    have hSub : Iic (r j) ⊆ Iic ((r j)^(3/2 : ℝ)) :=
      Iic_subset_Iic.mpr (Real.self_le_rpow_of_one_le (hDyad j) (by norm_num))
    have hProj : N.P (Iic ((r j)^(3/2 : ℝ))) * N.P (Iic (r j)) = N.P (Iic (r j)) := by
      rw [← N.inter _ _ measurableSet_Iic measurableSet_Iic, inter_eq_right.mpr hSub]
    change P j g * N.P (Iic (r j)) = 0
    rw [← hProj, ← mul_assoc, hZero, zero_mul]
  intro L R D v hL h p hp
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let a := (8 * c.mass)⁻¹
  let K₀ := 8 / c.mass
  let K := max K₀ (K₀^(3/2 : ℝ))
  have ha : 0 < a := inv_pos.mpr (by positivity)
  have hK₀ : 0 < K₀ := div_pos (by norm_num) hMass
  have hK : 0 < K := hK₀.trans_le (le_max_left _ _)
  let C := max (max a⁻¹ K₀) (max 4 B₀)
  have hRate := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).comp hL).eventually_ge_atTop C
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hRate, hL.eventually (broad_selected_band c hK₀),
    h.selected_suppression hL hK hp] with n hl hLarge hCount hSuppress
  intro j hLo hHi f hf hfNorm hReference
  let l := L n
  let B := r j
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hB : 0 < B := zero_lt_one.trans_le (hDyad j)
  have hBA : a * l^(99/100 : ℝ) ≤ B := by
    dsimp only [a]
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ (by positivity : 0 < 8 * c.mass)).mpr
    nlinarith only [(div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mp hLo]
  have hBK : B ≤ K₀ * l := by
    dsimp only [K₀]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hMass).mpr (by simpa only [mul_comm B] using hHi)
  have hLower : l^(49/50 : ℝ) ≤ B := calc
    _ = a * (a⁻¹ * l^(49/50 : ℝ)) := by rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    _ ≤ a * (l^(1/100 : ℝ) * l^(49/50 : ℝ)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ((le_max_left a⁻¹ K₀).trans ((le_max_left _ _).trans hLarge))
        (by positivity)) ha.le
    _ = a * l^(99/100 : ℝ) := by rw [← Real.rpow_add hl₀]; norm_num
    _ ≤ _ := hBA
  have hUpper : B ≤ l^(101/100 : ℝ) := calc
    _ ≤ K₀ * l := hBK
    _ ≤ l^(1/100 : ℝ) * l := mul_le_mul_of_nonneg_right
      ((le_max_right a⁻¹ K₀).trans ((le_max_left _ _).trans hLarge)) hl₀.le
    _ = _ := by rw [← Real.rpow_add_one hl₀.ne']; norm_num
  have hFour : 4 ≤ l^(1/100 : ℝ) :=
    (le_max_left 4 B₀).trans ((le_max_right _ _).trans hLarge)
  have hB₀ : B₀ ≤ r j := calc
    _ ≤ l^(1/100 : ℝ) := (le_max_right 4 B₀).trans ((le_max_right _ _).trans hLarge)
    _ ≤ l^(49/50 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    _ ≤ _ := hLower
  have hFloor : (⌊l⌋₊ : ℝ) ≤ B^(3/2 : ℝ) := calc
    _ ≤ l := Nat.floor_le hl₀.le
    _ ≤ l^((49/50 : ℝ) * (3/2)) := Real.self_le_rpow_of_one_le hl (by norm_num)
    _ = (l^(49/50 : ℝ))^(3/2 : ℝ) := Real.rpow_mul hl₀.le _ _
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hLower (by norm_num)
  have hCap : (cap j : ℝ) ≤ K * l^(3/2 : ℝ) := calc
    _ ≤ B^(3/2 : ℝ) := Nat.floor_le (by positivity)
    _ ≤ (K₀ * l)^(3/2 : ℝ) := Real.rpow_le_rpow hB.le hBK (by norm_num)
    _ = K₀^(3/2 : ℝ) * l^(3/2 : ℝ) := Real.mul_rpow hK₀.le hl₀.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  let aLab : Amp := (l : ℂ) • dilate l f
  have hfDilated : Amplitude (dilate l f) := dilate_valid hl₀ hf
  have haLab : Amplitude aLab := amplitude_smul _ hfDilated
  have hRestriction : normAmp ((newtonHitBand c j).indicator aLab) =
      l * normAmp ((newtonHitBand c j).indicator (dilate l f)) := by
    rw [show (newtonHitBand c j).indicator aLab =
      (l : ℂ) • (newtonHitBand c j).indicator (dilate l f) from (smul_amp_indicator _ _ _).symm,
      normAmp_smul_eq (annulus_indicator_valid (hBand j) hfDilated),
      Complex.norm_real, Real.norm_of_nonneg hl₀.le]
  have hMenuMargin : 4 * B^(9/10 : ℝ) ≤ normAmp ((newtonHitBand c j).indicator aLab) := calc
    _ ≤ l^(1/100 : ℝ) * (l^(101/100 : ℝ))^(9/10 : ℝ) :=
      mul_le_mul hFour (Real.rpow_le_rpow hB.le hUpper (by norm_num)) (by positivity) (by positivity)
    _ = l^(919/1000 : ℝ) := by rw [← Real.rpow_mul hl₀.le, ← Real.rpow_add hl₀]; norm_num
    _ ≤ l^(15/16 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    _ = l * l^(-1/16 : ℝ) := by rw [mul_comm, ← Real.rpow_add_one hl₀.ne']; norm_num
    _ ≤ _ := hRestriction ▸ mul_le_mul_of_nonneg_left hfNorm hl₀.le
  obtain ⟨w, hwEnergy, hwLower, hwUpper, z, hzA, hzNear⟩ := hReference
  have hMove : completedSectors.scaling l (completedSectors.displacement (l • f) w) =
      completedSectors.displacement aLab (completedSectors.scaling l w) := by
    have hScale := completedSectors.scaling_displacement hl₀ (amplitude_smul (l : ℂ) hf) w
    rw [dilate_smul_amp, Complex.coe_smul] at hScale
    exact hScale
  rw [hMove] at hzNear
  have hCountFixed := hCount hB hBK (hBand j) (fun _ hk => hk.1) hwEnergy
  have hNorm := (completedSectors.scaling l).norm_map w
  obtain ⟨g, hg, hOverlap⟩ : ∃ g ∈ E j, B^(9/10 : ℝ) ≤ |(pairAmp aLab g).re| := by
    simp only [E, dite_eq_left hB₀]
    exact (hModes (r j) hB₀ (hBand j) (hA j)).choose_spec.2 haLab hMenuMargin
      (hNorm.symm ▸ hwLower) (hNorm.symm ▸ hwUpper) hFloor hCountFixed ⟨z, hzA, hzNear⟩
  have hSignal : l^(7/8 : ℝ) ≤ |(pairAmp aLab g).re| := calc
    _ ≤ l^((49/50 : ℝ) * (9/10)) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    _ = (l^(49/50 : ℝ))^(9/10 : ℝ) := Real.rpow_mul hl₀.le _ _
    _ ≤ B^(9/10 : ℝ) := Real.rpow_le_rpow (by positivity) hLower (by norm_num)
    _ ≤ _ := hOverlap
  have hWeylMargin : l^(-1/8 : ℝ) ≤ |(pairAmp (dilate l f) g).re| := by
    apply le_of_mul_le_mul_left _ hl₀
    rw [show l * l^(-1/8 : ℝ) = l^(7/8 : ℝ) by
      rw [mul_comm, ← Real.rpow_add_one hl₀.ne']; norm_num]
    dsimp only [aLab] at hSignal
    rwa [pair_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, abs_mul, abs_of_pos hl₀] at hSignal
  let e : ↥(E j) := ⟨g, hg⟩
  refine ⟨P j e, mem_range_self _, ?_⟩
  intro u
  change ‖u - (u - newton_hit_occupation_cut completedSectors (mode j e)
    (hmValid j e) (hmOrtho j e) (cap j) u)‖ ≤ _
  rw [sub_sub_cancel]
  exact hSuppress hB (hBK.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hl₀.le))
    (hBand j) (fun _ hk => hk.1) (mode j e) (hmValid j e) (hmOrtho j e)
    (fun _ => (hE j g hg).2.2) 0 hf hWeylMargin hCap

end QG.Scalar.Dynamics.Radiation
