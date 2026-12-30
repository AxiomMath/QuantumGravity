import QG.Scalar.Laboratory.Newton.Probes.NewtonHitIncident

/-! Suppression of a selected incident occupation at a moving overlap floor. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields
open QG.Scalar.Laboratory
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private hit_number_of_joint from QG.Scalar.Laboratory.Newton.Probes.NewtonHitIncident

set_option autoImplicit false

set_option maxHeartbeats 600000 in
/-- After the physical dilation, the displaced incident ball has
arbitrary-order small norm below the selected cutoff. The threshold in
the eventual statement is uniform in the mode list, the displacement
and the input vector. -/
theorem opening_hit_incident (c : Constants) {K : ℝ} (hK : 0 < K)
    (q : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {B : ℝ}, 0 ≤ B → B ≤ K * L →
      ∀ {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
        (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) (i : Fin d)
        {f : Amp}, Amplitude f → L^(-1/16 : ℝ) ≤ |(pairAmp (dilate L f) (e i)).re| →
        ∀ v : completedHilbert.E,
          (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8 : ℝ))) v = v →
          ‖v‖ ≤ 1 →
          ‖newton_hit_occupation_cut completedSectors e he ho ⌊B⌋₊
            (completedSectors.scaling L (completedSectors.displacement (L • f) v))‖ ≤ (L^q)⁻¹ := by
  let p : ℕ := 4 * (q+1)
  let C := 2 * Real.sqrt (K + p) + 2 * Real.sqrt (1 + p)
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    eventually_ge_atTop ((C / 2)^p)] with L hL₄ hLarge
  intro B hB hBK d e he ho i f hf hOverlap v hv hvNorm
  have hL : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 4).trans hL₄
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hSmall : L^(1/8 : ℝ) ≤ (⌊L⌋₊ : ℝ) := by
    have hRpow : L^(1/8 : ℝ) ≤ L/2 := by
      have hSqrt : Real.sqrt L ≤ L/2 := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity, ?_⟩
        nlinarith only [mul_le_mul_of_nonneg_right hL₄ hL₀.le]
      calc
        _ ≤ L^(1/2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
        _ ≤ _ := Real.sqrt_eq_rpow L ▸ hSqrt
    have hFloor := Nat.lt_floor_add_one L
    linarith
  let S := completedSectors
  let n : ℕ := ⌊L⌋₊
  let m : ℕ := ⌊B⌋₊
  let g : Amp := L • dilate L f
  let v' := S.scaling L v
  have hvCut : (S.fock c.hbar).number.P (Iic (n : ℝ)) v = v :=
    hit_number_of_joint S c.quantum.le hSmall hv
  have hv' : (ShellObservable.number.spectral S).P (Iic (n : ℝ)) v' = v' := by
    change (S.fock c.hbar).number.P (Iic (n : ℝ)) ((S.fock c.hbar).scaling L v) = _
    rw [QG.Scalar.Integration.fock_number_scaling (S.fock c.hbar) hL₀ (I := Iic (n : ℝ)) measurableSet_Iic, hvCut]
    rfl
  have hg : Amplitude g := amplitude_smul (L : ℂ) (dilate_valid hL₀ hf)
  let y := newton_hit_occupation_cut S e he ho m (S.displacement g v')
  have hW := newton_hit_weyl_low_occupation S e he ho i hg m n p v' hv'
  have hFloor : L^(3/4 : ℝ) ≤ L^(-1/16 : ℝ)*L := calc
    _ ≤ L^((-1/16 : ℝ)+1) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    _ = _ := by rw [Real.rpow_add hL₀, Real.rpow_one]
  have hSize : 2*L^(3/4 : ℝ) ≤ |2 * (pairAmp g (e i)).re| := calc
    _ ≤ 2*L^(-1/16 : ℝ)*L := by linarith only [hFloor]
    _ ≤ _ := by
      change _ ≤ |2 * (pairAmp ((L : ℂ) • dilate L f) (e i)).re|
      rw [pair_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
        abs_of_pos hL₀]
      nlinarith only [mul_le_mul_of_nonneg_left hOverlap (show 0 ≤ 2*L by positivity)]
  have hm : (m : ℝ) + p ≤ (K + p)*L := calc
    _ ≤ K*L + p := add_le_add_left ((Nat.floor_le hB).trans hBK) _
    _ ≤ _ := by
      have hpL := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) p)
      nlinarith only [hpL]
  have hn : (n : ℝ) + p ≤ (1 + p)*L := calc
    _ ≤ L + p := add_le_add_left (Nat.floor_le hL₀.le) _
    _ ≤ _ := by
      have hpL := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) p)
      nlinarith only [hpL]
  have hRate : 2 * Real.sqrt ((m : ℝ) + p) + 2 * Real.sqrt ((n : ℝ) + p) ≤ C * Real.sqrt L := by
    have hm' := Real.sqrt_le_sqrt hm
    have hn' := Real.sqrt_le_sqrt hn
    rw [Real.sqrt_mul (by positivity : 0 ≤ K + (p : ℝ))] at hm'
    rw [Real.sqrt_mul (by positivity : 0 ≤ 1 + (p : ℝ))] at hn'
    dsimp only [C]
    linarith only [hm', hn']
  have hSqrt : (Real.sqrt L)^p = L^(2*(q+1)) := by
    rw [show p = 2*(2*(q+1)) by dsimp only [p]; omega, pow_mul, Real.sq_sqrt hL₀.le]
  have hSignalPower : (L^(3/4 : ℝ))^p = L^(3*(q+1)) := by
    rw [← Real.rpow_mul_natCast hL₀.le, ← Real.rpow_natCast L (3*(q+1))]
    congr 1
    dsimp only [p]
    push_cast
    ring
  have hCoeff : C^p ≤ 2^p * L := by
    rw [div_pow] at hLarge
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^p)).mp hLarge
  have hPower : (C * Real.sqrt L)^p * L^q ≤ (2*L^(3/4 : ℝ))^p := by
    rw [mul_pow, mul_pow, hSqrt, hSignalPower]
    calc
      _ ≤ ((2 : ℝ)^p * L) * L^(2*(q+1)) * L^q := by gcongr
      _ = _ := by
        rw [show 3*(q+1) = 1 + 2*(q+1) + q by omega, pow_add, pow_add, pow_one]
        ring
  have hWeighted : (2*L^(3/4 : ℝ))^p * ‖y‖ ≤ (C * Real.sqrt L)^p := calc
    _ ≤ |2 * (pairAmp g (e i)).re|^p * ‖y‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hSize _) (norm_nonneg _)
    _ ≤ _ := hW.trans (by
      rw [show ‖v'‖ = ‖v‖ from (S.scaling L).norm_map v]
      exact (mul_le_of_le_one_right (by positivity) hvNorm).trans
        (pow_le_pow_left₀ (by positivity) hRate _))
  have hOut : ‖y‖ ≤ (L^q)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (pow_pos hL₀ _)).mpr
    apply le_of_mul_le_mul_left _ (pow_pos (by positivity : 0 < 2*L^(3/4 : ℝ)) p)
    calc
      _ = ((2*L^(3/4 : ℝ))^p * ‖y‖) * L^q := by ring
      _ ≤ (C * Real.sqrt L)^p * L^q := mul_le_mul_of_nonneg_right hWeighted (by positivity)
      _ ≤ (2*L^(3/4 : ℝ))^p := hPower
      _ = _ := by ring
  have hMove : completedSectors.scaling L (completedSectors.displacement (L • f) v) =
      completedSectors.displacement (dilate L (L • f)) v' :=
    completedSectors.scaling_displacement hL₀ (f := L • f) (amplitude_smul (L : ℂ) hf) v
  have hgEq : dilate L (L • f) = g := dilate_smul_amp L (L : ℂ) f
  rw [hMove, hgEq]
  exact hOut

end QG.Scalar.Dynamics.Einstein
