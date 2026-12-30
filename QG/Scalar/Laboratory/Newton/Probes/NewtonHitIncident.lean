import QG.Scalar.Laboratory.Newton.Probes.NewtonHitWeyl
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
import QG.Scalar.Integration.Calibration.CalibrationOccupationScaling

/-! Selected-occupation suppression for the dilated physical incident ball. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private wickOccupationCut_adjoint
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator
open private hit_cut_idem from QG.Scalar.Laboratory.Newton.Probes.NewtonHitWeyl

set_option autoImplicit false

private theorem hit_number_floor {H : Hilbert} (S : Sectors H) (h : ℝ)
    {B : ℝ} (hB : 0 ≤ B) :
    (S.fock h).number.P (Iic (⌊B⌋₊ : ℝ)) = (S.fock h).number.P (Iic B) := by
  ext v
  apply S.ext
  intro n
  filter_upwards [(S.fock h).count (Iic (⌊B⌋₊ : ℝ)) measurableSet_Iic n v,
    (S.fock h).count (Iic B) measurableSet_Iic n v] with k hFloor hReal
  change (S.fock h).wave n ((S.fock h).number.P (Iic (⌊B⌋₊ : ℝ)) v) k =
    (S.fock h).wave n ((S.fock h).number.P (Iic B) v) k
  rw [hFloor, hReal]
  have hMem : (n : ℝ) ∈ Iic (⌊B⌋₊ : ℝ) ↔ (n : ℝ) ∈ Iic B := by
    simp only [mem_Iic, Nat.cast_le, Nat.le_floor_iff hB]
  by_cases hn : (n : ℝ) ∈ Iic B
  · rw [ite_eq_left (hMem.mpr hn), ite_eq_left hn]
  · rw [ite_eq_right (fun h => hn (hMem.mp h)), ite_eq_right hn]

private theorem hit_number_of_joint {H : Hilbert} (S : Sectors H) {h B : ℝ}
    (hh : 0 ≤ h) {n : ℕ} (hBn : B ≤ (n : ℝ)) {v : H.E}
    (hv : (S.jointEnergy h 1).P (Iic B) v = v) :
    (S.fock h).number.P (Iic (n : ℝ)) v = v := by
  apply S.ext
  intro k
  filter_upwards [(S.fock h).count (Iic (n : ℝ)) measurableSet_Iic k v,
    (shellEnergy h 1).spectral_event S (Iic B) measurableSet_Iic k v] with p hp hJ
  change (S.fock h).wave k ((S.fock h).number.P (Iic (n : ℝ)) v) p = S.wave k v p
  change S.wave k ((S.jointEnergy h 1).P (Iic B) v) p = _ at hJ
  rw [hv] at hJ
  rw [hp]
  change (if (k : ℝ) ∈ Iic (n : ℝ) then S.wave k v p else 0) = _
  by_cases hk : k ≤ n
  · have hk' : (k : ℝ) ∈ Iic (n : ℝ) := mem_Iic.mpr (Nat.cast_le.mpr hk)
    rw [ite_eq_left hk']
  · have hCount : (k : ℝ) ≤ (shellEnergy h 1).value k p := by
      change (k : ℝ) ≤ ∑ j, (h * ‖p j‖ + 1)
      calc
        (k : ℝ) = ∑ _ : Fin k, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => le_add_of_nonneg_left (mul_nonneg hh (norm_nonneg (p j)))
    have hKn : (n : ℝ) < k := by exact_mod_cast (Nat.lt_of_not_ge hk)
    have hOutside : (shellEnergy h 1).value k p ∉ Iic B :=
      fun hb => (not_le.mpr ((hBn.trans_lt hKn).trans_le hCount)) (mem_Iic.mp hb)
    rw [ite_eq_right hOutside] at hJ
    rw [hJ, ite_self]

section Modes

variable {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

/-- The complement of the selected low-count detector is an orthogonal
projection on the full physical Fock space. -/
theorem newton_hit_occupation_complement_star (m : ℕ) :
    IsStarProjection (1 - newton_hit_occupation_cut completedSectors e he ho m) := by
  let R := newton_hit_occupation_cut completedSectors e he ho m
  have hR : IsStarProjection R := by
    constructor
    · change R.comp R = R
      exact hit_cut_idem completedSectors e he ho m
    · change star R = R
      rw [ContinuousLinearMap.star_eq_adjoint]
      exact wickOccupationCut_adjoint _ m
  exact hR.one_sub

/-- The complementary detector annihilates the physical input count
window at every nonnegative real threshold. -/
theorem newton_hit_occupation_complement_number (c : Constants) {B : ℝ} (hB : 0 ≤ B) :
    (1 - newton_hit_occupation_cut completedSectors e he ho ⌊B⌋₊) *
      (completedSectors.fock c.hbar).number.P (Iic B) = 0 := by
  let N := (completedSectors.fock c.hbar).number
  let R := newton_hit_occupation_cut completedSectors e he ho ⌊B⌋₊
  rw [← hit_number_floor completedSectors c.hbar hB]
  let P := N.P (Iic (⌊B⌋₊ : ℝ))
  change (1 - R) * P = 0
  ext v
  have hP := N.inter (Iic (⌊B⌋₊ : ℝ)) (Iic (⌊B⌋₊ : ℝ)) measurableSet_Iic measurableSet_Iic
  rw [inter_self] at hP
  have hv : P (P v) = P v := (DFunLike.congr_fun hP v).symm
  have hR : R (P v) = P v := newton_hit_occupation_cut_of_number completedSectors e he ho _ hv
  change P v - R (P v) = 0
  rw [hR, sub_self]

end Modes

set_option maxHeartbeats 600000 in
/-- After the physical dilation, the displaced incident ball has
arbitrary-order small norm below the selected cutoff. The threshold in
the eventual statement is uniform in the mode list, the displacement
and the input vector. -/
theorem newton_hit_incident (c : Constants) {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K)
    (q : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {B : ℝ}, 0 ≤ B → B ≤ K * L →
      ∀ {d : ℕ} (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
        (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) (i : Fin d)
        {f : Amp}, Amplitude f → δ ≤ |(pairAmp (dilate L f) (e i)).re| →
        ∀ v : completedHilbert.E,
          (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8 : ℝ))) v = v →
          ‖v‖ ≤ 1 →
          ‖newton_hit_occupation_cut completedSectors e he ho ⌊B⌋₊
            (completedSectors.scaling L (completedSectors.displacement (L • f) v))‖ ≤ (L^q)⁻¹ := by
  let p : ℕ := 2 * (q+1)
  let C := 2 * Real.sqrt (K + p) + 2 * Real.sqrt (1 + p)
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    eventually_ge_atTop ((C / (2*δ))^p)] with L hL₄ hLarge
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
  have hSize : 2*δ*L ≤ |2 * (pairAmp g (e i)).re| := by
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
  have hSqrt : (Real.sqrt L)^p = L^(q+1) := by
    rw [show p = 2*(q+1) from rfl, pow_mul, Real.sq_sqrt hL₀.le]
  have hCoeff : C^p ≤ (2*δ)^p * L := by
    rw [div_pow] at hLarge
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < (2*δ)^p)).mp hLarge
  have hPower : (C * Real.sqrt L)^p * L^q ≤ (2*δ*L)^p := by
    rw [mul_pow, mul_pow, hSqrt]
    calc
      _ ≤ ((2*δ)^p * L) * L^(q+1) * L^q := by gcongr
      _ = (2*δ)^p * L^p := by
        have hLp : L^p = L^(q+1) * L^q * L := by
          rw [show p = (q+1)+q+1 from by dsimp only [p]; omega, pow_succ, pow_add]
        rw [hLp]
        ring
  have hWeighted : (2*δ*L)^p * ‖y‖ ≤ (C * Real.sqrt L)^p := calc
    _ ≤ |2 * (pairAmp g (e i)).re|^p * ‖y‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hSize _) (norm_nonneg _)
    _ ≤ _ := hW.trans (by
      rw [show ‖v'‖ = ‖v‖ from (S.scaling L).norm_map v]
      exact (mul_le_of_le_one_right (by positivity) hvNorm).trans
        (pow_le_pow_left₀ (by positivity) hRate _))
  have hOut : ‖y‖ ≤ (L^q)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (pow_pos hL₀ _)).mpr
    apply le_of_mul_le_mul_left _ (pow_pos (by positivity : 0 < 2*δ*L) p)
    calc
      _ = ((2*δ*L)^p * ‖y‖) * L^q := by ring
      _ ≤ (C * Real.sqrt L)^p * L^q := mul_le_mul_of_nonneg_right hWeighted (by positivity)
      _ ≤ (2*δ*L)^p := hPower
      _ = _ := by ring
  have hMove : completedSectors.scaling L (completedSectors.displacement (L • f) v) =
      completedSectors.displacement (dilate L (L • f)) v' :=
    completedSectors.scaling_displacement hL₀ (f := L • f) (amplitude_smul (L : ℂ) hf) v
  have hgEq : dilate L (L • f) = g := dilate_smul_amp L (L : ℂ) f
  rw [hMove, hgEq]
  exact hOut

end QG.Scalar.Laboratory
