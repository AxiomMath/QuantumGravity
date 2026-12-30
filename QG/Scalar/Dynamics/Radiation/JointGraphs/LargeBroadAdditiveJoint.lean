import QG.Scalar.Fields.Newton.Profiles.NewtonChargeColumns
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicInsertion

/-! Joint-core realization and diagonal form identities for the comoving additive charge. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Recognition QG.Spectral
open private joint_power_wave from QG.Boson.JointFlight
open private newton_charge_weight_abs_le_square from QG.Scalar.Fields.Newton.Profiles.NewtonChargeColumns
open private profile_joint_multiplier_im from QG.Scalar.Fields.Newton.Cubic.NewtonCubicInsertion

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem quadratic_additive_joint_graph {H : Hilbert} {h : ℝ} (S : Sectors H)
    (hh : 0 < h) {w : Space3 → ℝ} (hw : Measurable w) {κ : ℝ} (hκ : 0 ≤ κ)
    (hW : ∀ k, |w k| ≤ κ * (h * ‖k‖)^2) (m : ℕ) {v z : H.E}
    (hz : Graph ((S.jointEnergy h 1).power ((m : ℝ)+2)) v z) :
    ∃ y, Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) v y ∧
      (S.jointEnergy h 1).graphBound m y (κ * ‖z‖) := by
  let J := S.jointEnergy h 1
  have hJ : J.nonnegative := S.joint_nonnegative hh zero_le_one
  let A := sharpAdditiveObservable w hw
  let E := shellEnergy h 1
  let W : ShellObservable (ℝ × ℝ) :=
    { value := fun n k => (E.value n k, A.value n k)
      measurable := fun n => (E.measurable n).prodMk (A.measurable n)
      perm := fun n σ k => Prod.ext (E.perm n σ k) (A.perm n σ k) }
  let b (p : ℝ × ℝ) : ℝ := max (-κ) (min κ (p.2 / (1 + p.1)^2))
  let B (p : ℝ × ℝ) : ℂ := b p
  have hNorm (p : ℝ × ℝ) : ‖B p‖ ≤ κ := by
    rw [Complex.norm_real]
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hB : IsBoundedBorel B :=
    ⟨(show Measurable b by unfold b; fun_prop).complex_ofReal, κ, hNorm⟩
  have hRatio {n : ℕ} (k : Shell n) :
      b (W.value n k) * (1 + E.value n k)^2 = A.value n k := by
    let a (i : Fin n) := h * ‖k i‖ + 1
    let e := ∑ i, a i
    let s := ∑ i, w (k i)
    have ha (i : Fin n) : 0 ≤ a i := by dsimp [a]; positivity
    have he : 0 ≤ e := Finset.sum_nonneg fun i _ => ha i
    have hDen : 0 < (1 + e)^2 := by positivity
    have hSum : |s| ≤ κ * (1 + e)^2 := calc
      _ ≤ ∑ i, |w (k i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, κ * a i ^ 2 := Finset.sum_le_sum fun i _ => (hW (k i)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hh.le (norm_nonneg _))
          (le_add_of_nonneg_right zero_le_one) 2) hκ)
      _ = κ * ∑ i, a i ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ κ * e^2 := mul_le_mul_of_nonneg_left
        (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => ha i) hκ
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he (le_add_of_nonneg_left zero_le_one) 2) hκ
    have hs : |s / (1 + e)^2| ≤ κ := by
      rw [abs_div, abs_of_pos hDen]
      exact (div_le_iff₀ hDen).mpr hSum
    change max (-κ) (min κ (s / (1 + e)^2)) * (1 + e)^2 = s
    rw [min_eq_right (abs_le.mp hs).2, max_eq_right (abs_le.mp hs).1]
    exact div_mul_cancel₀ _ hDen.ne'
  let T := (W.spectral S).bounded B
  obtain ⟨z₂, hz₂, _⟩ := powerMono hJ
    (show (2 : ℝ) ≤ (m : ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) m]) hz
  have hzz : Graph (J.power m) z₂ z :=
    (powerProduct hJ hz₂ m z).mpr (by simpa only [add_comm] using hz)
  refine ⟨T z₂, ?_, T z, ?_,
    (T.le_opNorm z).trans (mul_le_mul_of_nonneg_right (boundedNorm _ hB hκ hNorm) (norm_nonneg _))⟩
  · change Graph ((A.spectral S).mult freq) v (T z₂)
    apply (A.spectral_graph S freqMeas v (T z₂)).mpr
    intro n
    filter_upwards [W.spectral_bounded S hB n z₂, (joint_power_wave S h 1 2 v z₂).mp hz₂ n]
      with k hT hzK
    rw [show S.wave n (T z₂) k = _ from hT, hzK, smul_smul]
    congr 1
    change B (W.value n k) * powerSymbol 2 (E.value n k) = (A.value n k : ℂ)
    rw [powerSymbol, Real.rpow_two]
    change (b (W.value n k) : ℂ) * (((1 + E.value n k)^2 : ℝ) : ℂ) = (A.value n k : ℂ)
    rw [← Complex.ofReal_mul, hRatio]
  · apply (joint_power_wave S h 1 m _ _).mpr
    intro n
    filter_upwards [W.spectral_bounded S hB n z₂, W.spectral_bounded S hB n z,
      (joint_power_wave S h 1 m z₂ z).mp hzz n] with k hT₂ hTz hzK
    rw [show S.wave n (T z) k = _ from hTz, show S.wave n (T z₂) k = _ from hT₂, hzK, smul_comm]

private theorem broad_free_multiplier_im {H : Hilbert} (S : Sectors H)
    (c : Constants) (L B t p : ℝ) {v x y : H.E}
    (hx : Graph ((S.fock c.hbar).energy.power p) v x)
    (hy : Graph (Spectrum.operator ((newtonChargeComoving c L B t).spectral S)) v y) :
    (⟪x,y⟫_ℂ).im = 0 := by
  let A := newtonChargeComoving c L B t
  have hxWave := (S.energy_graph (powerMeas p) v x).mp hx
  have hyWave := (A.spectral_graph S freqMeas v y).mp hy
  apply (Complex.hasSum_im (S.inner x y)).unique
  apply hasSum_zero.congr_fun
  intro n
  let r (k : Shell n) : ℝ := (1 + (freeTotal c.hbar k).1)^p
  let s (k : Shell n) : ℝ := A.value n k
  have hReal : sectorInner (S.wave n x) (S.wave n y) =
      ((∫ k, ∑ i, r k * s k * ‖S.wave n v k i‖^2) : ℝ) := by
    rw [sectorInner, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hxWave n, hyWave n] with k hxk hyk
    rw [hxk, hyk, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    change conj ((r k : ℂ) * S.wave n v k i) * ((s k : ℂ) * S.wave n v k i) =
      ((r k * s k * ‖S.wave n v k i‖^2 : ℝ) : ℂ)
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow,
      ← Complex.conj_mul']
    ring
  rw [hReal, Complex.ofReal_im]

/-- The comoving additive charge preserves the joint smooth core with a
two-order bound and contributes real pairings at every joint and free power. -/
theorem broad_additive_joint (c : Constants) (L B t : ℝ) :
    let S := completedSectors
    let J := S.jointEnergy c.hbar 1
    let E := (S.fock c.hbar).energy
    ∃ A : Module.End ℂ (movingEnergyCore J),
      (∀ v, Graph (Spectrum.operator ((newtonChargeComoving c L B t).spectral S)) v.1 (A v).1) ∧
      (∀ m, movingCoreBound A m (m+2) ((c.length/c.hbar)^2)) ∧
      (∀ p : ℝ, ∀ v z, Graph (J.power p) v.1 z → (⟪z,(A v).1⟫_ℂ).im = 0) ∧
      ∀ p : ℝ, ∀ v z, Graph (E.power p) v.1 z → (⟪z,(A v).1⟫_ℂ).im = 0 := by
  intro S J E
  let κ := (c.length / c.hbar)^2
  let w := newtonChargeWeight c L B t
  have hAdd (k : Space3) : |w k| ≤ κ * (c.hbar * ‖k‖)^2 :=
    (newton_charge_weight_abs_le_square c L B t k).trans_eq (by
      dsimp only [κ, frequency]
      rw [← mul_pow, ← mul_assoc, div_mul_cancel₀ _ c.quantum.ne'])
  obtain ⟨A, hA, hCost⟩ := movingCore_lift (E := J)
    (Spectrum.operator ((newtonChargeComoving c L B t).spectral S)) 2 (fun _ => κ)
    (fun m v => quadratic_additive_joint_graph S c.quantum (newtonChargeWeight_measurable c L B t)
      (sq_nonneg _) hAdd m
      (by simpa only [Nat.cast_add, Nat.cast_ofNat] using movingCorePower_graph J (m+2) v))
  exact ⟨A, hA, hCost,
    fun p v _ hz => profile_joint_multiplier_im S c L B t p hz (hA v),
    fun p v _ hz => broad_free_multiplier_im S c L B t p hz (hA v)⟩

end QG.Scalar.Dynamics.Radiation
