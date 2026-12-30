import QG.Scalar.Fields.Newton.Readings.NewtonReadInsert
import QG.Scalar.Integration.Propagation.RegisteredAdditivePower
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellFamily

/-! Additive physical readings and their linear insertions on the joint core. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open private joint_power_wave from QG.Boson.JointFlight
open private read_additive_joint_im from QG.Scalar.Fields.Newton.Readings.NewtonReadInsert
open private additive_linear_budget from QG.Scalar.Integration.Propagation.RegisteredAdditivePower
open private selectedReceiver_freeLabel from QG.Scalar.Integration.Calibration.SelectedReceiverStoneBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private theorem high_read_joint_graph {H : Hilbert} {h : ℝ} (S : Sectors H)
    (hh : 0 < h) {w : Space3 → ℝ} (hw : Measurable w) {κ : ℝ} (hκ : 0 ≤ κ)
    (hW : ∀ k, |w k| ≤ κ * (h * ‖k‖)) (m : ℕ) {v z : H.E}
    (hz : Graph ((S.jointEnergy h 1).power ((m : ℝ)+1)) v z) :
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
  let b (p : ℝ × ℝ) : ℝ := max (-κ) (min κ (p.2 / (1 + p.1)))
  let B (p : ℝ × ℝ) : ℂ := b p
  have hNorm (p : ℝ × ℝ) : ‖B p‖ ≤ κ := by
    rw [Complex.norm_real]
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hB : IsBoundedBorel B :=
    ⟨(show Measurable b by unfold b; fun_prop).complex_ofReal, κ, hNorm⟩
  have hRatio {n : ℕ} (k : Shell n) :
      b (W.value n k) * (1 + E.value n k) = A.value n k := by
    let a (i : Fin n) := h * ‖k i‖ + 1
    let e := ∑ i, a i
    let s := ∑ i, w (k i)
    have he : 0 ≤ e := Finset.sum_nonneg fun i _ => by dsimp only [a]; positivity
    have hDen : 0 < 1 + e := by positivity
    have hSum : |s| ≤ κ * (1 + e) := calc
      _ ≤ ∑ i, |w (k i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, κ * a i := Finset.sum_le_sum fun i _ => (hW (k i)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hκ)
      _ = κ * e := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hκ
    have hs : |s / (1 + e)| ≤ κ := by
      rw [abs_div, abs_of_pos hDen]
      exact (div_le_iff₀ hDen).mpr hSum
    change max (-κ) (min κ (s / (1 + e))) * (1 + e) = s
    rw [min_eq_right (abs_le.mp hs).2, max_eq_right (abs_le.mp hs).1]
    exact div_mul_cancel₀ _ hDen.ne'
  let T := (W.spectral S).bounded B
  obtain ⟨z₁,hz₁,_⟩ := powerMono hJ
    (show (1 : ℝ) ≤ (m : ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) m]) hz
  have hzz : Graph (J.power m) z₁ z :=
    (powerProduct hJ hz₁ m z).mpr (by simpa only [add_comm] using hz)
  refine ⟨T z₁, ?_, T z, ?_,
    (T.le_opNorm z).trans (mul_le_mul_of_nonneg_right (boundedNorm _ hB hκ hNorm) (norm_nonneg _))⟩
  · change Graph ((A.spectral S).mult freq) v (T z₁)
    apply (A.spectral_graph S freqMeas v (T z₁)).mpr
    intro n
    filter_upwards [W.spectral_bounded S hB n z₁, (joint_power_wave S h 1 1 v z₁).mp hz₁ n]
      with k hT hzK
    rw [show S.wave n (T z₁) k = _ from hT, hzK, smul_smul]
    congr 1
    change B (W.value n k) * powerSymbol 1 (E.value n k) = (A.value n k : ℂ)
    rw [powerSymbol, Real.rpow_one]
    change (b (W.value n k) : ℂ) * ((1 + E.value n k : ℝ) : ℂ) = (A.value n k : ℂ)
    rw [← Complex.ofReal_mul, hRatio]
  · apply (joint_power_wave S h 1 m _ _).mpr
    intro n
    filter_upwards [W.spectral_bounded S hB n z₁, W.spectral_bounded S hB n z,
      (joint_power_wave S h 1 m z₁ z).mp hzz n] with k hT₁ hTz hzK
    rw [show S.wave n (T z) k = _ from hTz, show S.wave n (T z₁) k = _ from hT₁, hzK, smul_comm]

private theorem high_read_free_im {H : Hilbert} (S : Sectors H) (c : Constants)
    {w : Space3 → ℝ} (hw : Measurable w) (p : ℝ) {v z y : H.E}
    (hz : Graph ((S.fock c.hbar).energy.power p) v z)
    (hy : Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) v y) :
    (⟪z,y⟫_ℂ).im = 0 := by
  let A := sharpAdditiveObservable w hw
  have hzWave := (S.energy_graph (powerMeas p) v z).mp hz
  have hyWave := (A.spectral_graph S freqMeas v y).mp hy
  apply (Complex.hasSum_im (S.inner z y)).unique
  apply hasSum_zero.congr_fun
  intro n
  let r (k : Shell n) : ℝ := (1 + (freeTotal c.hbar k).1)^p
  let s (k : Shell n) : ℝ := A.value n k
  have hReal : sectorInner (S.wave n z) (S.wave n y) =
      ((∫ k, ∑ i, r k * s k * ‖S.wave n v k i‖^2) : ℝ) := by
    rw [sectorInner, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hzWave n, hyWave n] with k hzK hyK
    rw [hzK, hyK, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    change conj ((r k : ℂ) * S.wave n v k i) * ((s k : ℂ) * S.wave n v k i) =
      ((r k * s k * ‖S.wave n v k i‖^2 : ℝ) : ℂ)
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow,
      ← Complex.conj_mul']
    ring
  rw [hReal, Complex.ofReal_im]

/-- A physical additive reading costs one joint energy order. Its weighted
diagonal pairing is real for both the joint and free powers. -/
theorem high_read_joint (c : Constants) {w : Space3 → ℝ} (hw : Measurable w)
    {κ : ℝ} (hκ : 0 ≤ κ) (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) :
    let S := completedSectors
    let J := S.jointEnergy c.hbar 1
    let E := (S.fock c.hbar).energy
    ∃ A : Module.End ℂ (movingEnergyCore J),
      (∀ v, Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) v.1 (A v).1) ∧
      (∀ m, movingCoreBound A m (m+1) κ) ∧
      ∀ G : Spectrum completedHilbert, G = J ∨ G = E → ∀ p, BroadImaginary J G p A 0 := by
  intro S J E
  obtain ⟨A,hA,hCost⟩ := movingCore_lift (E := J)
    (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) 1 (fun _ => κ)
    (fun m v => high_read_joint_graph S c.quantum hw hκ hW m
      (by simpa only [Nat.cast_add, Nat.cast_one] using movingCorePower_graph J (m+1) v))
  refine ⟨A,hA,hCost,?_⟩
  intro G hG p n v _ y z _ hz
  rcases hG with rfl | rfl
  · rw [read_additive_joint_im S c hw _ hz (hA v), abs_zero, zero_mul]
  · rw [high_read_free_im S c hw _ hz (hA v), abs_zero, zero_mul]

/-- The linear insertion of the centre is continuous in every weighted
amplitude norm, hence in each joint graph on the compact time set. -/
theorem high_read_line (c : Constants) {w : Space3 → ℝ} (hw : Measurable w)
    {κ : ℝ} (hκ : 0 ≤ κ) (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖))
    {I : Set ℝ} (hI : IsCompact I) {f : ℝ → Amp} (hf : ∀ s, Amplitude (f s))
    (hfW : ∀ s m, Amplitude (weightAmp (labelWeight m) (f s)))
    (hc : ∀ m, ContinuousOn (fun s => ampLp (weightAmp (labelWeight m) (f s))) I) :
    let g (s : ℝ) := Complex.I • weightAmp w (f s)
    let J := completedSectors.jointEnergy c.hbar 1
    ∃ R : ℝ → Module.End ℂ (movingEnergyCore J),
      (∀ s ∈ I, BroadLine c (g s) (R s)) ∧ BroadRegular J I 1 R ∧
      ∀ v m, ContinuousOn (fun s => movingCorePower J m (R s v)) I := by
  intro g J
  have hg (s : ℝ) : Amplitude (g s) := amplitude_smul _
    (moving_amplitude_energy_domination hw hκ hW (hf s)
      (selectedReceiver_freeLabel (hf s) (hfW s 1))).1
  have hgW (s : ℝ) (m : ℕ) : Amplitude (weightAmp (labelWeight m) (g s)) :=
    (additive_linear_budget hw hκ hW (hf s) le_rfl (hfW s (m+1))).1
  refine broad_line_family c (g := g) hI (fun s _ => hg s) (fun s _ => hgW s) ?_
  intro m t ht
  apply (ampLp_tendsto (fun s => hgW s m) (hgW t m)).2
  have hInput := (ampLp_tendsto (fun s => hfW s (m+1)) (hfW t (m+1))).1 (hc (m+1) t ht)
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun s => ?_)
    (by simpa only [mul_zero] using hInput.const_mul (κ * c.hbar))
  have hfSub : Amplitude (weightAmp (labelWeight (m+1)) (f s - f t)) := by
    rw [weightAmp_sub]
    exact amplitude_sub (hfW s (m+1)) (hfW t (m+1))
  have hBound := (additive_linear_budget hw hκ hW (amplitude_sub (hf s) (hf t))
    (show m+1 ≤ m+1 from le_rfl) hfSub).2
  simpa only [g, weightAmp_sub, smul_sub] using hBound

end QG.Scalar.Fields
