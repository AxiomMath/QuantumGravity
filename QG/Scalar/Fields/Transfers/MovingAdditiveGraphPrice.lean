import QG.Scalar.Fields.Transfers.MovingEnergyCoreColumns

/-! Sharp additive energies measured inside the ordered wait. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

private def movingJointAdditive (h : ℝ) (w : Space3 → ℝ) (hw : Measurable w) :
    ShellObservable (ℝ × ℝ) where
  value n k := ((freeTotal h k).1, (sharpAdditiveObservable w hw).value n k)
  measurable n := (measurable_fst.comp ((ShellObservable.charge h).measurable n)).prodMk
    ((sharpAdditiveObservable w hw).measurable n)
  perm n σ k := Prod.ext
    (congrArg (fun p : Four => p.1) ((ShellObservable.charge h).perm n σ k))
    ((sharpAdditiveObservable w hw).perm n σ k)

private theorem moving_additive_le_energy {h : ℝ} {w : Space3 → ℝ} {κ : ℝ}
    {n : ℕ} (k : Shell n) (hW : ∀ k, |w k| ≤ κ * (h * ‖k‖)) :
    |∑ i, w (k i)| ≤ κ * (freeTotal h k).1 := by
  calc
    _ ≤ ∑ i, |w (k i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, κ * (h * ‖k i‖) := Finset.sum_le_sum (fun i _ => hW (k i))
    _ = _ := by
      simp [freeTotal, Finset.mul_sum, Prod.fst_sum]

/-- An additive observable with one-particle weight dominated by physical
energy has an exact generator column on the first shifted energy domain.
At every output order its cost is the same domination constant and one
input energy order. The proof sums the momentum weights on each original
sector before taking any norm. -/
theorem moving_additive_energy_graph {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {w : Space3 → ℝ} (hw : Measurable w) {κ : ℝ} (hκ : 0 ≤ κ)
    (hW : ∀ k, |w k| ≤ κ*(h*‖k‖)) (m : ℕ) {v z : H.E}
    (hz : Graph ((S.fock h).energy.power ((m : ℝ)+1)) v z) :
    ∃ y, Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) v y ∧
      (S.fock h).energy.graphBound m y (κ * ‖z‖) := by
  let E := (S.fock h).energy
  let hE := (S.energyScale hh).nonnegative
  let W := movingJointAdditive h w hw
  let b (p : ℝ × ℝ) : ℝ := max (-κ) (min κ (p.2/(1+p.1)))
  let B (p : ℝ × ℝ) : ℂ := b p
  have hb (p : ℝ × ℝ) : b p ∈ Set.Icc (-κ) κ :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hB : IsBoundedBorel B := by
    refine ⟨(show Measurable b by unfold b; fun_prop).complex_ofReal, κ, fun p => ?_⟩
    exact (Complex.norm_real (b p)).trans_le (abs_le.mpr (hb p))
  have hRatio {n : ℕ} (k : Shell n) :
      b (W.value n k) * (1 + (freeTotal h k).1) = ∑ i, w (k i) := by
    let e := (freeTotal h k).1
    let u := ∑ i, w (k i)
    have he : 0 ≤ e := by
      simpa [e, freeTotal, Prod.fst_sum] using
        (Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
          mul_nonneg hh.le (norm_nonneg (k i)))
    have hD : 0 < 1+e := by positivity
    have hup : |u| ≤ κ*(1+e) := (moving_additive_le_energy k hW).trans (by
      dsimp only [e]
      linarith)
    have hu : |u / (1+e)| ≤ κ := by
      rw [abs_div, abs_of_pos hD]
      exact (div_le_iff₀ hD).mpr hup
    have hu' := abs_le.mp hu
    change max (-κ) (min κ (u/(1+e))) * (1+e) = u
    rw [min_eq_right hu'.2, max_eq_right hu'.1]
    exact div_mul_cancel₀ _ hD.ne'
  let T := (W.spectral S).bounded B
  obtain ⟨z₁, hz₁, _⟩ := powerMono hE
    (show (1 : ℝ) ≤ (m : ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) m]) hz
  have hzz : Graph (E.power m) z₁ z := (powerProduct hE hz₁ m z).mpr (by simpa [add_comm] using hz)
  refine ⟨T z₁, ?_, T z, ?_, ?_⟩
  · change Graph (((sharpAdditiveObservable w hw).spectral S).mult freq) v (T z₁)
    apply ((sharpAdditiveObservable w hw).spectral_graph S freqMeas v (T z₁)).mpr
    intro n
    filter_upwards [W.spectral_bounded S hB n z₁, (S.energy_graph (powerMeas 1) v z₁).mp hz₁ n]
      with k hT hzK
    rw [show S.wave n (T z₁) k = _ from hT, hzK, smul_smul]
    congr 1
    change B (W.value n k) * powerSymbol 1 (freeTotal h k).1 =
      ((∑ i, w (k i) : ℝ) : ℂ)
    rw [powerSymbol, Real.rpow_one]
    change (b (W.value n k) : ℂ) * ↑(1 + (freeTotal h k).1) = ↑(∑ i, w (k i))
    exact_mod_cast hRatio k
  · apply (S.energy_graph (powerMeas m) _ _).mpr
    intro n
    filter_upwards [W.spectral_bounded S hB n z₁, W.spectral_bounded S hB n z,
      (S.energy_graph (powerMeas m) z₁ z).mp hzz n] with k hT₁ hTz hzK
    rw [show S.wave n (T z) k = _ from hTz, show S.wave n (T z₁) k = _ from hT₁,
      hzK, smul_comm]
  · exact (T.le_opNorm z).trans (mul_le_mul_of_nonneg_right
      (boundedNorm _ hB hκ fun p => (Complex.norm_real (b p)).trans_le (abs_le.mpr (hb p)))
      (norm_nonneg _))

/-- Apply the additive generator without changing the common smooth
carrier used in the ordered products. -/
theorem movingCore_additive {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {w : Space3 → ℝ} (hw : Measurable w) {κ : ℝ} (hκ : 0 ≤ κ)
    (hW : ∀ k, |w k| ≤ κ*(h*‖k‖)) :
    let E := (S.fock h).energy
    ∃ A : Module.End ℂ (movingEnergyCore E),
      (∀ v, Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) v.1 (A v).1) ∧
      ∀ m, movingCoreBound A m (m+1) κ := by
  dsimp only
  apply movingCore_lift _ 1 (fun _ => κ)
  intro m v
  apply moving_additive_energy_graph S hh hw hκ hW m
  simpa only [Nat.cast_add, Nat.cast_one] using movingCorePower_graph (S.fock h).energy (m+1) v

end QG.Scalar.Fields
