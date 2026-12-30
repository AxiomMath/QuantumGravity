import QG.Scalar.Dynamics.Radiation.Profiles.BroadSymbol

/-! Weighted amplitudes and the zero input for the finite broad symbol. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open private idealColourAmp_ae_zero idealColourPower_norm_one
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityPolar

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ}

private def broadWeightMap (w : Space3 → ℝ) : Amp →ₗ[ℝ] Amp where
  toFun := weightAmp w
  map_add' f g := by
    funext k
    exact smul_add (w k : ℂ) (f k) (g k)
  map_smul' t f := by
    funext k
    exact smul_comm (w k : ℂ) t (f k)

private theorem broad_amplitude_sum (I : Finset ℕ) {f : ℕ → Amp}
    (h : ∀ i ∈ I, Amplitude (f i)) : Amplitude (∑ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero_amplitude
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact amplitude_add (h i (Finset.mem_insert_self i I))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem BroadSymbol.weight {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {δ a : ℝ} {j : ℕ} {b : Bool} {l : ℝ} {hl : 1 ≤ l} {y : Amp}
    {hf : Amplitude (toAmp c y)} {α : ℝ} {g : Amp}
    (h : BroadSymbol C w δ a j b hl hf α g) (hy : SmoothEnergy y) (m : ℕ) :
    Amplitude g ∧ Amplitude (weightAmp (labelWeight m) g) := by
  let W := broadWeightMap (labelWeight m)
  let P (f : Amp) := Amplitude f ∧ Amplitude (W f)
  change P g
  have add {f g : Amp} (hf : P f) (hg : P g) : P (f + g) := by
    refine ⟨amplitude_add hf.1 hg.1, ?_⟩
    rw [map_add]
    exact amplitude_add hf.2 hg.2
  have smul (t : ℝ) {f : Amp} (hf : P f) : P (t • f) := by
    refine ⟨line_valid hf.1 t, ?_⟩
    rw [map_smul]
    exact line_valid hf.2 t
  have sum (I : Finset ℕ) (f : ℕ → Amp) (h : ∀ i ∈ I, P (f i)) :
      P (∑ i ∈ I, f i) := by
    refine ⟨broad_amplitude_sum I (fun i hi => (h i hi).1), ?_⟩
    rw [map_sum]
    exact broad_amplitude_sum I (fun i hi => (h i hi).2)
  obtain ⟨_, _, hVelocity⟩ := broad_velocity_weight C w
  have far i : P (newtonCubicVelocity C w i hl hf) :=
    ⟨(hVelocity hl i m hf).1, (hVelocity hl i m hf).2.1⟩
  have near i : P (broadNearDirection C w δ a j hl hf i) := by
    let s := idealColourCutRadius w i
    let u := w.J i
    have hX := broad_charge_label c m hy hf l (r j) (1/s)
    have hV := broad_charge_label c m hy hf l (r j) (u^32/s)
    dsimp only [broadNearDirection, newtonCubicDirection, broadProfileDirection]
    exact add (smul _ (add (smul _ ⟨hV.1, hV.2.1⟩) (smul _ ⟨hX.1, hX.2.1⟩)))
      (smul _ (far i))
  obtain ⟨I, _, _, hg⟩ := h
  rw [hg]
  exact add (sum _ _ (fun i _ => near i)) (sum _ _ (fun i _ => far i))

theorem broad_symbol_zero (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ) (b : Bool) {l : ℝ} (hl : 1 ≤ l) {α : ℝ} {g : Amp}
    (h : BroadSymbol C w δ a j b hl (f := 0) zero_amplitude α g) :
    α = 0 ∧ g =ᵐ[volume] 0 := by
  have hCentre : dilate l (l • (0 : Amp)) = 0 := by
    funext k i
    simp [dilate]
  have hScalar (i : ℕ) : newtonCubicScalar C w i l 0 = 0 := by
    have hOne : datedGapPower completedSectors 1 0 = 0 :=
      norm_eq_zero.mp ((idealColourPower_norm_one completedSectors zero_amplitude).trans normAmp_zero)
    simp only [newtonCubicScalar, hCentre, idealColourSymbol, hOne, map_zero,
      inner_zero_right, inner_zero_left, add_zero, Complex.zero_re]
  have hVelocity (i : ℕ) :
      newtonCubicVelocity C w i hl zero_amplitude =ᵐ[volume] 0 := by
    let A := newtonCubicBlock C w i
    let hX := dilate_valid (zero_lt_one.trans_le hl) (line_valid zero_amplitude l)
    have hNorm : normAmp (dilate l (l • (0 : Amp))) = 0 := by
      rw [hCentre, normAmp_zero]
    have hZero : idealColourVelocity completedSectors c A hX =ᵐ[volume] 0 := by
      apply idealColourAmp_ae_zero (idealColourVelocity_amplitude completedSectors c A hX)
      exact le_antisymm (by simpa only [hNorm, pow_two, mul_zero] using
        idealColourVelocity_norm completedSectors c A hX) (Real.sqrt_nonneg _)
    have hl₀ := zero_lt_one.trans_le hl
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      (inv_ne_zero hl₀.ne')).ae hZero] with k hk
    funext i
    change _ * idealColourVelocity completedSectors c A hX (l⁻¹ • k) i = (0 : ℂ)
    simp only [hk, Pi.zero_apply, mul_zero]
  have hWeight (w : Space3 → ℝ) : weightAmp w (0 : Amp) = 0 := by
    funext k
    simp [weightAmp]
  have hNear (i : ℕ) :
      broadNearDirection C w δ a j hl zero_amplitude i =ᵐ[volume] 0 := by
    filter_upwards [hVelocity i] with k hk
    simp [broadNearDirection, newtonCubicDirection, broadProfileDirection, hWeight,
      Pi.smul_apply, hk]
  obtain ⟨I, _, hα, hg⟩ := h
  constructor
  · rw [hα]
    simp [broadNearScalar, hScalar]
  · rw [hg]
    filter_upwards [ae_all_iff.mpr hNear, ae_all_iff.mpr hVelocity] with k hkNear hkFar
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_eq_zero (fun i _ => hkNear i), Finset.sum_eq_zero (fun i _ => hkFar i)]
    exact zero_add 0

end QG.Scalar.Dynamics.Radiation
