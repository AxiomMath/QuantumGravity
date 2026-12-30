import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalOrdered
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalLaunchScaling
import QG.Scalar.Dynamics.Einstein.Opening.OpeningFrame

/-! Read the installed local comparison at the incident energy d.
The dilation of the fluctuations is the same one that changes the
label to its unit shell frame. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Laboratory
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ}
    {U₀ : Unitary completedHilbert completedHilbert}
    {N q j₀ : ℕ} {ε : ℝ} {W : Canonical.RadialDelay.Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
    {D : Bool → NewtonLocalGroup c}

/-- The actual local product compared at the moving floor. The two
position and guard tests are made before the first output is replaced. -/
theorem opening_local_ordered (rotation : NewtonLocalRotation Z D)
    (installed : FromRows c s visible first stage K H near T C B U₀)
    (pos : Position c first near) (hC : 0 ≤ C) (hB : 0 < B)
    (hidden : ∀ i, Hidden c visible (K i) C)
    (raw : ∀ i, Raw c visible first stage (K i) (H i) C)
    (form : ∀ i, ∀ᶠ d : ℝ in atTop, NewtonColourRawForm c s visible first stage (K i) (H i) near d) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) → Amplitude (toEnergy c f) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/8:ℝ) →
      ∀ {v : completedHilbert.E}, ‖v‖ ≤ 1 →
      (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/8:ℝ)) →
      let d := L * normAmp (toEnergy c f)^2
      L^(99/100:ℝ) ≤ d → d ≤ L →
      let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
      (∀ i, NewtonLocalTests c s visible first stage (K i) (H i) near (D i) d d
        (if i then (D false).flow (-1/c.hbar) u else u)) →
      let R : Unitary completedHilbert completedHilbert := Z.inner.map
      ‖R u - U₀ u‖ ≤ L^(-9/10:ℝ) := by
  obtain ⟨d₀,step⟩ := eventually_atTop.mp
    (newton_local_ordered rotation installed pos hC hB hidden raw form one_pos)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99/100)).eventually_ge_atTop d₀]
    with L hL hStart
  intro f hf hw he h17 v hv hvG d hLow hHigh u tests R
  let S := completedSectors
  let g := newtonShellLabel f L d
  let w := S.scaling (L/d) v
  have hL₀ := zero_lt_one.trans_le hL
  have hd := (Real.rpow_pos_of_pos hL₀ _).trans_le hLow
  have hr : 1 ≤ L/d := (one_le_div hd).mpr hHigh
  have hRatio : L/d ≤ L^(1/100:ℝ) := by
    rw [div_le_iff₀ hd]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hLow (Real.rpow_nonneg hL₀.le _))
    rw [← Real.rpow_add hL₀]
    norm_num
  have hPower {a : ℝ} (ha : a ≤ 99/100 * (1/4)) : L^a ≤ d^(1/4:ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow (Real.rpow_nonneg hL₀.le _) hLow (by norm_num))
    rw [← Real.rpow_mul hL₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hL ha
  obtain ⟨hg,he',hNorm⟩ := newton_shell_label_spec hL₀ hd hf he
  have hUnit : normAmp (toEnergy c g)^2 = 1 := by
    change normAmp (toEnergy c (newtonShellLabel f L d))^2 = 1
    rw [hNorm, div_mul_eq_mul_div, show L * normAmp (toEnergy c f)^2 = d from rfl,
      div_self hd.ne']
  have hDil (m : ℕ) := response_dilated_label_weight_bound hr hf m (hw m)
  have hWeights (m : ℕ) : Amplitude (weightAmp (labelWeight m) g) := by
    dsimp only [g,newtonShellLabel]
    rw [weightAmp_real_smul]
    exact line_valid (hDil m).1 _
  have hSize : normAmp (weightAmp (labelWeight 17) g) ≤ d^(1/4:ℝ) := by
    dsimp only [g,newtonShellLabel]
    rw [weightAmp_real_smul,normAmp_real_smul _ (hDil 17).1,abs_of_pos (div_pos hL₀ hd)]
    calc
      _ ≤ L/d * (L/d * normAmp (weightAmp (labelWeight 17) f)) :=
        mul_le_mul_of_nonneg_left (hDil 17).2 (by positivity)
      _ ≤ L^(1/100:ℝ) * (L^(1/100:ℝ) * L^(1/8:ℝ)) := by
        have h0 : 0 ≤ normAmp (weightAmp (labelWeight 17) f) := Real.sqrt_nonneg _
        gcongr
      _ ≤ _ := by rw [← Real.rpow_add hL₀,← Real.rpow_add hL₀]; apply hPower; norm_num
  have hGraph : (S.jointEnergy c.hbar 1).graphBound 16 w (d^(1/4:ℝ)) := by
    obtain ⟨y,hy,hyN⟩ := hvG
    obtain ⟨z,hz,hzN⟩ := QG.Scalar.Evaporation.TerminalLaunch.scaling_graph S c.quantum hr (m := 16) (v := v) (z := y)
      (by simpa only [Nat.cast_ofNat] using hy)
    exact ⟨z,by simpa only [Nat.cast_ofNat] using hz,hzN.trans (hyN.trans (hPower (by norm_num)))⟩
  have hEq : S.scaling d (S.displacement (d • g) w) = u :=
    (S.scaling d).symm_apply_eq.mp (newton_shell_dilation S hL₀ hd hf v) |>.symm
  have hEntry := step d (hStart.trans hLow) hg hWeights he' hUnit.ge hSize
    (show ‖w‖ ≤ 1 from ((S.scaling (L/d)).norm_map v).trans_le hv) hGraph
  dsimp only at hEntry
  change normAmp (toEnergy c (newtonShellLabel f L d))^2 = 1 at hUnit
  change completedSectors.scaling d (completedSectors.displacement
    (d • newtonShellLabel f L d) w) = u at hEq
  rw [hUnit,mul_one,hEq] at hEntry
  refine (hEntry tests).trans ?_
  refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hL₀ _) hLow
    (by norm_num : (-15/16:ℝ) ≤ 0)).trans ?_
  rw [← Real.rpow_mul hL₀.le]
  exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

end QG.Scalar.Dynamics.Einstein
