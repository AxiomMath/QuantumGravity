import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSquareGuards

/-! Vanishing of the exact right guards before both row orientations. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredConversionWindow QG.Scalar.Integration.RegisteredConversionGate
open QG.Scalar.Integration.RegisteredConversionRow

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private visible_wave from QG.Scalar.Integration.LocalTests.RegisteredVisibleCuts
open private outerSubtractionObservable outerSubtraction_mem
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard
open private row_zero_of_rightGate from QG.Scalar.Integration.Splitting.RegisteredConversionRow

variable {c : Constants} {P : ∀ n, Shell n → Prop} {v : completedHilbert.E}

theorem outerShell_project (hv : OuterShellSupport c P v) {A : Set ℝ} (hA : MeasurableSet A) :
    OuterShellSupport c P ((base c).F.energy.P A v) := by
  intro n
  filter_upwards [hv n, energy_wave (base c) hA n v] with k hk hw σ hn
  apply hk σ
  intro hz
  apply hn
  rw [hw]
  split
  · exact hz
  · rfl

theorem outerShell_compression (hv : OuterShellSupport c P v) (d n : ℕ) :
    OuterShellSupport c P (compressionInput (base c) d n v).val := by
  change OuterShellSupport c P ((base c).F.energy.P (Iic (d : ℝ))
    ((base c).F.number.P (Iic (n : ℝ)) v))
  apply outerShell_project _ measurableSet_Iic
  intro m
  filter_upwards [hv m, (base c).F.count (Iic (n : ℝ)) measurableSet_Iic m v] with k hk hw σ hn
  apply hk σ
  intro hz
  apply hn
  rw [hw]
  split
  · exact hz
  · rfl

theorem outerRow_right_zero (hv : OuterShellSupport c P v)
    (R : ∀ n, Shell n → Prop) (A : Op completedHilbert)
    (hWave : ∀ n w, ∀ᵐ k ∂volume,
      completedSectors.wave n (A w) k = if R n k then completedSectors.wave n w k else 0)
    {g : ℝ → ℂ} (hg : IsBoundedBorel g)
    (hMiss : ∀ n (k : Shell n), P n k → g (c.mass*Body.energy c k) ≠ 0 → ¬ R n k) :
    A ((base c).F.energy.bounded g v) = 0 := by
  apply completedSectors.ext
  intro n
  filter_upwards [hv n, hWave n ((base c).F.energy.bounded g v),
    fock_energy_bounded_wave (base c).F hg n v, wave_zero completedSectors n]
    with k hk hA hG hZero
  change completedSectors.wave n 0 k = (0 : Spins n → ℂ) at hZero
  rw [hA, hZero]
  split_ifs with hr
  · refine hG.trans ?_
    funext σ
    change g (freeTotal c.hbar k).1 • (base c).F.wave n v k σ = 0
    rw [shell_impulse_physical_energy]
    by_cases hσ : (base c).F.wave n v k σ = 0
    · rw [hσ, smul_zero]
    by_cases hz : g (c.mass*Body.energy c k) = 0
    · rw [hz, zero_smul]
    exact (hMiss n k (hk σ hσ) hz hr).elim
  · rfl

theorem outerRow_mask_zero (hv : OuterShellSupport c P v)
    (R : ∀ n, Shell n → Prop) (A : Op completedHilbert)
    (hWave : ∀ n w, ∀ᵐ k ∂volume,
      completedSectors.wave n (A w) k = if R n k then completedSectors.wave n w k else 0)
    (hMiss : ∀ n (k : Shell n), P n k → ¬ R n k) :
    A v = 0 := by
  rw [← boundedOne (base c).F.energy v]
  exact outerRow_right_zero hv R A hWave (g := 1) bbOne (fun n k hk _ => hMiss n k hk)

private theorem outerRow_window_floor (s : Schedule) (j : ℕ) (D : ℝ)
    (h : wide c j (c.mass*D) ≠ 0 ∨ narrow c s j (c.mass*D) ≠ 0) :
    r j / 4 ≤ D := by
  by_contra! hD
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  obtain ⟨hn, hw⟩ := floor_of_le (c := c) (j := j) le_rfl s (c.mass*D) (by
    have h := mul_lt_mul_of_pos_left hD hm
    linarith only [h, show c.mass*(r j/4) = c.mass*r j/4 by ring])
  exact h.elim (fun h => h hw) (fun h => h hn)

theorem outerSquare_common_zero (visible j : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (n : ℕ) (hv : OuterShellSupport c P v)
    (hMiss : ∀ m (k : Shell m), P m k → ¬outerVisibleCarrier c visible j stage k) :
    commonTerm c visible stage K n j v = 0 := by
  have hz := outerRow_mask_zero hv (fun _ k => outerVisibleCarrier c visible j stage k)
    (outerVisibleCarrierProjection completedSectors c visible j stage)
    (visible_wave c visible j stage) hMiss
  simp only [commonTerm, hz, map_zero]

theorem outerSquare_subtracted_zero (s : Schedule) (visible j : ℕ) (stage : ℕ → ℕ)
    (near middle T : ℕ → Op completedHilbert) (hv : OuterShellSupport c P v)
    (hMiss : ∀ n (k : Shell n), P n k → r j/4 ≤ Body.energy c k →
      ¬outerSubtractionEligible c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ)) k) :
    subtractedTerm c s visible stage near middle T j v = 0 := by
  let p : ℝ := (stage j : ℝ)^(-(3/4) : ℝ)
  let G := outerSubtractionProjection completedSectors c visible (r j) p
  have hWave (n : ℕ) (w : completedHilbert.E) : ∀ᵐ k ∂volume,
      completedSectors.wave n (G w) k =
        if outerSubtractionEligible c visible (r j) p k then completedSectors.wave n w k else 0 := by
    filter_upwards [(outerSubtractionObservable c visible (r j) p).spectral_event
      completedSectors {1} (measurableSet_singleton 1) n w] with k hk
    exact hk.trans (by rw [outerSubtraction_mem])
  have hKill {g : ℝ → ℂ} (hg : IsBoundedBorel g)
      (hf : ∀ e, g (c.mass*e) ≠ 0 → r j/4 ≤ e) :
      G ((base c).F.energy.bounded g v) = 0 :=
    outerRow_right_zero hv _ G hWave hg fun n k hk h => hMiss n k hk (hf _ h)
  have hw := hKill (wide_borel c j) (fun e h => outerRow_window_floor s j e (Or.inl h))
  have hn := hKill (g := fun e => narrow c s j e * narrow c s j e)
      (bbMul (narrow_borel c s j) (narrow_borel c s j))
    (fun e h => outerRow_window_floor (c := c) s j e (Or.inr (fun hz => h (by rw [hz, zero_mul]))))
  let E : Spectrum completedHilbert := (base c).F.energy
  let Q (u : completedHilbert.E) := G (near j (middle j (T j (middle j (near j (G u))))))
  change G (E.bounded (wide c j) v) = 0 at hw
  change G (E.bounded (fun e => narrow c s j e * narrow c s j e) v) = 0 at hn
  change (1/2 : ℂ) •
    (E.bounded (fun e => narrow c s j e * narrow c s j e) (Q (E.bounded (wide c j) v)) +
      E.bounded (wide c j) (Q (E.bounded (fun e => narrow c s j e * narrow c s j e) v))) = 0
  simp only [Q, hw, hn, map_zero, add_zero, smul_zero]

theorem outerSquare_conversion_zero (s : Schedule) (stage : ℕ → ℕ) (j : ℕ)
    (L K : Op completedHilbert) (hv : OuterShellSupport c P v)
    (hMiss : ∀ n (k : Shell n), P n k → r j/4 ≤ Body.energy c k →
      ¬eligible c (r j) ((stage j : ℝ)^(-(3/4) : ℝ)) k) :
    row c s stage j L K v = 0 := by
  have hKill {g : ℝ → ℂ} (hg : IsBoundedBorel g)
      (hf : ∀ e, g (c.mass*e) ≠ 0 → r j/4 ≤ e) :
      gate c (r j) ((stage j : ℝ)^(-(3/4) : ℝ)) ((base c).F.energy.bounded g v) = 0 :=
    outerRow_right_zero hv _ _ (gate_wave c _ _) hg fun n k hk h => hMiss n k hk (hf _ h)
  exact row_zero_of_rightGate c s stage j L K v
    (hKill (wide_borel c j) (fun e h => outerRow_window_floor s j e (Or.inl h)))
    (hKill (g := fun e => narrow c s j e * narrow c s j e)
      (bbMul (narrow_borel c s j) (narrow_borel c s j))
      (fun e h => outerRow_window_floor (c := c) s j e (Or.inr (fun hz => h (by rw [hz, zero_mul])))))

end QG.Scalar.Dynamics.Radiation
