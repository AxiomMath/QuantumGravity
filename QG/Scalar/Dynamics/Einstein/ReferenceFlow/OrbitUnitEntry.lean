import QG.Scalar.Laboratory.Newton.Shear.NewtonFirstMotion
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
import QG.Scalar.Dynamics.Radiation.ThinShells.BroadThinPath
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadThinDates

/-! Unit-strength entry data at every interior moving date of a signed physical arc. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering Radiation QG.Spectral QG.Scalar.Laboratory
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Geometry (xNorm_eq_of_ae)
open Geometry.Dirichlet (freeSpace x_of_ae)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Fill exceptional indices once and obtain unit-strength entry data for
every sequence of dates whose physical times lie in the interior interval. -/
theorem orbit_unit_entry {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hPay : ∀ᶠ j in atTop, broadThinCost bits ℓ j ≤ |rate j|)
    (hcap : S.blocks.a ≤ broadThinCap c)
    {L : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ} {T τ : ℝ}
    {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp}
    (hL : Tendsto L atTop atTop)
    (hFloor : ∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ L n*xNorm 0 (toEnergy c (x n))^2)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hPath : ∀ᶠ n in atTop, ∃ (r : ℝ) (V : ↥freeSpace → ℝ),
      solves r (grad n) (toEnergy c (x n)) (y n) T ∧ NewtonKernelPair V ∧
      (∀ {f : Amp}, Amplitude f → ∀ h : X 2 (toEnergy c f),
        V (trialStrongPoint h) = ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) ∧
      ∀ q, |q| ≤ T → X 2 (grad n (y n q)) ∧
        newtonPoint (grad n (y n q)) =
          newtonPoint (y n q) + newtonGradient V (newtonPoint (y n q)))
    (hx : BroadEntry c L (fun _ => 1) x)
    (he : ∀ᶠ n in atTop, xNorm 0 (toEnergy c (x n))^2 ≤ c.mass*S.blocks.a/4)
    (hSmall : ∀ᶠ n in atTop, ∀ q, |q| ≤ T →
      xNorm 2 (y n q) ≤ min 1 (Real.sqrt (c.mass*S.blocks.a)/4))
    (hBound : ∀ m, ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ q, |q| ≤ T → xNorm m (y n q) ≤ C)
    (hGrad : ∃ M ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ q, |q| ≤ T →
      X 2 (grad n (y n q)) ∧ xNorm 2 (grad n (y n q)) ≤ M ∧
      ∀ u ∈ Ioc (0 : ℝ) 1, normAmp ((Metric.ball (0 : Space3) u).indicator (grad n (y n q))) ≤
        M * Real.sqrt u)
    (hτ : 0 ≤ τ) (hτT : τ < T)
    (hDates : ∀ᶠ n in atTop, ∀ s, ∃ q, |q| ≤ τ ∧ z n s = y n q) :
    ∃ w : ℕ → ℝ → Amp, w =ᶠ[atTop] z ∧
      ∀ s : ℕ → ℝ, BroadEntry c L (fun _ => 1) (fun n => toAmp c (w n (s n))) := by
  obtain ⟨R, hR, hInitial⟩ := hx.input.size 1
  obtain ⟨M, hM, hGrad⟩ := hGrad
  obtain ⟨K, hK, motion⟩ := newton_first_motion c hM
  have hMotion : ∀ᶠ n in atTop, ∀ q, |q| ≤ τ → SmoothEnergy (y n q) ∧
      Amplitude (toAmp c (y n q)) ∧
      (∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c (y n q)))) ∧
      normAmp (weightAmp (labelWeight 1) (toAmp c (y n q))) ≤ R + K * τ := by
    filter_upwards [hPath, hInitial, hGrad] with n path initial gradBound q hq
    obtain ⟨_, _, sol, _⟩ := path
    have hEnergy := (newton_energy_label c 2 (hx.input.valid n) (hx.input.weighted n 3)).1
    have hInitialNorm : normAmp (weightAmp (labelWeight 1) (x n)) ≤ R := by
      simpa only [abs_one, mul_one] using initial
    have ht := hq.trans_lt hτT
    obtain ⟨valid, weighted, size, _⟩ := motion (hτ.trans hτT.le) (hx.input.valid n)
      (hx.input.weighted n 1) hInitialNorm hEnergy sol gradBound q ht
    exact ⟨(sol.2 q (abs_le.mp ht.le)).2.1, valid, weighted,
      size.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq hK))⟩
  have hValid : ∀ᶠ n in atTop, ∀ s, Amplitude (toAmp c (z n s)) ∧
      ∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c (z n s))) := by
    filter_upwards [hMotion, hDates] with n data dates s
    obtain ⟨q, hq, hEq⟩ := dates s
    rw [hEq]
    exact ⟨(data q hq).2.1, (data q hq).2.2.1⟩
  obtain ⟨w, hw, hwValid⟩ := broad_thin_dates hValid
  have hAt : ∀ᶠ n in atTop, ∀ s, ∃ q, |q| ≤ τ ∧ w n s = y n q := by
    filter_upwards [hw, hDates] with n hEq dates
    rw [hEq]
    exact dates
  refine ⟨w, hw, fun s => ⟨⟨fun n => (hwValid n (s n)).1, fun n => (hwValid n (s n)).2, ?_⟩, ?_⟩⟩
  · intro m
    obtain ⟨C, hC, hEnergy⟩ := hBound m
    let P := (2 : ℝ)^m
    let Q := (2 : ℝ)^(m+1) / Real.sqrt c.hbar
    have hP : 0 ≤ P := by dsimp only [P]; positivity
    have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
    refine ⟨P * (R + K * τ) + Q * C,
      add_nonneg (mul_nonneg hP (add_nonneg hR (mul_nonneg hK hτ))) (mul_nonneg hQ hC), ?_⟩
    filter_upwards [hAt, hMotion, hEnergy] with n dates data bound
    obtain ⟨q, hq, hEq⟩ := dates (s n)
    obtain ⟨smooth, valid, weighted, firstBound⟩ := data q hq
    have zerothBound := (newton_lower_label (by decide : (0 : ℕ) ≤ 1) valid (weighted 1)).2.trans firstBound
    have hRound := toEnergy_toAmp c (y n q)
    simp only [hEq, abs_one, mul_one]
    calc
      _ ≤ P * normAmp (weightAmp (labelWeight 0) (toAmp c (y n q))) +
          Q * xNorm m (toEnergy c (toAmp c (y n q))) :=
        newton_label_norm_le_of_energy c m (weighted 0) (weighted m) (x_of_ae (smooth m) hRound.symm)
      _ ≤ P * (R + K * τ) + Q * C := add_le_add (mul_le_mul_of_nonneg_left zerothBound hP)
        (mul_le_mul_of_nonneg_left ((xNorm_eq_of_ae m hRound).trans_le (bound q (hq.trans hτT.le))) hQ)
  · refine broad_thin_path S trial windows hPay hcap (T := τ) (y := y) (grad := grad)
      hL hFloor hLive ?_ hx.intervals he ?_ ?_
    · filter_upwards [hPath] with n path
      obtain ⟨r, V, sol, pair, row, hPhase⟩ := path
      exact ⟨r, V, ⟨sol.1, fun q hq => sol.2 q (Icc_subset_Icc (neg_le_neg hτT.le) hτT.le hq)⟩,
        pair, row, fun q hq => hPhase q (hq.trans hτT.le)⟩
    · filter_upwards [hMotion, hSmall] with n data small q hq
      exact ⟨(data q hq).2.1, small q (hq.trans hτT.le)⟩
    · filter_upwards [hAt] with n dates
      obtain ⟨q, hq, hEq⟩ := dates (s n)
      rw [hEq]
      exact ⟨q, hq, toEnergy_toAmp c _⟩

end QG.Scalar.Dynamics.Einstein
