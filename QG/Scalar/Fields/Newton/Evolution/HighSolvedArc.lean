import QG.Scalar.Fields.Newton.Activation.HighSelectedEstimate
import QG.Scalar.Fields.Newton.Evolution.HighFiniteLive
import QG.Scalar.Fields.Newton.Evolution.HighBandSolution
import QG.Scalar.Fields.Newton.Readings.HighArcGrowth

/-! The signed physical ODE on the selected bank, including its
two-sided continuation at the ends of the prescribed interval. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (lower_X xNorm_nonneg)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private high_band_total_derivative from QG.Scalar.Fields.Newton.Evolution.HighBandSolution

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private abbrev E := ↥freeSpace

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- One and the same interaction is used for every order of the
spatial estimate, for the evolution and for the tangent. -/
def highBank {L : ℝ} (hL : 0 < L) (B : Finset ℕ) (p : E) : ℝ :=
  ∑ i ∈ B, highTrialRow S.design trial.stages hL i p

/-- The extended solution y and its restriction z with frozen outer
dates. The equation is imposed on the entire signed interval, and
the clamped dates carry the continuous weighted labels for the
joint expansion. -/
structure HighSolvedArc {L : ℝ} (hL : 0 < L) (B : Finset ℕ) (x : Amp)
    (τ : ℝ) (y z : ℝ → Amp) (grad : Amp → Amp) : Prop where
  price : HighPhasePrice {p : E | ‖p‖ ≤ min 1 (newtonPhaseRadius c S.blocks.a)}
    (highBank S trial hL B)
  invariant : ∀ b p, highBank S trial hL B (newtonTranslate b p) = highBank S trial hL B p
  value : ∀ {f : Amp}, Amplitude f → ∀ hf : X 2 (toEnergy c f),
    highBank S trial hL B (trialStrongPoint hf) =
      ∑ i ∈ B, newtonSignedValue S.design trial.stages f L i
  initial : y 0 = toEnergy c x
  smooth : ∀ s, SmoothEnergy (y s)
  norms : ∀ m, ContinuousOn (fun s => xNorm m (y s)) (Icc (-(τ+1)) (τ+1))
  gradient : ∀ s, SmoothEnergy (grad (y s)) ∧
    newtonPoint (grad (y s)) = newtonPoint (y s) +
      newtonGradient (highBank S trial hL B) (newtonPoint (y s))
  solution : solves 2 grad (toEnergy c x) y (τ+1)
  start : z 0 = toEnergy c x
  agree : ∀ s, |s| ≤ τ → z s = y s
  dates : ∀ s, ∃ q, |q| ≤ τ + 1 ∧ z s = y q
  labels : ∀ s, SmoothEnergy (z s) ∧ Amplitude (toAmp c (z s))
  weighted : ∀ s p, Amplitude (weightAmp (labelWeight p) (toAmp c (z s)))
  continuous : Continuous (fun s => ampLp (toAmp c (z s))) ∧
    ∀ p, Continuous (fun s => ampLp (weightAmp (labelWeight p) (toAmp c (z s))))
  small : ∀ s, xNorm 2 (z s) < Real.sqrt (c.mass*S.blocks.a)/4
  collar : ∀ s, L*xNorm 0 (z s)^2 ∈ Icc
    (31/32*(L*xNorm 0 (toEnergy c x)^2)) (33/32*(L*xNorm 0 (toEnergy c x)^2))
  conserved : ∀ s, flux (z s) = flux (toEnergy c x) ∧
    xNorm 0 (z s)^2 + (∑ i ∈ B, newtonSignedValue S.design trial.stages (toAmp c (z s)) L i) =
      xNorm 0 (toEnergy c x)^2 +
        ∑ i ∈ B, newtonSignedValue S.design trial.stages (toAmp c (toEnergy c x)) L i
  equation : ∀ s, |s| ≤ τ → HighArcAt c L z
    (fun f => ∑ i ∈ B, newtonSignedValue S.design trial.stages f L i) s
    (newtonSignedLabel c (grad (z s) - z s))

variable (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)

include ha hWide hAngular

/-- Existence on the full signed interval under the order-six
smallness condition. Neither the radius nor the onset depends
on the incident label, the size of the live bank or the date. -/
theorem high_selected_solution :
    ∃ δ > (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ (hL : 0 < L) {B : Finset ℕ} {x : Amp} {τ : ℝ}, 0 ≤ τ →
      Amplitude x → (∀ p, Amplitude (weightAmp (labelWeight p) x)) →
      (1 + (τ+1)) * xNorm 6 (toEnergy c x) ≤ δ →
      L^(99/100:ℝ) ≤ L*xNorm 0 (toEnergy c x)^2 →
      HighLive (c.mass*S.blocks.a) (L*xNorm 0 (toEnergy c x)^2) B →
      ∃ y z grad, HighSolvedArc S trial hL B x τ y z grad := by
  let ρ := min 1 (newtonPhaseRadius c S.blocks.a)
  have hρ : 0 < ρ := lt_min zero_lt_one (newton_phase_radius_pos c S.blocks.a_pos)
  have hρ₁ : ρ ≤ 1 := min_le_left _ _
  have hScale : 0 < c.mass * S.blocks.a := mul_pos (planck_pos c) S.blocks.a_pos
  have hρr : ρ ≤ Real.sqrt (c.mass*S.blocks.a)/4 :=
    (min_le_right _ _).trans (div_le_self (by positivity)
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  obtain ⟨r,D,hr₀,hD,hRows⟩ := high_selected_sum_estimate S trial ha hWide hAngular (m := 6) le_rfl
  let R := min r (ρ/2)
  have hR : 0 < R := lt_min hr₀ (half_pos hρ)
  have hRρ : R < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  obtain ⟨_,_,δ,hδ,hGrowth⟩ := high_arc_growth (m := 6) le_rfl hD hR
  refine ⟨min δ ρ,lt_min hδ hρ,?_⟩
  filter_upwards [hRows,high_finite_live S trial,
    high_phase_hamiltonian S.design trial.stages trial.width (high_flight_size ha)
      (min_le_right _ _) hρ₁] with L hEstimate hFinish hPrice
  intro hL B x τ hτ hx hw hSmall hClock hLive
  let z₀ := toEnergy c x
  let d := xNorm 6 z₀
  let V := highBank S trial hL B
  let H := fun p => strongFree p + V p
  have hz₀ : SmoothEnergy z₀ := fun m => (newton_energy_label c m hx (hw (m+1))).1
  have hd₀ : 0 < xNorm 0 z₀ := by
    refine (xNorm_nonneg 0 z₀).lt_of_ne ?_
    intro he
    have hPos := (Real.rpow_pos_of_pos hL _).trans_le hClock
    change 0 < L * xNorm 0 z₀ ^ 2 at hPos
    rw [← he] at hPos
    norm_num at hPos
  have hLow : xNorm 0 z₀ ≤ d := (lower_X (by decide : 0 ≤ 6) (hz₀ 6)).2
  have hd : 0 < d := hd₀.trans_le hLow
  have hdρ : d ≤ ρ := (le_mul_of_one_le_left hd.le
    (show 1 ≤ 1 + (τ+1) by linarith only [hτ])).trans (le_min_iff.mp hSmall).2
  have he : xNorm 0 z₀ ^ 2 ≤ c.mass*S.blocks.a/4 := by
    have h := pow_le_pow_left₀ hd₀.le (hLow.trans (hdρ.trans hρr)) 2
    rw [div_pow, Real.sq_sqrt hScale.le] at h
    linarith only [h, hScale]
  obtain ⟨hV,hInv,hH,hHInv,hValue,N,Φ,hSplit,hΦ,hClock'⟩ := hPrice hL he hClock hLive
  obtain ⟨K,_,hBound,_⟩ := hV.2.2
  have hT : 0 ≤ τ + 1 := by positivity
  obtain ⟨y,grad,hy₀,hy,hCont,hGrad,hBand⟩ :=
    high_band_solution hV.1 hV.2.1 hInv
      (D := K) (fun p hp => (hBound p (le_trans hp hRρ.le)).2)
      hR hT N hSplit hΦ hClock' hz₀
  obtain ⟨hSol,hTop⟩ := hGrowth hV.1 hV.2.1
    (fun p hp hpR => hEstimate hL he hClock hLive p hp (hpR.trans (min_le_left _ _)))
    hT hd (le_min_iff.mp hSmall).1 le_rfl hy₀ hy hCont hGrad hBand
  have hInside (s : ℝ) (hs : |s| ≤ τ + 1) : xNorm 2 (y s) < ρ :=
    ((lower_X (by decide : 2 ≤ 6) (hy s 6)).2.trans (hTop s hs).2.1).trans_lt hRρ
  have hSolve : solves (ρ+1) grad z₀ y (τ+1) :=
    ⟨hSol.1,fun s hs => ⟨⟨hy s 2,(hInside s (abs_le.mpr hs)).trans (lt_add_one _)⟩,
      (hSol.2 s hs).2⟩⟩
  have hPath : NewtonFinitePath H ρ τ z₀ y grad :=
    ⟨⟨τ+1,lt_add_one _,hSolve,hInside⟩,fun s => ⟨(hGrad s).1 2,
      (hGrad s).2.trans (newton_gradient_eq (high_band_total_derivative hV.1 _)).symm⟩⟩
  obtain ⟨T,hτT,z,hStart,hEq,hDates,hLabel,hWeight,hC,hW,hSmall',hBand',hSave,hArc⟩ :=
    hFinish (V := V) hClock hLive hτ hρr hx hw (hz₀ 2) hy₀ hH hHInv hValue hPath
  refine ⟨y,z,grad,hV,hInv,hValue,hy₀,hy,hCont,hGrad,?_,hStart,hEq,?_,hLabel,hWeight,
    ⟨hC,hW⟩,fun s => (hSmall' s).trans_le hρr,hBand',hSave,hArc⟩
  · exact ⟨hSol.1,fun s hs => ⟨⟨hy s 2,(hInside s (abs_le.mpr hs)).trans_le
      (hρ₁.trans (by norm_num))⟩,(hSol.2 s hs).2⟩⟩
  · intro s
    obtain ⟨q,hq,heq⟩ := hDates s
    exact ⟨q,hq.trans (by linarith only [hτT.2]),heq⟩

end QG.Scalar.Fields
