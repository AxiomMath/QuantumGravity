import QG.Scalar.Fields.Newton.Evolution.HighSolvedArc
import QG.Scalar.Fields.Newton.Evolution.HighForcedFlight

/-! All fixed orders on the very same trajectory. The three weak
operator bounds use one small parameter on the extended interval. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (lower_X xNorm_nonneg)
open private weakNorm weakNorm_nonneg from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

private abbrev E := ↥freeSpace

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

variable {S trial} {L τ : ℝ} {hL : 0 < L} {x : Amp} {B : Finset ℕ}
    {y z : ℝ → Amp} {grad : Amp → Amp}

theorem HighSolvedArc.incident (h : HighSolvedArc S trial hL B x τ y z grad) :
    SmoothEnergy (toEnergy c x) ∧ xNorm 0 (toEnergy c x)^2 ≤ c.mass*S.blocks.a/4 := by
  have hz : SmoothEnergy (toEnergy c x) := h.initial ▸ h.smooth 0
  have hSmall := h.small 0
  rw [h.start] at hSmall
  have hBound := pow_le_pow_left₀ (xNorm_nonneg 0 (toEnergy c x))
    ((lower_X (by decide : 0 ≤ 2) (hz 2)).2.trans hSmall.le) 2
  have hScale : 0 < c.mass * S.blocks.a := mul_pos (planck_pos c) S.blocks.a_pos
  rw [div_pow, Real.sq_sqrt hScale.le] at hBound
  exact ⟨hz, by linarith only [hBound, hScale]⟩

/-- The physical solution restricts to every smaller interval during
the continuation argument at another order. -/
theorem HighSolvedArc.restrict (h : HighSolvedArc S trial hL B x τ y z grad)
    {r T : ℝ} (hT : T ≤ τ + 1) (hInside : ∀ s, |s| ≤ T → xNorm 2 (y s) ≤ r) :
    solves (r + 1) grad (toEnergy c x) y T := by
  refine ⟨h.solution.1,fun s hs => ?_⟩
  have hs' := abs_le.mpr hs
  exact ⟨⟨h.smooth s 2,(hInside s hs').trans_lt (lt_add_one _)⟩,
    (h.solution.2 s (abs_le.mp (hs'.trans hT))).2⟩

variable (S trial)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)

include ha hWide hAngular

/-- A single order-m smallness test controls the nonlinear forcing
and the space and time variation of the interaction Hessian. -/
theorem high_solved_growth {m : ℕ} (hm : 6 ≤ m) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ L : ℝ in atTop,
    ∀ {hL : 0 < L} {B : Finset ℕ} {x : Amp} {τ : ℝ} {y z : ℝ → Amp} {grad : Amp → Amp},
      HighSolvedArc S trial hL B x τ y z grad → 0 ≤ τ →
      L^(99/100:ℝ) ≤ L*xNorm 0 (toEnergy c x)^2 →
      HighLive (c.mass*S.blocks.a) (L*xNorm 0 (toEnergy c x)^2) B →
      let d := xNorm m (toEnergy c x)
      let ε := C*d
      let G := newtonGradient (highBank S trial hL B)
      (1 + (τ+1))*d ≤ δ →
        ε ≤ 1/4 ∧ 4*τ*ε ≤ 1 ∧ ∀ s, |s| ≤ τ + 1 →
          xNorm m (y s) ≤ C*d ∧ xNorm m (grad (y s) - y s) ≤ C*d^2 ∧
          (∀ v, weakNorm (fderiv ℝ G (newtonPoint (y s)) v) ≤ ε * weakNorm v) ∧
          (∀ j : Axis, ∀ v : E, weakNorm (iteratedFDeriv ℝ 2 G (newtonPoint (y s))
            ![newtonPoint (spatialAxis j (y s)), v]) ≤ ε * weakNorm v) ∧
          ∀ v : E, weakNorm (iteratedFDeriv ℝ 2 G (newtonPoint (y s))
            ![newtonPoint (vectorField (grad (y s))), v]) ≤ ε * weakNorm v := by
  obtain ⟨r,D,hr,hD,hRows⟩ := high_selected_sum_estimate S trial ha hWide hAngular hm
  obtain ⟨A,hA,δ,hδ,hGrowth⟩ := high_arc_growth hm hD hr
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  let C := A + D*A^2 + 6*D*A
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,min δ ((1/4)/C),hC,lt_min hδ (by positivity),?_⟩
  filter_upwards [hRows] with L hRowsL
  intro hL B x τ y z grad h hτ hClock hLive d ε G hSmall
  have hPos := (Real.rpow_pos_of_pos hL _).trans_le hClock
  have hd : 0 < d := by
    refine lt_of_lt_of_le ?_ (lower_X (Nat.zero_le m) (h.incident.1 m)).2
    refine (xNorm_nonneg _ _).lt_of_ne ?_
    intro he
    rw [← he] at hPos
    norm_num at hPos
  have hBound : (1+(τ+1))*ε ≤ 1/4 := by
    rw [show (1+(τ+1))*ε = C*((1+(τ+1))*d) by dsimp only [ε]; ring]
    exact (le_div_iff₀' hC).mp (le_min_iff.mp hSmall).2
  have hε : 0 ≤ ε := (mul_pos hC hd).le
  have hClock' := hBound
  rw [add_mul,one_mul,add_mul,one_mul] at hClock'
  have hRows' := hRowsL hL h.incident.2 hClock hLive
  obtain ⟨_,hg⟩ := hGrowth h.price.1 h.price.2.1 hRows'
    (show 0 ≤ τ + 1 by positivity) hd (le_min_iff.mp hSmall).1 le_rfl h.initial
    h.smooth h.norms h.gradient (fun _ _ hT => h.restrict hT)
  refine ⟨by linarith only [hClock',hε,mul_nonneg hτ hε],
    by linarith only [hClock',hε],?_⟩
  intro s hs
  obtain ⟨hTop,hInside,hDsmall⟩ := hg s hs
  obtain ⟨R,hR,hEq,hRow⟩ := hRows' (y s) (h.smooth s) hInside
  obtain ⟨hGrad,hPoint⟩ := h.gradient s
  have hD₁ : D*xNorm m (y s) ≤ 1 := by linarith only [hDsmall]
  obtain ⟨hAxis,hTime⟩ := hRow.velocity hm (h.smooth s) hGrad hD.le hPoint hD₁ hR hEq
  have hForce₀ : 0 ≤ D * A ^ 2 := mul_nonneg hD.le (sq_nonneg _)
  have hVelocity₀ : 0 ≤ 6 * D * A := by positivity
  have h₁ : A ≤ C := by
    dsimp only [C]
    linarith only [hForce₀, hVelocity₀]
  have h₂ : D * A ^ 2 ≤ C := by
    dsimp only [C]
    linarith only [hA₀, hVelocity₀]
  have h₃ : 6 * D * A ≤ C := le_add_of_nonneg_left (add_nonneg hA₀.le hForce₀)
  have hVel : 6 * D * xNorm m (y s) ≤ ε := calc
    _ ≤ 6 * D * (A*d) := mul_le_mul_of_nonneg_left hTop (by positivity)
    _ ≤ ε := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₃ hd.le
  have hHess : D * xNorm m (y s) ≤ ε :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [hD] : D ≤ 6*D)
      (xNorm_nonneg _ _)) hVel
  refine ⟨hTop.trans (mul_le_mul_of_nonneg_right h₁ hd.le),?_,
    fun v => (hRow.2.1 v).trans (mul_le_mul_of_nonneg_right hHess (weakNorm_nonneg v)),
    fun j v => (hAxis j v).trans (mul_le_mul_of_nonneg_right hVel (weakNorm_nonneg v)),
    fun v => (hTime v).trans (mul_le_mul_of_nonneg_right hVel (weakNorm_nonneg v))⟩
  calc
    _ ≤ D * xNorm m (y s)^2 := (hRow.gradient_sub_bounds (h.smooth s) hGrad hPoint).2
    _ ≤ D * (A * d)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (xNorm_nonneg _ _) hTop 2) hD.le
    _ ≤ C * d^2 := by rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)

end QG.Scalar.Fields
