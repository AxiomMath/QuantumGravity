import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadNumberWait

/-! Rapid radial flight at bounded moving dates under a large count floor. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral Radiation
open private softLabel_maximum from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSmooth
open private softFlight_low from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
open private softEnergy_capped_raw from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftEnergy
open private soft_compare_isometries from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftMedium
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds
open private softGuard_bounded from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftGuardFlight
open private broad_wait_cuts inverse_count_perturb broad_wait_residual_cut
  from QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadNumberWait

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

set_option maxHeartbeats 2000000 in
/-- The actual signed wait is rapidly close to free flight on joint columns
at bounded moving dates and every fixed positive power floor for the
ordinary displacement norm. -/
theorem orbit_wait_large_count (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hLower : ∀ m : ℕ, AppliedLowerGain R₀ S (1/2) 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S) :
    ∃ ε > (0 : ℝ), ∀ (M : ℕ → ℝ), (∀ i, 0 ≤ M i) →
      ∀ {L : ℕ → ℝ}, Tendsto L atTop atTop → ∀ T : ℕ → ℝ,
      (∃ B : ℝ, ∀ᶠ n in atTop, |T n| ≤ B) → ∀ {a g : ℕ → Amp},
      (∀ᶠ n in atTop, ∃ y, SmoothEnergy y ∧ (∀ i, xNorm i y ≤ M i) ∧ Amplitude (toAmp c y) ∧
        xNorm 1 y ^ 2 * (1+(R₀.d.windows.stage (L n^5) : ℝ)) ≤ ε ∧ a n = L n • toAmp c y) →
      (∀ᶠ n in atTop, g n = freeFlight (T n) (a n)) →
      let U := fun n => ((pulseLabFrame x S (L n) (a n)).trans (pulseRadialWait f (L n * T n))).trans
        (pulseLabFrame x S (L n) (g n)).symm
      let V := fun n => translations x.F.charge c.hbar (-(T n), 0)
      ∀ v, JointColumn (S.jointEnergy c.hbar 1) L v → ∀ ξ > (0 : ℝ), ∀ k : ℕ, ∀ᶠ n in atTop,
        (L n)^ξ ≤ normAmp (a n) → ‖U n (v n) - V n (v n)‖ ≤ (L n)^(-(k:ℝ)) := by
  obtain ⟨δ,hδ,hEnergy⟩ := softGuard_radial_energy R₀ S hF hLower hUpper
  have hLen : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  refine ⟨δ*c.hbar/(2*c.length^2),by positivity [c.quantum],?_⟩
  intro M hM L hL T hDate a g hPos hg U V v hv ξ hξ k
  obtain ⟨Tmax, hTmax⟩ := hDate
  let q := k+4
  let w (n : ℕ) := x.F.energy.P (Iic (L n^(91/100:ℝ))) (v n)
  obtain ⟨hW,hWPrice⟩ := broad_wait_residual_cut S hF hL hv (q+1)
  have ha : ∀ᶠ n in atTop, Amplitude (a n) := hPos.mono fun _ ⟨y,_,_,hy,_,h⟩ => h ▸ line_valid hy _
  obtain ⟨m,hm⟩ := broad_scaled_inverse_count S hL hv ha hξ q
  obtain ⟨K,hK,hEnergy⟩ := hEnergy m
  obtain ⟨A,_,hA,hLabel⟩ := softLabel_effectiveSize c M hM
  let C := 4*K*(Tmax/c.hbar)+6
  have hScale (l : ℝ) : x.F.scaling l = S.scaling l := by rw [hF]; rfl
  filter_upwards [hWPrice,hm,hPos,hg,hTmax,hL.eventually_ge_atTop 1,hL.eventually_ge_atTop C,
    hL.eventually hEnergy,hL.eventually (softLabel_maximum M),
    hL.eventually (softGuard_stage_lower R₀.d.windows (show 0 < δ/c.length^2 by positivity)),
    hL.eventually (softSquare_rapidTail_variable (c := c) S A hA (q+1)),
    hL.eventually (soft_scaled_high_tail S hF A hA (q+1))]
    with n hWPrice hm hPos hg hT hn hC hEnergy hMax hStage hSquare hTail hFloor
  let l := L n
  let Z := (S.displacement (a n)).trans (S.scaling l)
  let z := Z (v n)
  let z₀ := Z (w n)
  let D := c.mass*l^3
  let B := δ/(1+(R₀.d.windows.stage (l^5):ℝ))
  let J := B/c.length^2
  let u := x.F.energy.P (Iic D) ((responseSquareObservable.spectral S).P (Iio J) z₀)
  obtain ⟨y,hy,hY,hAy,hSmall,hLabelEq⟩ := hPos
  have hl := zero_lt_one.trans_le hn
  have ha' : Amplitude (a n) := hLabelEq ▸ line_valid hAy _
  obtain ⟨hMean,hWeight,hCentre⟩ := hLabel l hn y hy hY hAy
  let d := 1+l^2*normAmp y^2
  have hDtop : d ≤ l^(3:ℝ) := hMax hY
  have hMean' : 1+(pairAmp (a n) (weightAmp (fun k => c.hbar*‖k‖) (a n))).re = d := by rwa [hLabelEq]
  have hWeight' (j : ℕ) : Amplitude (weightAmp (softConcentrationWeight c j) (a n)) ∧
      normAmp (weightAmp (softConcentrationWeight c j) (a n)) ≤ Real.sqrt d * A j l := by
    have hNorm := (hWeight j).2.2.2
    rw [hMean] at hNorm
    rw [hLabelEq]
    exact ⟨(hWeight j).2.1,hNorm⟩
  have hCapCentre : responseCoherentSquareCenter (toAmp c y) ≤ J/2 := by
    apply hCentre.trans
    rw [div_le_iff₀ c.quantum]
    apply (mul_le_mul_iff_left₀ (show 0 < 1+(R₀.d.windows.stage (l^5) : ℝ) by positivity)).mp
    exact hSmall.trans_eq (by dsimp only [J,B]; field_simp)
  have hJ : l^(-3/20:ℝ) ≤ J := by
    dsimp only [J,B]
    simpa only [div_div,mul_comm] using hStage
  have hW' := hW n
  have hCutS : ‖responseSquareCut S J z₀‖ ≤ l^(-((q+1:ℕ):ℝ))*‖w n‖ := by
    have hwFixed : (S.fock c.hbar).energy.P (Iic (l^(91/100:ℝ))) (w n) = w n := by
      rw [← hF]
      exact hW n
    have h := hSquare hJ hAy hCapCentre (fun j => ⟨(hWeight j).1,(hWeight j).2.2.1⟩) hwFixed
    rw [← hLabelEq] at h
    exact h
  have hCutE : ‖x.F.energy.P (Ioi D) z₀‖ ≤ l^(-((q+1:ℕ):ℝ))*‖w n‖ := by
    have h := hTail ha' (hMean'.trans_le hDtop) (fun j => by rw [hMean']; exact hWeight' j) hW'
    rw [hScale] at h
    exact h
  obtain ⟨hCap,hSq,hCut⟩ := broad_wait_cuts S hF (J := J) (D := D) (by positivity) z₀
  have hB : J*c.length^2 = B := div_mul_cancel₀ _ (pow_ne_zero _ hLen.ne')
  rw [hB] at hSq
  have hRpow : l^(-((q+1:ℕ):ℝ))*l = l^(-(q:ℝ)) := by
    nth_rw 2 [← Real.rpow_one l]
    rw [← Real.rpow_add hl]
    congr 1
    push_cast
    ring
  have hNear : ‖z-u‖ ≤ 3*l^(-(q:ℝ)) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ z₀ _).trans ?_
    have hZ : ‖z-z₀‖ ≤ l^(-(q:ℝ)) := by
      change ‖Z (v n)-Z (w n)‖ ≤ _
      rw [← map_sub,LinearIsometryEquiv.norm_map]
      exact hWPrice.1.trans (Real.rpow_le_rpow_of_exponent_le hn (by push_cast; linarith))
    have hTailTerm : l^(-((q+1:ℕ):ℝ))*‖w n‖ ≤ l^(-(q:ℝ)) := by
      have hwNorm : ‖w n‖ ≤ l := hWPrice.2
      exact (mul_le_mul_of_nonneg_left hwNorm
        (Real.rpow_nonneg hl.le (-((q+1:ℕ):ℝ)))).trans_eq hRpow
    exact (add_le_add hZ (hCut.trans (add_le_add (hCutS.trans hTailTerm) (hCutE.trans hTailTerm)))).trans_eq (by ring)
  have hInv : ‖closingInverseNumber S c.hbar m u‖ ≤ 4*l^(-(q:ℝ)) :=
    (inverse_count_perturb S m u z).trans ((add_le_add (hm hFloor) hNear).trans_eq (by ring))
  obtain ⟨uE,huE⟩ := softEnergy_capped_raw (by positivity [planck_pos c] : 0 < D) hCap
  let t := l * T n
  let U₀ := lowerClock_freeUnitary x t
  have hComm : ‖U₀ (f.radial u) - f.radial (U₀ u)‖ ≤ |t|/c.hbar*(K*(4*l^(-(q:ℝ)))) := by
    apply softFlight_low f.radial huE t
    intro s _
    let τ := t*s
    obtain ⟨e,he,heN⟩ := hEnergy (response_free_boundedEnergy τ hCap)
      (softGuard_bounded S hF hSq (forwardBB c.hbar τ))
      (boundedPreserves freqMeas (forwardBB c.hbar τ) huE)
    have hi : ‖closingInverseNumber S c.hbar m (x.F.free τ u)‖ =
        ‖closingInverseNumber S c.hbar m u‖ := by
      rw [hF]
      exact rareReturn_closing_inverseNumber_free (c := c) S m τ u
    exact ⟨e,he,heN.trans (mul_le_mul_of_nonneg_left (hi.le.trans hInv) hK)⟩
  have hClock : U n (v n) = softMovingClock f S l (T n) (a n) (v n) := by
    simp only [U,LinearIsometryEquiv.trans_apply,pulseLabFrame,LinearIsometryEquiv.symm_trans,
      hScale,hg,pulseRadialWait_apply,softMovingClock,l]
  rw [hClock,show V n (v n) = x.F.free (T n) (v n) by dsimp only [V]; rw [translations_time],
    softMovingClock_sub_free_norm f S hF hl (T n) ha']
  refine (soft_compare_isometries (f.radial.trans U₀) (U₀.trans f.radial) z u).trans ?_
  change ‖U₀ (f.radial u)-f.radial (U₀ u)‖ + 2*‖z-u‖ ≤ _
  have ht₀ : |t|/c.hbar = l*(|T n|/c.hbar) := by dsimp only [t]; rw [abs_mul,abs_of_pos hl,mul_div_assoc]
  have hR : l*l^(-(q:ℝ)) = l^(1-(q:ℝ)) := by nth_rw 1 [← Real.rpow_one l]; rw [← Real.rpow_add hl,sub_eq_add_neg]
  calc
    _ ≤ |t|/c.hbar*(K*(4*l^(-(q:ℝ)))) + 2*(3*l^(-(q:ℝ))) :=
      add_le_add hComm (mul_le_mul_of_nonneg_left hNear (by norm_num))
    _ ≤ |t|/c.hbar*(K*(4*l^(-(q:ℝ)))) + 2*(3*(l*l^(-(q:ℝ)))) := by
      gcongr; exact le_mul_of_one_le_left (by positivity) hn
    _ = (4*K*(|T n|/c.hbar)+6)*(l*l^(-(q:ℝ))) := by rw [ht₀]; ring
    _ ≤ C*(l*l^(-(q:ℝ))) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hT c.quantum.le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hK)) le_rfl
    _ ≤ l*(l*l^(-(q:ℝ))) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ ≤ (L n)^(-(k:ℝ)) := by
      rw [hR]
      nth_rw 1 [← Real.rpow_one l]
      rw [← Real.rpow_add hl]
      exact Real.rpow_le_rpow_of_exponent_le hn (by dsimp only [q]; push_cast; linarith)

end QG.Scalar.Dynamics.Einstein
