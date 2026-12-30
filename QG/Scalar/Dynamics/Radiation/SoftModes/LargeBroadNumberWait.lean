import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadWait
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadNumber
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJoint

/-! Rapid signed radial flight driven by ordinary occupation rather than an energy floor. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Scattering Fields QG.Spectral QG.Scalar.Dynamics.Einstein
open private softLabel_maximum from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSmooth
open private softGuard_energy_square from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftGuardJoin
open private softFlight_low softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
open private softEnergy_capped_raw from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftEnergy
open private soft_compare_isometries from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftMedium
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private response_square_enclosure from QG.Scalar.Fields.Probes.Moments.ResponseWeakPlacement
open private softGuard_bounded from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftGuardFlight
open private inverse_count_contract from QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadNumber

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

private theorem broad_wait_cuts (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {J D : ℝ} (hJ : 0 ≤ J) (z : x.H.E) :
    let Q := (responseSquareObservable.spectral S).P (Iio J)
    let P := x.F.energy.P (Iic D)
    let u := P (Q z)
    boundedEnergy x D u ∧ QG.Scalar.Integration.SquareCap x (Real.sqrt (J*c.length^2)) u ∧
      ‖z-u‖ ≤ ‖responseSquareCut S J z‖ + ‖x.F.energy.P (Ioi D) z‖ := by
  intro Q P u
  have hP : P u = u := by
    change (P*P) (Q z) = P (Q z)
    dsimp only [P]
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hQ : Q u = u := by
    change Q (P (Q z)) = P (Q z)
    rw [← softGuard_energy_square S hF measurableSet_Iic J (Q z)]
    have hQ₂ : Q (Q z) = Q z := by
      change (Q*Q) z = Q z
      dsimp only [Q]
      rw [← (responseSquareObservable.spectral S).inter _ _ measurableSet_Iio measurableSet_Iio, inter_self]
    exact congrArg P hQ₂
  refine ⟨hP, ?_, ?_⟩
  · have hlen : c.length ≠ 0 := (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)).ne'
    have hc := QG.Scalar.Integration.SquareCap.spectral S hF (J := 2*(J*c.length^2)) (by positivity) u
    rw [show 2*(J*c.length^2)/2 = J*c.length^2 by ring,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hlen)] at hc
    change QG.Scalar.Integration.SquareCap x (Real.sqrt (J*c.length^2)) (Q u) at hc
    rwa [hQ] at hc
  · have hDiffE : z-P z = x.F.energy.P (Ioi D) z := by
      apply sub_eq_iff_eq_add.2
      simpa only [P, compl_Iic, add_comm] using
        (response_projection_complement (x := x) (Iic D) measurableSet_Iic z).symm
    have hDiffS : z-Q z = responseSquareCut S J z := by
      apply sub_eq_iff_eq_add.2
      simpa only [Q, add_comm] using (response_square_enclosure S J z).symm
    have hEq : z-u = P (responseSquareCut S J z) + x.F.energy.P (Ioi D) z := by
      rw [← hDiffS, ← hDiffE, map_sub]
      dsimp only [u]
      abel
    rw [hEq]
    exact (norm_add_le _ _).trans (add_le_add
      (response_projection_contract x.F.energy measurableSet_Iic _) le_rfl)

private theorem inverse_count_perturb (S : Sectors x.H) (m : ℕ) (u z : x.H.E) :
    ‖closingInverseNumber S c.hbar m u‖ ≤ ‖closingInverseNumber S c.hbar m z‖ + ‖z-u‖ := by
  let B := closingInverseNumber S c.hbar m
  change ‖B u‖ ≤ ‖B z‖ + ‖z-u‖
  rw [show B u = B z + B (u-z) by rw [map_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    ((inverse_count_contract (c := c) S m _).trans_eq (norm_sub_rev u z)))

private theorem broad_wait_residual_cut (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {v : ℕ → x.H.E}
    (hv : JointColumn (S.jointEnergy c.hbar 1) L v) (k : ℕ) :
    let w := fun n => x.F.energy.P (Iic (L n^(91/100:ℝ))) (v n)
    (∀ n, boundedEnergy x (L n^(91/100:ℝ)) (w n)) ∧
    (∀ᶠ n in atTop, ‖v n-w n‖ ≤ L n^(-(k:ℝ)) ∧ ‖w n‖ ≤ L n) := by
  intro w
  let E := x.F.energy
  let d (n : ℕ) := L n^(91/100:ℝ)
  have hBound (n : ℕ) : boundedEnergy x (d n) (w n) := by
    change (E.P (Iic (d n)) * E.P (Iic (d n))) (v n) = E.P (Iic (d n)) (v n)
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  refine ⟨hBound,?_⟩
  let m := 2*(k+1)
  filter_upwards [jointColumn_energy v S hL hv m 1 zero_lt_one,
    jointColumn_energy v S hL hv 0 1 zero_lt_one,hL.eventually_ge_atTop 1] with n hGraph hNorm hOne
  have hLp := zero_lt_one.trans_le hOne
  have hd : 0 < d n := Real.rpow_pos_of_pos hLp _
  have hDecomp : v n - w n = E.P (Ioi (d n)) (v n) := by
    apply sub_eq_iff_eq_add.2
    simpa only [w, E, d, compl_Iic, add_comm] using
      (response_projection_complement (x := x) (Iic (d n)) measurableSet_Iic (v n)).symm
  rw [← hF,Real.rpow_one] at hGraph hNorm
  obtain ⟨y,hy,hyN⟩ := hGraph
  obtain ⟨a,ha,haN⟩ := hNorm
  rw [Nat.cast_zero,powerZero] at ha
  have hvN : ‖v n‖ ≤ L n := ha ▸ haN
  refine ⟨?_,(response_projection_contract E measurableSet_Iic _).trans hvN⟩
  rw [hDecomp]
  refine (softFlight_high_tail E (Nat.cast_nonneg m) hd.le hy).trans ?_
  calc
    _ ≤ (1+d n)^(-(m:ℝ)) * L n := mul_le_mul_of_nonneg_left hyN (by positivity)
    _ ≤ (d n)^(-(m:ℝ)) * L n :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hd (by linarith)
        (neg_nonpos.mpr (Nat.cast_nonneg m))) hLp.le
    _ ≤ _ := by
      dsimp only [d]
      rw [← Real.rpow_mul hLp.le]
      nth_rw 2 [← Real.rpow_one (L n)]
      rw [← Real.rpow_add hLp]
      exact Real.rpow_le_rpow_of_exponent_le hOne (by
        dsimp only [m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])

set_option maxHeartbeats 2000000 in
/-- The actual signed wait is rapidly close to free flight on joint columns
at every fixed positive power floor for the ordinary displacement norm. -/
theorem broadWait_large_count (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hLower : ∀ m : ℕ, AppliedLowerGain R₀ S (1/2) 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S) :
    ∃ ε > (0 : ℝ), ∀ (M : ℕ → ℝ), (∀ i, 0 ≤ M i) →
      ∀ {L : ℕ → ℝ}, Tendsto L atTop atTop → ∀ T : ℝ, ∀ {a g : ℕ → Amp},
      (∀ᶠ n in atTop, ∃ y, SmoothEnergy y ∧ (∀ i, xNorm i y ≤ M i) ∧ Amplitude (toAmp c y) ∧
        xNorm 1 y ^ 2 * (1+(R₀.d.windows.stage (L n^5) : ℝ)) ≤ ε ∧ a n = L n • toAmp c y) →
      (∀ᶠ n in atTop, g n = freeFlight T (a n)) →
      let U := fun n => ((pulseLabFrame x S (L n) (a n)).trans (pulseRadialWait f (L n*T))).trans
        (pulseLabFrame x S (L n) (g n)).symm
      let V := fun _ : ℕ => translations x.F.charge c.hbar (-T,0)
      ∀ v, JointColumn (S.jointEnergy c.hbar 1) L v → ∀ ξ > (0 : ℝ), ∀ k : ℕ, ∀ᶠ n in atTop,
        (L n)^ξ ≤ normAmp (a n) → ‖U n (v n) - V n (v n)‖ ≤ (L n)^(-(k:ℝ)) := by
  obtain ⟨δ,hδ,hEnergy⟩ := softGuard_radial_energy R₀ S hF hLower hUpper
  have hLen : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  refine ⟨δ*c.hbar/(2*c.length^2),by positivity [c.quantum],?_⟩
  intro M hM L hL T a g hPos hg U V v hv ξ hξ k
  let q := k+4
  let w (n : ℕ) := x.F.energy.P (Iic (L n^(91/100:ℝ))) (v n)
  obtain ⟨hW,hWPrice⟩ := broad_wait_residual_cut S hF hL hv (q+1)
  have ha : ∀ᶠ n in atTop, Amplitude (a n) := hPos.mono fun _ ⟨y,_,_,hy,_,h⟩ => h ▸ line_valid hy _
  obtain ⟨m,hm⟩ := broad_scaled_inverse_count S hL hv ha hξ q
  obtain ⟨K,hK,hEnergy⟩ := hEnergy m
  obtain ⟨A,_,hA,hLabel⟩ := softLabel_effectiveSize c M hM
  let C := 4*K*(|T|/c.hbar)+6
  have hScale (l : ℝ) : x.F.scaling l = S.scaling l := by rw [hF]; rfl
  filter_upwards [hWPrice,hm,hPos,hg,hL.eventually_ge_atTop 1,hL.eventually_ge_atTop C,
    hL.eventually hEnergy,hL.eventually (softLabel_maximum M),
    hL.eventually (softGuard_stage_lower R₀.d.windows (show 0 < δ/c.length^2 by positivity)),
    hL.eventually (softSquare_rapidTail_variable (c := c) S A hA (q+1)),
    hL.eventually (soft_scaled_high_tail S hF A hA (q+1))]
    with n hWPrice hm hPos hg hn hC hEnergy hMax hStage hSquare hTail hFloor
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
  let t := l*T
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
  have hClock : U n (v n) = softMovingClock f S l T (a n) (v n) := by
    simp only [U,LinearIsometryEquiv.trans_apply,pulseLabFrame,LinearIsometryEquiv.symm_trans,
      hScale,hg,pulseRadialWait_apply,softMovingClock,l]
  rw [hClock,show V n (v n) = x.F.free T (v n) by dsimp only [V]; rw [translations_time],
    softMovingClock_sub_free_norm f S hF hl T ha']
  refine (soft_compare_isometries (f.radial.trans U₀) (U₀.trans f.radial) z u).trans ?_
  change ‖U₀ (f.radial u)-f.radial (U₀ u)‖ + 2*‖z-u‖ ≤ _
  have ht₀ : |t|/c.hbar = l*(|T|/c.hbar) := by dsimp only [t]; rw [abs_mul,abs_of_pos hl,mul_div_assoc]
  have hR : l*l^(-(q:ℝ)) = l^(1-(q:ℝ)) := by nth_rw 1 [← Real.rpow_one l]; rw [← Real.rpow_add hl,sub_eq_add_neg]
  calc
    _ ≤ |t|/c.hbar*(K*(4*l^(-(q:ℝ)))) + 2*(3*l^(-(q:ℝ))) :=
      add_le_add hComm (mul_le_mul_of_nonneg_left hNear (by norm_num))
    _ ≤ |t|/c.hbar*(K*(4*l^(-(q:ℝ)))) + 2*(3*(l*l^(-(q:ℝ)))) := by
      gcongr; exact le_mul_of_one_le_left (by positivity) hn
    _ = C*(l*l^(-(q:ℝ))) := by rw [ht₀]; dsimp only [C]; ring
    _ ≤ l*(l*l^(-(q:ℝ))) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ ≤ (L n)^(-(k:ℝ)) := by
      rw [hR]
      nth_rw 1 [← Real.rpow_one l]
      rw [← Real.rpow_add hl]
      exact Real.rpow_le_rpow_of_exponent_le hn (by dsimp only [q]; push_cast; linarith)

end QG.Scalar.Dynamics.Radiation
