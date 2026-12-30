import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadDirectLower

/-! Square support separated from the coherent centre of a bounded orbit entry. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation Recognition QG.Spectral
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open private softSquare_event_gap_bound direct_square_weight
  from QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadDirectLower
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

/-- The square projection onto an event changes the column by a rapid error
when the discarded spectrum is separated from its coherent centre. -/
private theorem orbit_square_event {c : Constants} {L R D : ℕ → ℝ}
    {v : ℕ → completedHilbert.E} {x : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hx : BroadEntry c L (fun _ => 1) x)
    (hv : BroadInputs (base c) L R D v) {p : ℝ} (_hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ {I : Set ℝ} {η : ℝ}, MeasurableSet I → L n^(-3/20 : ℝ) ≤ η →
      (∀ e ∈ Iᶜ, η ≤ |e - responseCoherentSquareCenter (toAmp c (toEnergy c (x n)))|) →
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ L n^(-p)*D n ∧
        ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          responseSquareObservable.value m k ∈ I := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_ge ((20/7 : ℝ)*(p+1))
  obtain ⟨C, hC, hMoment⟩ := response_dilated_centered_square_moment (c := c) completedSectors N
  obtain ⟨M, hM, hSize⟩ := hx.input.size (2*N+2)
  let K := (c.hbar^2)⁻¹+C*M
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (4*K^N),
    hSize, hv.1, hv.2 (2*N)] with n hn hAbsorb hSize hInput hTop
  intro I η hI hη hGap
  obtain ⟨hR, hRmax, hNorm⟩ := hInput
  let l := L n
  let f := toAmp c (toEnergy c (x n))
  let E := (completedSectors.fock c.hbar).energy
  let U := pulseLabFrame (base c) completedSectors l (broadFrameLabel c L x n)
  let u : completedHilbert.E := U (v n)
  let Sq := responseSquareObservable.spectral completedSectors
  let z := Sq.P I u
  let a := responseCoherentSquareCenter f
  have hl : 1 ≤ l := hn
  have hl₀ := zero_lt_one.trans_le hl
  have hD := (norm_nonneg _).trans hNorm
  have hf := (amplitude_congr (toAmp_toEnergy c (x n))).mpr (hx.input.valid n)
  have hWeight (m : ℕ) : weightAmp (labelWeight m) f =ᵐ[volume] weightAmp (labelWeight m) (x n) :=
    (toAmp_toEnergy c (x n)).mono
      (fun k hk => congrArg (fun g => (labelWeight m k : ℂ) • g) hk)
  have hWA (m : ℕ) := (amplitude_congr (hWeight m)).mpr (hx.input.weighted n m)
  obtain ⟨hSquare, hLinear, hLinearNorm⟩ := direct_square_weight (2*N) hf (hWA (2*N+2))
  have hW : normAmp (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel f)) ≤ M := by
    refine hLinearNorm.trans ?_
    rw [normAmp_congr (hWeight (2*N+2))]
    simpa only [abs_one,mul_one] using hSize
  have hGraphs (q : ℝ) (hq : q ∈ Icc (0 : ℝ) (2*(N : ℝ))) :
      E.graphBound q (v n) ((4*D n)*(R n)^q) := by
    have hG := softBall_intermediate E (completedSectors.energyScale c.quantum).nonnegative hR
      ((hNorm.trans (le_mul_of_one_le_left hD (by norm_num))) : ‖v n‖ ≤ 2*D n)
      hTop hq.1 (show q ≤ ((2*N : ℕ) : ℝ) by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hq.2)
    convert hG using 1
    ring
  obtain ⟨w, hw, hwn⟩ := hMoment hl₀ hR hf hSquare (hWA 3) hLinear
    (mul_nonneg (by norm_num) hD) hGraphs
  have hR' : R n ≤ l^(1/2 : ℝ) :=
    hRmax.trans (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))
  have hR₂ : (R n)^2 ≤ l := calc
    _ ≤ (l^(1/2 : ℝ))^2 := pow_le_pow_left₀ (zero_le_one.trans hR) hR' 2
    _ = l := by rw [← Real.rpow_mul_natCast hl₀.le]; norm_num
  have hRhalf : (R n)^(1/2 : ℝ) ≤ l^(1/4 : ℝ) := calc
    _ ≤ (l^(1/2 : ℝ))^(1/2 : ℝ) := Real.rpow_le_rpow (zero_le_one.trans hR) hR' (by norm_num)
    _ = _ := by rw [← Real.rpow_mul hl₀.le]; norm_num
  have hDiag : ((l^2)⁻¹ * (c.hbar^2)⁻¹) * (R n)^2 ≤ (c.hbar^2)⁻¹*l^(-1/2 : ℝ) := calc
    _ ≤ ((l^2)⁻¹ * (c.hbar^2)⁻¹) * l :=
      mul_le_mul_of_nonneg_left hR₂ (by positivity)
    _ = (c.hbar^2)⁻¹*l^(-(1 : ℝ)) := by
      rw [Real.rpow_neg_one]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hl (by norm_num)) (by positivity)
  have hLin : (l⁻¹*C*normAmp (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel f))) *
      (R n)^(1/2 : ℝ) ≤ (C*M)*l^(-1/2 : ℝ) := calc
    _ ≤ (l⁻¹*C*M)*l^(1/4 : ℝ) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hW (by positivity)) hRhalf
      · exact Real.rpow_nonneg (zero_le_one.trans hR) _
      · positivity
    _ = (C*M)*l^(-3/4 : ℝ) := by
      rw [← Real.rpow_neg_one]
      calc
        _ = (C*M)*(l^(-(1 : ℝ))*l^(1/4 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hl₀]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hl (by norm_num)) (mul_nonneg hC.le hM)
  have hSum := (add_le_add hDiag hLin).trans_eq (by rw [← add_mul] :
    (c.hbar^2)⁻¹*l^(-1/2 : ℝ) + (C*M)*l^(-1/2 : ℝ) = K*l^(-1/2 : ℝ))
  have hW₀ : 0 ≤ normAmp (weightAmp (labelWeight (2*N)) (responseSquareLinearLabel f)) :=
    Real.sqrt_nonneg _
  have hwBound : ‖w‖ ≤ (4*D n)*(K*l^(-1/2 : ℝ))^N :=
    hwn.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hSum N) (by positivity))
  have hη₀ := (Real.rpow_pos_of_pos hl₀ _).trans_le hη
  have hηInv : η⁻¹ ≤ l^(3/20 : ℝ) := calc
    _ ≤ (l^(-3/20 : ℝ))⁻¹ := (inv_le_inv₀ hη₀ (Real.rpow_pos_of_pos hl₀ _)).2 hη
    _ = _ := by rw [show (-3/20 : ℝ) = -(3/20 : ℝ) by norm_num, Real.rpow_neg hl₀.le, inv_inv]
  have hTail : ‖u-z‖ ≤ l^(-p)*D n := by
    have hSplit : u - z = Sq.P Iᶜ u := by
      change u - Sq.P I u = _
      rw [sub_eq_iff_eq_add, add_comm]
      exact (outer_projection_compl Sq hI u).symm
    rw [hSplit]
    have hw' : Graph (responseSquareMoment completedSectors a N) u w := hw
    calc
      _ ≤ (η^N)⁻¹ * ‖w‖ :=
        softSquare_event_gap_bound completedSectors hη₀ hI.compl hGap N hw'
      _ ≤ (l^(3/20 : ℝ))^N * ((4*D n)*(K*l^(-1/2 : ℝ))^N) := by
        rw [← inv_pow]
        exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hη₀.le) hηInv N)
          hwBound (norm_nonneg _) (by positivity)
      _ = (4*K^N)*l^((-7/20 : ℝ)*(N : ℝ))*D n := by
        rw [mul_pow]
        calc
          _ = (4*K^N)*(l^(3/20 : ℝ)*l^(-1/2 : ℝ))^N*D n := by rw [mul_pow]; ring
          _ = _ := by
            rw [← Real.rpow_add hl₀, ← Real.rpow_mul_natCast hl₀.le]
            norm_num
      _ ≤ l*l^((-7/20 : ℝ)*(N : ℝ))*D n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAbsorb (by positivity)) hD
      _ = l^(1+(-7/20 : ℝ)*(N : ℝ))*D n := by
        nth_rw 1 [← Real.rpow_one l]
        rw [← Real.rpow_add hl₀]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hl (by linarith only [hN])) hD
  refine ⟨z, hTail, fun m => ?_⟩
  filter_upwards [responseSquareObservable.spectral_event completedSectors I hI m u] with k hk hNZ
  by_contra hOutside
  apply hNZ
  change completedSectors.wave m (Sq.P I u) k = 0
  exact hk.trans (ite_eq_right hOutside)

/-- The complement of the lower tail gives strict lower square support. -/
private theorem orbit_lower_square {c : Constants} {L R D : ℕ → ℝ}
    {v : ℕ → completedHilbert.E} {x : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hx : BroadEntry c L (fun _ => 1) x)
    (hv : BroadInputs (base c) L R D v) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ {J : ℝ}, L n^(-3/20 : ℝ) ≤ J →
      2*J ≤ responseCoherentSquareCenter (toAmp c (toEnergy c (x n))) →
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ L n^(-p)*D n ∧
        ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          J < responseSquareObservable.value m k := by
  filter_upwards [orbit_square_event hL hx hv hp, hL.eventually_ge_atTop 0] with n hCut hl
  intro J hJ hCenter
  refine hCut measurableSet_Ioi hJ ?_
  intro e he
  have he' : e ≤ J := le_of_not_gt he
  have hJ₀ := (Real.rpow_nonneg hl (-3/20 : ℝ)).trans hJ
  rw [abs_of_nonpos (by linarith only [he', hCenter, hJ₀])]
  linarith only [he', hCenter]

/-- A large frequency norm gives a rapid approximation supported strictly
above any fixed multiple of the inverse-stage square threshold. -/
private theorem orbit_frequency_lower {c : Constants} {W : Windows} {L : ℕ → ℝ} {x : ℕ → Amp}
    (hx : BroadEntry c L (fun _ => 1) x) (hL : Tendsto L atTop atTop)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (h : ∀ K > (0 : ℝ), ∀ᶠ n in atTop,
      K * (W.stage (L n^5) : ℝ)^(-α) < normAmp (weightAmp (fun k => ‖k‖) (x n))^2)
    {K : ℝ} (hK : 0 < K)
    {R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} (hv : BroadInputs (base c) L R D v)
    {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ L n^(-p)*D n ∧
        ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          K*(W.stage (L n^5):ℝ)^(-α) < ∑ i, frequency c (k i)^2 := by
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hLengthSq : 0 < c.length^2 := sq_pos_of_pos hLength
  let B : ℝ := 1 + K/c.length^2
  have hB : 1 ≤ B := le_add_of_nonneg_right (div_nonneg hK.le hLengthSq.le)
  have hB₀ := zero_lt_one.trans_le hB
  have hPow : Tendsto (fun n => L n^5) atTop atTop :=
    (tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)).comp hL
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), (W.unbounded.comp hPow).eventually_gt_atTop 0,
    opening_radius_slow W zero_lt_one hL (3/40) (by norm_num),
    h (2*B) (mul_pos (by norm_num) hB₀), orbit_lower_square hL hx hv hp]
    with n hL₁ hStage hSlow hLarge hCut
  have hL₀ := zero_lt_one.trans_le hL₁
  let t : ℝ := W.stage (L n^5)
  let J := B*t^(-α)
  have ht : 0 < t := by
    change 0 < W.stage (L n^5) at hStage
    change 0 < (W.stage (L n^5) : ℝ)
    exact_mod_cast hStage
  have hStageBound : t ≤ L n^(3/20 : ℝ) := by
    have hRadius := opening_radius_pos W zero_lt_one (L n)
    rw [abs_of_pos (inv_pos.mpr hRadius), zero_add] at hSlow
    calc
      t ≤ 1 + t := le_add_of_nonneg_left zero_le_one
      _ = ((openingRadius W 1 (L n))⁻¹)^2 := by
        change 1 + t = ((1 / Real.sqrt (1 + t))⁻¹)^2
        rw [one_div, inv_inv, Real.sq_sqrt (by positivity)]
      _ ≤ (L n^(3/40 : ℝ))^2 := pow_le_pow_left₀ (inv_nonneg.mpr hRadius.le) hSlow 2
      _ = _ := by rw [← Real.rpow_mul_natCast hL₀.le]; norm_num
  have hPower : 0 ≤ t^(-α) := Real.rpow_nonneg ht.le _
  have hFloor : L n^(-3/20 : ℝ) ≤ J := calc
    _ = (L n^(3/20 : ℝ))^(-(1 : ℝ)) := by
      rw [← Real.rpow_mul hL₀.le]
      norm_num
    _ ≤ (L n^(3/20 : ℝ))^(-α) :=
      Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow hL₁ (by norm_num)) (neg_le_neg hα₁)
    _ ≤ t^(-α) := Real.rpow_le_rpow_of_nonpos ht hStageBound (neg_nonpos.mpr hα₀.le)
    _ ≤ _ := le_mul_of_one_le_left hPower hB
  have hCentre : 2*J ≤ responseCoherentSquareCenter (toAmp c (toEnergy c (x n))) := by
    rw [broad_frequency_center (broad_frequency_valid (hx.input.valid n) (hx.input.weighted n 1)).1]
    simpa only [J, mul_assoc] using hLarge.le
  obtain ⟨z, hz, hSupport⟩ := hCut hFloor hCentre
  have hCoeff : c.length^2 * B = c.length^2 + K := by
    dsimp only [B]
    rw [mul_add, mul_one, ← mul_div_assoc, mul_comm (c.length^2) K,
      mul_div_cancel_right₀ _ hLengthSq.ne']
  refine ⟨z, hz, ?_⟩
  intro m
  filter_upwards [hSupport m] with k hSupport hNonzero
  calc
    K*t^(-α) ≤ (c.length^2+K)*t^(-α) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hLengthSq.le) hPower
    _ = c.length^2 * J := by rw [← hCoeff, mul_assoc]
    _ < c.length^2 * responseSquareObservable.value m k := mul_lt_mul_of_pos_left (hSupport hNonzero) hLengthSq
    _ = ∑ i, frequency c (k i)^2 := by
      simp only [frequency, mul_pow, responseSquareObservable, Finset.mul_sum]

/-- A large frequency norm gives rapid approximation with strict square support
above the inverse-stage threshold at exponent 23/32. -/
theorem orbit_lower_band {c : Constants} {W : Windows} {L : ℕ → ℝ} {x : ℕ → Amp}
    (h : BroadFrequencyLarge W L x) (hL : Tendsto L atTop atTop)
    (hx : BroadEntry c L (fun _ => 1) x) {K : ℝ} (hK : 0 < K)
    {R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} (hv : BroadInputs (base c) L R D v)
    {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ L n^(-p)*D n ∧
        ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          K*(W.stage (L n^5):ℝ)^(-(23/32):ℝ) < ∑ i, frequency c (k i)^2 :=
  orbit_frequency_lower hx hL (by norm_num : (0 : ℝ) < 23/32) (by norm_num) h hK hv hp

end QG.Scalar.Dynamics.Einstein
