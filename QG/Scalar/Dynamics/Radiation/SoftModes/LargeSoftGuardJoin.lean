import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSquare
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
import QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
import QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
import QG.Scalar.Integration.Experiments.RegisteredSquareCap
import QG.Scalar.Scattering.LowerClock.LowerClockGate

/-! The square and total-energy restrictions act on one common displaced column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical.RadialDelay Fields QG.Spectral
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private response_square_enclosure from QG.Scalar.Fields.Probes.Moments.ResponseWeakPlacement

variable {c : Constants} {x : Realized c}

/-- The logarithmic stage restriction puts each fixed positive numerator
above the admissible polynomial floor for the variable square estimate. -/
theorem softGuard_stage_lower (W : Windows) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, L^(-3/20 : ℝ) ≤ δ / (1+(W.stage (L^5) : ℝ)) := by
  have hPow : Tendsto (fun L : ℝ => L^5) atTop atTop :=
    tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)
  let C := 2 + Real.log 2
  filter_upwards [eventually_ge_atTop (1 : ℝ), hPow.eventually W.slow,
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3/20)).bound
      (show 0 < δ/10 by positivity),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/20)).eventually_ge_atTop (2*C/δ)]
    with L hL hStage hLog hAbsorb
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hPow₀ : 0 < L^5 := by positivity
  have hp : 0 < L^(3/20 : ℝ) := by positivity
  have hLogL : Real.log L ≤ δ/10 * L^(3/20 : ℝ) := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, abs_of_pos hp] using hLog)
  have hLogBound : Real.log (1+L^5) ≤ Real.log 2 + 5 * Real.log L := by
    have h := Real.log_le_log (by positivity : 0 < 1+L^5)
      (show 1+L^5 ≤ 2*L^5 by linarith [one_le_pow₀ (n := 5) hL])
    rwa [Real.log_mul (by norm_num) hPow₀.ne', Real.log_pow, Nat.cast_ofNat] at h
  have hC : 2*C ≤ L^(3/20 : ℝ)*δ := (div_le_iff₀ hδ).mp hAbsorb
  have hDen : 1+(W.stage (L^5) : ℝ) ≤ δ*L^(3/20 : ℝ) := by
    dsimp only [C] at hC
    linarith only [hStage, hLogBound, hLogL, hC]
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ ≤ L^(-3/20 : ℝ)*(δ*L^(3/20 : ℝ)) :=
      mul_le_mul_of_nonneg_left hDen (by positivity)
    _ = δ := by
      rw [show L^(-3/20 : ℝ)*(δ*L^(3/20 : ℝ)) =
        δ*(L^(-3/20 : ℝ)*L^(3/20 : ℝ)) by ring, ← Real.rpow_add hL₀]
      norm_num

private theorem softGuard_energy_square (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {I : Set ℝ} (hI : MeasurableSet I) (J : ℝ) (v : x.H.E) :
    x.F.energy.P I ((responseSquareObservable.spectral S).P (Iio J) v) =
      (responseSquareObservable.spectral S).P (Iio J) (x.F.energy.P I v) := by
  let Q := (responseSquareObservable.spectral S).P (Iio J)
  apply S.ext
  intro n
  have heQ := energy_wave x hI n (Q v)
  have he := energy_wave x hI n v
  rw [hF] at heQ he
  filter_upwards [heQ, he, responseSquareObservable.spectral_event S _ (measurableSet_Iio (a := J)) n v,
    responseSquareObservable.spectral_event S _ (measurableSet_Iio (a := J)) n (x.F.energy.P I v)]
    with k hLeft hE hQ hRight
  change S.wave n (x.F.energy.P I (Q v)) k = S.wave n (Q (x.F.energy.P I v)) k
  rw [hF] at hRight ⊢
  change S.wave n ((S.fock c.hbar).energy.P I (Q v)) k =
    (if (freeTotal c.hbar k).1 ∈ I then S.wave n (Q v) k else 0) at hLeft
  change S.wave n ((S.fock c.hbar).energy.P I v) k =
    (if (freeTotal c.hbar k).1 ∈ I then S.wave n v k else 0) at hE
  change S.wave n (Q ((S.fock c.hbar).energy.P I v)) k = _ at hRight
  change S.wave n (Q v) k = _ at hQ
  rw [hLeft, hRight, hE, hQ]
  by_cases hOne : (freeTotal c.hbar k).1 ∈ I <;>
    by_cases hTwo : responseSquareObservable.value n k ∈ Iio J <;> simp [hOne, hTwo]

private theorem softGuard_square_leg (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (J : ℝ) {h : ℝ} {a : x.H.E} (ha : RareReturnLegCap x h a) :
    RareReturnLegCap x h ((responseSquareObservable.spectral S).P (Iio J) a) := by
  unfold RareReturnLegCap at ha ⊢
  rw [hF] at ha ⊢
  intro n
  filter_upwards [ha n, responseSquareObservable.spectral_event S _ (measurableSet_Iio (a := J)) n a]
    with k hk hs hLeg
  change S.wave n ((responseSquareObservable.spectral S).P (Iio J) a) k = 0
  rw [hs, show S.wave n a k = 0 from hk hLeg, ite_self]

/-- The commuting square and upper-energy cuts preserve the lower-energy
projection and the one-leg restriction of the approximating column.
The price uses both discarded tails of the original column. -/
theorem softGuard_jointProjection (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {J D d h : ℝ} (hJ : 0 ≤ J) {z a : x.H.E} {K : ℝ} (hError : ‖z-a‖ ≤ K)
    (hLower : x.F.energy.P (Ici d) a = a) (hLeg : RareReturnLegCap x h a) :
    let Q := (responseSquareObservable.spectral S).P (Iio J)
    let E := x.F.energy
    let u := E.P (Iic D) (Q a)
    Q u = u ∧ E.P (Iic D) u = u ∧ E.P (Ici d) u = u ∧ E.P (Icc d D) u = u ∧
      QG.Scalar.Integration.SquareCap x (Real.sqrt (J*c.length^2)) u ∧ RareReturnLegCap x h u ∧
      ‖u‖ ≤ ‖a‖ ∧ ‖z-u‖ ≤ K + ‖responseSquareCut S J z‖ + ‖E.P (Ioi D) z‖ := by
  intro Q E u
  let P := E.P (Iic D)
  have hQ (w : x.H.E) : Q (Q w) = Q w := by
    change (Q * Q) w = Q w
    dsimp only [Q]
    rw [← (responseSquareObservable.spectral S).inter _ _ measurableSet_Iio measurableSet_Iio, inter_self]
  have hUpper : P u = u := by
    change (P * P) (Q a) = P (Q a)
    dsimp only [P]
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hSquare : Q u = u := by
    change Q (P (Q a)) = P (Q a)
    rw [← softGuard_energy_square S hF measurableSet_Iic J (Q a)]
    change P (Q (Q a)) = P (Q a)
    rw [hQ]
  have hLower' : E.P (Ici d) u = u := by
    have hComm : E.P (Ici d) (P (Q a)) = P (E.P (Ici d) (Q a)) := by
      change (E.P (Ici d) * E.P (Iic D)) (Q a) = (E.P (Iic D) * E.P (Ici d)) (Q a)
      rw [← E.inter _ _ measurableSet_Ici measurableSet_Iic,
        ← E.inter _ _ measurableSet_Iic measurableSet_Ici, inter_comm]
    change E.P (Ici d) (P (Q a)) = P (Q a)
    rw [hComm, softGuard_energy_square S hF measurableSet_Ici J a, hLower]
  have hInterval : E.P (Icc d D) u = u := by
    rw [← show Ici d ∩ Iic D = Icc d D from rfl, E.inter _ _ measurableSet_Ici measurableSet_Iic,
      mul_apply_eq_comp, hUpper, hLower']
  have hCap : QG.Scalar.Integration.SquareCap x (Real.sqrt (J*c.length^2)) u := by
    have hlen : c.length ≠ 0 := (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)).ne'
    have hc := QG.Scalar.Integration.SquareCap.spectral S hF (J := 2*(J*c.length^2)) (by positivity) u
    rw [show 2*(J*c.length^2)/2 = J*c.length^2 by ring,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hlen)] at hc
    change QG.Scalar.Integration.SquareCap x (Real.sqrt (J*c.length^2)) (Q u) at hc
    rwa [hSquare] at hc
  have hLeg' : RareReturnLegCap x h u :=
    (softGuard_square_leg S hF J hLeg).projection measurableSet_Iic
  have hPnorm (w : x.H.E) : ‖P w‖ ≤ ‖w‖ :=
    response_projection_contract (x := x) E measurableSet_Iic w
  have hQnorm (w : x.H.E) : ‖Q w‖ ≤ ‖w‖ :=
    response_projection_contract (x := x) (responseSquareObservable.spectral S) measurableSet_Iio w
  refine ⟨hSquare, hUpper, hLower', hInterval, hCap, hLeg',
    (hPnorm (Q a)).trans (hQnorm a), ?_⟩
  have hDiffE : z-P z = E.P (Ioi D) z := by
    apply sub_eq_iff_eq_add.2
    simpa only [P, compl_Iic, add_comm] using
      (response_projection_complement (x := x) (Iic D) measurableSet_Iic z).symm
  have hDiffS : z-Q z = responseSquareCut S J z := by
    apply sub_eq_iff_eq_add.2
    simpa only [Q, add_comm] using (response_square_enclosure S J z).symm
  have hEq : z-u = E.P (Ioi D) z + P (responseSquareCut S J z) + P (Q (z-a)) := by
    calc
      _ = (z-P z) + (P z-P (Q z)) + (P (Q z)-P (Q a)) := by
        dsimp only [u, P]
        abel
      _ = _ := by
        rw [hDiffE, ← map_sub P z (Q z), hDiffS, ← map_sub P (Q z) (Q a), ← map_sub Q z a]
  rw [hEq]
  calc
    _ ≤ ‖E.P (Ioi D) z‖ + ‖P (responseSquareCut S J z)‖ + ‖P (Q (z-a))‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ ‖E.P (Ioi D) z‖ + ‖responseSquareCut S J z‖ + K :=
      add_le_add (add_le_add_right (hPnorm _) _) ((hPnorm _).trans ((hQnorm _).trans hError))
    _ = _ := by ring

/-- At the stage-dependent square threshold the original displaced column
has rapid square leakage. The total-energy tail is taken on that same
column and can be supplied independently. -/
theorem softGuard_stageProjection (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (W : Windows) {δ : ℝ} (hδ : 0 < δ) (A : ℕ → ℝ → ℝ)
    (hA : ∀ m, subpower atTop id (A m) 0) (j : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      let B := δ/(1+(W.stage (L^5) : ℝ))
      let J := B/c.length^2
      ∀ {f : Amp}, Amplitude f → responseCoherentSquareCenter f ≤ J/2 →
      (∀ m : ℕ, Amplitude (weightAmp (softConcentrationWeight c m) f) ∧
        normAmp (weightAmp (softConcentrationWeight c m) f) ≤ A m L) →
      ∀ {v : x.H.E}, boundedEnergy x (L^(91/100 : ℝ)) v →
      let z := S.scaling L (S.displacement (L • f) v)
      ∀ {a : x.H.E} {d h K : ℝ}, ‖z-a‖ ≤ K → ‖a‖ ≤ ‖v‖ →
      x.F.energy.P (Ici d) a = a → RareReturnLegCap x h a →
      let Q := (responseSquareObservable.spectral S).P (Iio J)
      let E := x.F.energy
      let D := c.mass*L^3
      let u := E.P (Iic D) (Q a)
      Q u = u ∧ E.P (Iic D) u = u ∧ E.P (Ici d) u = u ∧ E.P (Icc d D) u = u ∧
        QG.Scalar.Integration.SquareCap x (Real.sqrt B) u ∧ RareReturnLegCap x h u ∧
        ‖u‖ ≤ ‖v‖ ∧ ‖z-u‖ ≤ K + L^(-(j : ℝ))*‖v‖ + ‖E.P (Ioi D) z‖ := by
  have hlen : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hPhysical : 0 < δ/c.length^2 := by positivity
  filter_upwards [softGuard_stage_lower W hPhysical, softSquare_rapidTail_variable (c := c) S A hA j]
    with L hStage hTail
  intro B J f hf hCentre hw v hv z a d h K hError ha hLower hLeg Q E D u
  have hJ : L^(-3/20 : ℝ) ≤ J := by
    dsimp only [J, B]
    simpa only [div_div, mul_comm] using hStage
  have hJ₀ : 0 ≤ J := by dsimp only [J, B]; positivity
  obtain ⟨hq, hup, hlo, hI, hCap, hLeg', hUn, hDist⟩ :=
    softGuard_jointProjection S hF (J := J) (D := D) hJ₀ hError hLower hLeg
  have hSquareTail : ‖responseSquareCut S J z‖ ≤ L^(-(j : ℝ))*‖v‖ :=
    hTail hJ hf hCentre hw (by simpa only [boundedEnergy, hF] using hv)
  have hUnits : J*c.length^2 = B := by dsimp only [J]; exact div_mul_cancel₀ _ (pow_ne_zero _ hlen.ne')
  rw [hUnits] at hCap
  exact ⟨hq, hup, hlo, hI, hCap, hLeg', hUn.trans ha,
    hDist.trans (add_le_add_left (add_le_add_right hSquareTail _) _)⟩

end QG.Scalar.Dynamics.Radiation
