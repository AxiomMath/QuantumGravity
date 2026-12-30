import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealProductPulse
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourPath

/-! Signed old-colour bounds on the literal moving inner-pulse letters. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private idealProduct_cis_norm from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealProduct
open private innerPulseComoving innerPulseComoving_apply from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealProductPulse
open private ordered_signed_interval from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledOrbit

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} {x : Realized c}

/-- The two opening and closing blocks use the same signed colour order. -/
def innerPulseColourSlot : ℕ → Option (Fin 2 × ℝ)
  | 0 | 6 => some (1, -1)
  | 1 | 7 => some (0, -1)
  | 3 | 9 => some (0, 1)
  | 4 | 10 => some (1, 1)
  | _ => none

private theorem innerPulseColour_time {j : ℕ} (hj : j < 11) {i : Fin 2} {t : ℝ}
    (h : innerPulseColourSlot j = some (i,t)) : |t| = 1 := by
  interval_cases j <;> simp [innerPulseColourSlot] at h
  all_goals
    rcases h with ⟨_, rfl⟩
    norm_num

private theorem innerPulseColour_inverse (V : Fin 2 → ℝ → Unitary x.H x.H)
    (K : Fin 2 → Spectrum x.H)
    (hV : ∀ i s u, V i s u = (K i).bounded (wave ((-1/c.hbar)*s)) u) (i : Fin 2) :
    (V i 1).symm = V i (-1) := by
  ext u
  apply (V i 1).injective
  rw [LinearIsometryEquiv.apply_symm_apply, hV, hV,
    boundedMul _ (waveBB _) (waveBB _), ← waveAdd]
  simp only [mul_neg, mul_one, add_neg_cancel, waveZero, boundedOne]

private theorem innerPulseColour_letter (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (V : Fin 2 → ℝ → Unitary x.H x.H) (hInv : ∀ i, (V i 1).symm = V i (-1))
    (T : ℝ) (f : Amp) (L b : ℝ) {j : ℕ} (hj : j < 11) {i : Fin 2} {t : ℝ}
    (h : innerPulseColourSlot j = some (i,t)) :
    innerPulseLetter x A S B V T f L b j = innerPulseComoving x L (V i t) := by
  interval_cases j <;> simp [innerPulseColourSlot] at h
  all_goals
    rcases h with ⟨rfl, rfl⟩
    simp only [innerPulseLetter, hInv]

private theorem innerPulseColour_endpoint (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) (U : ℝ → Unitary x.H x.H)
    (hZero : ∀ v, U 0 v = v) {t : ℝ} {X : ℝ → Amp} {θ : ℝ → ℝ}
    (labels : ℕ → Amp) (angle : ℕ → ℝ) (j : ℕ) (u : x.H.E)
    (ha : Amplitude (labels j)) (hb : Amplitude (labels (j+1)))
    (hIn : X 0 = dilate L (labels j)) (hOut : X t = dilate L (labels (j+1)))
    (hθ : θ 0 = 0) (hAngle : angle j = -θ t) :
    let v := S.scaling L u
    let F := fun s => cis (θ s) • S.displacement (X s) (U s v)
    ‖idealMovingLetter S (fun _ => innerPulseComoving x L (U t)) labels angle j u -
        innerPulseComoving x L (U t) u‖ = ‖F t - U t (F 0)‖ := by
  intro v F
  have hScale (w : x.H.E) : x.F.scaling L w = S.scaling L w := by rw [hF]; rfl
  have hInvScale (w : x.H.E) : (x.F.scaling L).symm w = (S.scaling L).symm w := by
    rw [hF]; rfl
  rw [idealMovingLetter, hAngle, ← (S.displacement (labels (j+1))).norm_map, map_sub,
    LinearIsometryEquiv.apply_symm_apply, ← (S.scaling L).norm_map, map_sub, map_smul,
    innerPulseComoving_apply, innerPulseComoving_apply, hScale, hScale, hInvScale, hInvScale,
    LinearIsometryEquiv.apply_symm_apply, S.scaling_displacement hL ha,
    S.scaling_displacement hL hb, LinearIsometryEquiv.apply_symm_apply, ← hIn, ← hOut]
  simp only [F, v, hθ, hZero, show cis 0 = 1 by simp [cis], one_smul]
  let a := U t (S.displacement (X 0) (S.scaling L u))
  let b := S.displacement (X t) (U t (S.scaling L u))
  change ‖cis (-θ t) • a - b‖ = ‖cis (θ t) • b - a‖
  have hPhase : cis (θ t) * cis (-θ t) = 1 := by
    simp only [cis, ← Complex.exp_add, Complex.ofReal_neg, mul_neg, add_neg_cancel, Complex.exp_zero]
  calc
    _ = ‖cis (θ t) • (cis (-θ t) • a - b)‖ := by rw [norm_smul, idealProduct_cis_norm, one_mul]
    _ = _ := by rw [smul_sub, smul_smul, hPhase, one_smul, norm_sub_rev]

/-- On each of the eight actual signed colour slots, pay the quadratic
and the cut/extreme-shell errors on orders one and three of the original
incident graph prices. The time-one inverse uses the same colour spectrum. -/
theorem innerPulseColour_prices (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (V : Fin 2 → ℝ → Unitary x.H x.H)
    (K : Fin 2 → Spectrum x.H)
    (hV : ∀ i s u, V i s u = (K i).bounded (wave ((-1/c.hbar)*s)) u)
    (T : ℝ) (f : Amp) {L : ℝ} (hL : 1 ≤ L) (b : ℝ)
    (labels : ℕ → Amp) (angle : ℕ → ℝ) {j : ℕ} (hj : j < 11)
    {i : Fin 2} {t : ℝ} (hSlot : innerPulseColourSlot j = some (i,t))
    {X X' : ℝ → Amp} {θ scalar : ℝ → ℝ}
    (ha : Amplitude (labels j)) (hb : Amplitude (labels (j+1)))
    (hIn : X 0 = dilate L (labels j)) (hOut : X t = dilate L (labels (j+1)))
    (hθ : θ 0 = 0) (hAngle : angle j = -θ t)
    (hX : ∀ s, Amplitude (X s))
    (hXw : ∀ s, Amplitude (weightAmp (labelWeight 1) (X s)))
    (hVel : ∀ s ∈ uIcc 0 t, Amplitude (X' s) ∧ Amplitude (weightAmp (labelWeight 1) (X' s)))
    (hXd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r => ampLp (X r)) (ampLp (X' s)) s)
    (hXwd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r => ampLp (weightAmp (labelWeight 1) (X r)))
      (ampLp (weightAmp (labelWeight 1) (X' s))) s)
    (hAction : ∀ s ∈ uIcc 0 t, HasDerivAt θ
      ((-1/c.hbar) * scalar s - (pairAmp (X s) (X' s)).im) s)
    {G C R D : ℝ} (hG : 0 ≤ G) (hC : 0 ≤ C)
    (hFlow : ∀ m : ℕ, m ≤ 3 → RareReturnOrderedPowerFlow (S.fock (L*c.hbar)).energy (V i) m C)
    {u y₀ : x.H.E} (hBase : Graph (K i).operator (S.scaling L u) y₀)
    (hIncident : ∀ m : ℕ, m ≤ 3 → x.F.energy.graphBound m u (R ^ m * D))
    (hTranslated : ∀ s ∈ uIcc 0 t,
      IdealColourTranslatedGraph S (K i) (L*c.hbar) (-1/c.hbar) (X s) (X' s)
        (V i s (S.scaling L u)) (V i s y₀) (scalar s) (G * |b|)
        (G * L ^ (-(2 : ℝ)) * (C * (R^3 * D)))) :
    ‖idealMovingLetter S (innerPulseLetter x A S B V T f L b) labels angle j u -
      innerPulseLetter x A S B V T f L 0 j u‖ ≤
        (C * G) * (|b| * R + L ^ (-(2 : ℝ)) * R ^ 3) * D := by
  have hL₀ := zero_lt_one.trans_le hL
  have hTime := innerPulseColour_time hj hSlot
  have hκ : -1 / c.hbar ≠ 0 := div_ne_zero (by norm_num) c.quantum.ne'
  have hZero (v : x.H.E) : V i 0 v = v := by
    rw [hV, mul_zero, waveZero, boundedOne]
  have hLab (m : ℕ) (hm : m ≤ 3) (s : ℝ) (hs : s ∈ uIcc 0 t) :
      (S.fock (L*c.hbar)).energy.graphBound m (V i s (S.scaling L u)) (C * (R ^ m * D)) := by
    obtain ⟨z, hz, hn⟩ := hIncident m hm
    rw [hF] at hz
    have hScaled : Graph ((S.fock (L*c.hbar)).energy.power m) (S.scaling L u) (S.scaling L z) :=
      (rareReturn_ordered_scaledGraph S c hL₀ m _ _).mpr
        (by simpa only [LinearIsometryEquiv.symm_apply_apply] using hz)
    obtain ⟨w, hw, hN⟩ := hFlow m hm s (ordered_signed_interval hTime.le hs) hScaled
    rw [LinearIsometryEquiv.norm_map] at hN
    exact ⟨w, hw, hN.trans (mul_le_mul_of_nonneg_left hn hC)⟩
  have h := idealColour_reference_bound S (mul_pos hL₀ c.quantum) hκ (hV i) hBase t
    hX hXw hVel hXd hXwd hAction (mul_nonneg hG (abs_nonneg _))
    (by simpa only [Nat.cast_one] using hLab 1 (by norm_num))
    hTranslated
  have hLetter (β : ℝ) := innerPulseColour_letter A S B V (innerPulseColour_inverse V K hV)
    T f L β hj hSlot
  have hMoving : idealMovingLetter S (innerPulseLetter x A S B V T f L b) labels angle j u =
      idealMovingLetter S (fun _ => innerPulseComoving x L (V i t)) labels angle j u := by
    simp only [idealMovingLetter, hLetter]
  rw [hMoving, hLetter 0, innerPulseColour_endpoint S hF hL₀ (V i) hZero
    labels angle j u ha hb hIn hOut hθ hAngle]
  exact h.trans_eq (by rw [hTime, mul_one, pow_one]; ring)

end QG.Scalar.Dynamics.Radiation
