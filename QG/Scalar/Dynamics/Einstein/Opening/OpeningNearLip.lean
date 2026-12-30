import QG.Scalar.Fields.Newton.Cubic.NewtonArcDriftSub
import QG.Scalar.Dynamics.Radiation.Profiles.BroadSymbol
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadChargeContinuous
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadContactZero
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadShellContinuous

/-! Fixed-scale Lipschitz estimates for one retained contact. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_edges)
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private bare_norm_le_weighted weighted_amp_smul normAmp_smul_eq
  from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private newtonChargeWeight_abs_le_cap from QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private dilate_sub_amp from QG.Scalar.Fields.Newton.Cubic.NewtonCubicVelocitySub
open private colourSymbol_sub_norm from QG.Scalar.Fields.Newton.Cubic.NewtonCubicScalar
open private broad_cubic_scalar_zero from QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadContactZero
open private broad_velocity_annular_weight from QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadVelocity

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {N n : ℕ} {D : ℝ}

private def nearPrice (n : ℕ) (f : Amp) : ℝ := normAmp (weightAmp (labelWeight n) f)

private structure NearLabel (n : ℕ) (D : ℝ) where
  val : Amp
  valid : Amplitude val
  weighted : Amplitude (weightAmp (labelWeight n) val)
  bound : nearPrice n val ≤ D

private def NearBound {E : Type*} [NormedAddCommGroup E] (F : NearLabel n D → E) : Prop :=
  ∃ M ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ), (∀ f, ‖F f‖ ≤ M) ∧
    ∀ f g, ‖F f - F g‖ ≤ K * nearPrice n (f.val - g.val)

private theorem NearLabel.bare (f : NearLabel n D) : normAmp f.val ≤ D :=
  (bare_norm_le_weighted f.valid n f.weighted).trans f.bound

private theorem NearLabel.diff (f g : NearLabel n D) : normAmp (f.val - g.val) ≤ nearPrice n (f.val - g.val) :=
  bare_norm_le_weighted (amplitude_sub f.valid g.valid) n
    (by rw [weightAmp_sub]; exact amplitude_sub f.weighted g.weighted)

private theorem NearBound.add {E : Type*} [NormedAddCommGroup E] {F G : NearLabel n D → E}
    (hF : NearBound F) (hG : NearBound G) : NearBound (fun f => F f + G f) := by
  obtain ⟨M, hM, K, hK, hFV, hFD⟩ := hF
  obtain ⟨P, hP, Q, hQ, hGV, hGD⟩ := hG
  refine ⟨M + P, add_nonneg hM hP, K + Q, add_nonneg hK hQ, fun f => ?_, fun f g => ?_⟩
  · exact (norm_add_le _ _).trans (add_le_add (hFV f) (hGV f))
  · rw [add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hFD f g) (hGD f g))

private theorem NearBound.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : NearLabel n D → ℝ} {F : NearLabel n D → E} (ha : NearBound a) (hF : NearBound F) :
    NearBound (fun f => a f • F f) := by
  obtain ⟨M, hM, K, hK, hAV, hAD⟩ := ha
  obtain ⟨P, hP, Q, hQ, hFV, hFD⟩ := hF
  refine ⟨M * P, by positivity, M * Q + K * P, by positivity, fun f => ?_, fun f g => ?_⟩
  · rw [norm_smul]
    exact mul_le_mul (hAV f) (hFV f) (norm_nonneg _) hM
  · rw [show a f • F f - a g • F g = a f • (F f - F g) + (a f - a g) • F g by module]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul]
    calc
      _ ≤ M * (Q * nearPrice n (f.val - g.val)) + (K * nearPrice n (f.val - g.val)) * P :=
        add_le_add (mul_le_mul (hAV f) (hFD f g) (norm_nonneg _) hM)
          (mul_le_mul (hAD f g) (hFV g) (norm_nonneg _) ((norm_nonneg _).trans (hAD f g)))
      _ = _ := by ring

private theorem NearBound.mul {F G : NearLabel n D → ℝ} (hF : NearBound F) (hG : NearBound G) :
    NearBound (fun f => F f * G f) := hF.smul hG

private theorem NearBound.const (x : ℝ) : NearBound (fun _ : NearLabel n D => x) := by
  exact ⟨‖x‖, norm_nonneg _, 0, le_rfl, fun _ => le_rfl, fun _ _ => by simp⟩

private theorem NearBound.comp {F : NearLabel n D → ℝ} (hF : NearBound F) {ψ : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hV : ∀ x, ‖ψ x‖ ≤ M) (hL : ∀ x y, ‖ψ x - ψ y‖ ≤ M * ‖x - y‖) :
    NearBound (fun f => ψ (F f)) := by
  obtain ⟨_, _, K, hK, _, hFD⟩ := hF
  exact ⟨M, hM, M * K, by positivity, fun f => hV (F f), fun f g =>
    ((hL (F f) (F g)).trans (mul_le_mul_of_nonneg_left (hFD f g) hM)).trans_eq (by ring)⟩

private def NearVectorBound (F : NearLabel n D → Amp) : Prop :=
  (∀ f, Amplitude (weightAmp (labelWeight n) (F f))) ∧
    NearBound (fun f => ampLp (weightAmp (labelWeight n) (F f)))

private theorem NearVectorBound.add {F G : NearLabel n D → Amp}
    (hF : NearVectorBound F) (hG : NearVectorBound G) : NearVectorBound (fun f => F f + G f) := by
  refine ⟨fun f => ?_, ?_⟩
  · rw [weighted_amp_add]
    exact amplitude_add (hF.1 f) (hG.1 f)
  · simpa only [weighted_amp_add, fun f => ampLp_add (hF.1 f) (hG.1 f)] using hF.2.add hG.2

private theorem NearVectorBound.smul {a : NearLabel n D → ℝ} {F : NearLabel n D → Amp}
    (ha : NearBound a) (hF : NearVectorBound F) : NearVectorBound (fun f => a f • F f) := by
  refine ⟨fun f => ?_, ?_⟩
  · rw [weightAmp_real_smul]
    exact line_valid (hF.1 f) _
  · have h (f : NearLabel n D) : ampLp (a f • weightAmp (labelWeight n) (F f)) =
        a f • ampLp (weightAmp (labelWeight n) (F f)) := ampLp_smul (a f : ℂ) (hF.1 f)
    simpa only [weightAmp_real_smul, h] using ha.smul hF.2

private theorem near_profile_comp {F : NearLabel n D → ℝ} (hF : NearBound F)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hJet : ∀ k ≤ 2, ∀ x, ‖iteratedDeriv k ψ x‖ ≤ M) :
    NearBound (fun f => ψ (F f)) ∧ NearBound (fun f => deriv ψ (F f)) := by
  have hD : ContDiff ℝ 1 (deriv ψ) := (hψ.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).deriv'
  have hVal (x : ℝ) : ‖ψ x‖ ≤ M := by
    simpa only [iteratedDeriv_zero] using hJet 0 (by decide) x
  have hSlope (x : ℝ) : ‖deriv ψ x‖ ≤ M := by
    simpa only [iteratedDeriv_one] using hJet 1 (by decide) x
  have hSecond (x : ℝ) : ‖deriv (deriv ψ) x‖ ≤ M := by
    have hIter : iteratedDeriv 2 ψ = deriv (deriv ψ) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    simpa only [hIter] using hJet 2 le_rfl x
  refine ⟨hF.comp hM hVal (fun x y => ?_), hF.comp hM hSlope (fun x y => ?_)⟩
  · exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hψ.differentiable (by simp) z) (fun z _ => hSlope z) (mem_univ y) (mem_univ x)
  · exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hD.differentiable_one z) (fun z _ => hSecond z) (mem_univ y) (mem_univ x)

private theorem near_charge_budget (c : Constants) (L B t : ℝ) {f : Amp} (hf : Amplitude f) :
    let u := weightAmp (newtonChargeWeight c L B t) f
    Amplitude u ∧ normAmp u ≤ (L*t)^2 * normAmp f := by
  have hOne : weightAmp (fun _ => 1) f = f := by funext k j; simp [weightAmp]
  have h := weightAmp_budget (W := fun _ => 1) hf (newtonChargeWeight_measurable c L B t)
    (hOne.symm ▸ hf) (sq_nonneg (L*t)) (fun k => by
      simpa only [abs_one, mul_one] using newtonChargeWeight_abs_le_cap c L B t k)
  rw [hOne] at h
  exact h

private theorem near_center (c : Constants) (L B t : ℝ) (hD : 0 ≤ D) :
    NearBound (fun f : NearLabel n D => newtonProfileCentre c L B t f.val) := by
  let q := newtonChargeWeight c L B t
  let M := (L*t)^2
  have hM : 0 ≤ M := sq_nonneg _
  refine ⟨D * (M * D), by positivity, 2 * M * D, by positivity, ?_, ?_⟩
  · intro f
    obtain ⟨hW, hWN⟩ := near_charge_budget c L B t f.valid
    exact (Complex.abs_re_le_norm _).trans ((pair_bound f.valid hW).trans
      (mul_le_mul f.bare (hWN.trans (mul_le_mul_of_nonneg_left f.bare hM)) (Real.sqrt_nonneg _) hD))
  · intro f g
    have hfg := amplitude_sub f.valid g.valid
    obtain ⟨hWf, hNf⟩ := near_charge_budget c L B t f.valid
    obtain ⟨hWg, _⟩ := near_charge_budget c L B t g.valid
    obtain ⟨hWfg, hNfg⟩ := near_charge_budget c L B t hfg
    have hPair : pairAmp f.val (weightAmp q f.val) - pairAmp g.val (weightAmp q g.val) =
        pairAmp (f.val - g.val) (weightAmp q f.val) + pairAmp g.val (weightAmp q (f.val - g.val)) := by
      rw [← ampLp_inner f.valid hWf, ← ampLp_inner g.valid hWg, ← ampLp_inner hfg hWf,
        ← ampLp_inner g.valid hWfg, weightAmp_sub, ampLp_sub f.valid g.valid, ampLp_sub hWf hWg,
        inner_sub_left, inner_sub_right]
      abel
    change ‖(pairAmp f.val (weightAmp q f.val)).re - (pairAmp g.val (weightAmp q g.val)).re‖ ≤ _
    rw [← Complex.sub_re, hPair]
    calc
      _ ≤ ‖pairAmp (f.val - g.val) (weightAmp q f.val) + pairAmp g.val (weightAmp q (f.val - g.val))‖ :=
        Complex.abs_re_le_norm _
      _ ≤ ‖pairAmp (f.val - g.val) (weightAmp q f.val)‖ + ‖pairAmp g.val (weightAmp q (f.val - g.val))‖ :=
        norm_add_le _ _
      _ ≤ nearPrice n (f.val - g.val) * (M * D) + D * (M * nearPrice n (f.val - g.val)) :=
        add_le_add ((pair_bound hfg hWf).trans (mul_le_mul (f.diff g)
          (hNf.trans (mul_le_mul_of_nonneg_left f.bare hM)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          ((pair_bound g.valid hWfg).trans (mul_le_mul g.bare
            (hNfg.trans (mul_le_mul_of_nonneg_left (f.diff g) hM)) (Real.sqrt_nonneg _) hD))
      _ = _ := by ring

private theorem near_charge (c : Constants) (L B t : ℝ) (hD : 0 ≤ D) :
    NearVectorBound (fun f : NearLabel n D => Complex.I • weightAmp (newtonChargeWeight c L B t) f.val) := by
  let q := newtonChargeWeight c L B t
  let U (f : Amp) := Complex.I • weightAmp q f
  let M := (L*t)^2
  have hM : 0 ≤ M := sq_nonneg _
  have hPrice {f : Amp} (hW : Amplitude (weightAmp (labelWeight n) f)) :
      Amplitude (weightAmp (labelWeight n) (U f)) ∧ nearPrice n (U f) ≤ M * nearPrice n f := by
    have hEq : weightAmp (labelWeight n) (U f) = Complex.I • weightAmp q (weightAmp (labelWeight n) f) := by
      rw [show U f = Complex.I • weightAmp q f from rfl, weighted_amp_smul]
      congr 1
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul]
      ring
    obtain ⟨hw, hN⟩ := near_charge_budget c L B t hW
    unfold nearPrice
    rw [hEq, normAmp_smul_eq hw, Complex.norm_I, one_mul]
    exact ⟨amplitude_smul _ hw, hN⟩
  refine ⟨fun f => (hPrice f.weighted).1, M * D, by positivity, M, hM, ?_, ?_⟩
  · intro f
    rw [ampLp_norm (hPrice f.weighted).1]
    exact (hPrice f.weighted).2.trans (mul_le_mul_of_nonneg_left f.bound hM)
  · intro f g
    rw [← ampLp_sub (hPrice f.weighted).1 (hPrice g.weighted).1,
      ampLp_norm (amplitude_sub (hPrice f.weighted).1 (hPrice g.weighted).1), ← weightAmp_sub]
    have hSub : U f.val - U g.val = U (f.val - g.val) := by dsimp only [U]; rw [weightAmp_sub, smul_sub]
    rw [hSub]
    exact (hPrice (by rw [weightAmp_sub]; exact amplitude_sub f.weighted g.weighted)).2

private theorem near_dilate_norm {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) :
    normAmp (dilate L (L • f)) = L * normAmp f := by
  rw [normAmp_dilate hL, normAmp_real_smul L hf, abs_of_pos hL]

private theorem near_shell_scalar (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {L : ℝ} (hL : 1 ≤ L) (i : ℕ) (hD : 0 ≤ D) :
    NearBound (fun f : NearLabel n D => newtonCubicScalar C w i L f.val / L^2) := by
  have hL₀ := zero_lt_one.trans_le hL
  let A := newtonCubicBlock C w i
  let M := 2 * ‖A‖ * L
  let α (f : Amp) := newtonCubicScalar C w i L f / L^2
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨_, _, hBands⟩ := newton_cubic_bands C w
  have hA : IsSelfAdjoint A := (hBands i).2.1
  have hSub {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
      ‖α f - α g‖ ≤ M * (normAmp f + normAmp g)^2 * normAmp (f - g) := by
    have h := colourSymbol_sub_norm completedSectors hA
      (dilate_valid hL₀ (line_valid hf L)) (dilate_valid hL₀ (line_valid hg L))
    change |newtonCubicScalar C w i L f - newtonCubicScalar C w i L g| ≤ _ at h
    rw [← dilate_sub_amp, ← smul_sub, near_dilate_norm hL₀ hf, near_dilate_norm hL₀ hg,
      near_dilate_norm hL₀ (amplitude_sub hf hg)] at h
    dsimp only [α]
    rw [← sub_div, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg L),
      div_le_iff₀ (sq_pos_of_pos hL₀)]
    exact h.trans_eq (by dsimp only [M]; ring)
  refine ⟨M * D^2 * D, by positivity, M * (2*D)^2, by positivity, ?_, ?_⟩
  · intro f
    have h := hSub f.valid zero_amplitude
    rw [show α 0 = 0 by simp [α, broad_cubic_scalar_zero], sub_zero, sub_zero, normAmp_zero, add_zero] at h
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) f.bare 2) hM) f.bare (Real.sqrt_nonneg _) (by positivity))
  · intro f g
    have hSum : normAmp f.val + normAmp g.val ≤ 2*D := by linarith [f.bare, g.bare]
    exact (hSub f.valid g.valid).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hSum 2) hM)
      (f.diff g) (Real.sqrt_nonneg _) (by positivity))

private theorem near_shell_velocity (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {L : ℝ} (hL : 1 ≤ L) (i : ℕ) (hD : 0 ≤ D) :
    NearVectorBound (fun f : NearLabel n D => newtonCubicVelocity C w i hL f.valid) := by
  have hL₀ := zero_lt_one.trans_le hL
  let R := idealColourCutRadius w i
  let u := wickVertexDyadicStageLength (w.J i)
  have hR : 0 < R := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 0 ≤ u := zero_le_one.trans (idealColourCut_stage w i).1
  let A := newtonCubicBlock C w i
  let J := (1+6*L/R)^n*(2+24*u*(R/L))
  let M := J * ((4/c.hbar)*‖A‖) * L^2
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity [c.quantum]
  let X (f : Amp) := dilate L (L • f)
  have hX {f : Amp} (hf : Amplitude f) : Amplitude (X f) := dilate_valid hL₀ (line_valid hf L)
  let v (f : NearLabel n D) := idealColourVelocity completedSectors c A (hX f.valid)
  let V (f : NearLabel n D) := newtonCubicVelocity C w i hL f.valid
  have hv (f : NearLabel n D) : Amplitude (v f) :=
    idealColourVelocity_amplitude completedSectors c A (hX f.valid)
  have hSupport (f : NearLabel n D) : ∀ᵐ k ∂volume, k ∉ idealColourLocalRegion w i → v f k = 0 :=
    (idealColourVelocity_shell_local C (ramp c) (profile c) (profile_edges c).1 (profile_edges c).2
      w completedSectors i (newtonCubicContact C w i) (newton_cubic_contacts C w i) (hX f.valid)).1
  have hWeight (f : NearLabel n D) := broad_velocity_annular_weight w i n hL₀ (hv f) (hSupport f)
  have hValid (f : NearLabel n D) : Amplitude (weightAmp (labelWeight n) (V f)) := (hWeight f).2.1
  refine ⟨hValid, M * D^2, by positivity, M * (2*D), by positivity, ?_, ?_⟩
  · intro f
    rw [ampLp_norm (hValid f)]
    have hN := idealColourVelocity_norm completedSectors c A (hX f.valid)
    change normAmp (v f) ≤ _ at hN
    rw [show X f.val = dilate L (L • f.val) from rfl, near_dilate_norm hL₀ f.valid] at hN
    calc
      _ ≤ J * normAmp (v f) := (hWeight f).2.2
      _ ≤ J * ((4/c.hbar)*‖A‖*(L * normAmp f.val)^2) := mul_le_mul_of_nonneg_left hN hJ
      _ = M * (normAmp f.val)^2 := by dsimp only [M]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) f.bare 2) hM
  · intro f g
    have hSupp : ∀ᵐ k ∂volume, k ∉ idealColourLocalRegion w i → (v f - v g) k = 0 := by
      filter_upwards [hSupport f, hSupport g] with k hf hg hk
      rw [Pi.sub_apply, hf hk, hg hk, sub_zero]
    have hWeightSub := (broad_velocity_annular_weight w i n hL₀ (amplitude_sub (hv f) (hv g)) hSupp).2.2
    have hEq : dilate L⁻¹ (v f - v g) = V f - V g := dilate_sub_amp L⁻¹ (v f) (v g)
    rw [hEq, weightAmp_sub] at hWeightSub
    have hN := idealColourVelocity_sub completedSectors c A
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num : (3:ℝ) ≤ 4) c.quantum.le)
        (norm_nonneg A)) (hX f.valid) (hX g.valid)
    change normAmp (v f - v g) ≤ (4/c.hbar)*‖A‖ * (normAmp (X f.val) + normAmp (X g.val)) *
      normAmp (X f.val - X g.val) at hN
    dsimp only [X] at hN
    rw [← dilate_sub_amp, ← smul_sub, near_dilate_norm hL₀ f.valid, near_dilate_norm hL₀ g.valid,
      near_dilate_norm hL₀ (amplitude_sub f.valid g.valid)] at hN
    have hSum : normAmp f.val + normAmp g.val ≤ 2*D := by linarith [f.bare, g.bare]
    rw [← ampLp_sub (hValid f) (hValid g), ampLp_norm (amplitude_sub (hValid f) (hValid g))]
    calc
      _ ≤ J * normAmp (v f - v g) := hWeightSub
      _ ≤ J * ((4/c.hbar)*‖A‖*(L*normAmp f.val+L*normAmp g.val)*(L*normAmp (f.val-g.val))) :=
        mul_le_mul_of_nonneg_left hN hJ
      _ = M * (normAmp f.val + normAmp g.val) * normAmp (f.val - g.val) := by dsimp only [M]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hSum hM) (f.diff g) (Real.sqrt_nonneg _) (by positivity)

/-- On the order-`n` weighted ball, at fixed dilation, a full near contact
has a Lipschitz bound in that same norm. -/
theorem opening_near_lip (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {δ a D : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hD : 0 < D) (n j : ℕ)
    {L : ℝ} (hL : 1 ≤ L) (i : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
      (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
      (∀ k, Amplitude (weightAmp (labelWeight k) g)) →
      let price (u : Amp) := normAmp (weightAmp (labelWeight n) u)
      price f ≤ D → price g ≤ D →
      price (broadNearDirection C w δ a j hL hf i - broadNearDirection C w δ a j hL hg i) ≤ K * price (f-g) := by
  let R := idealColourCutRadius w i
  let u := w.J i
  let χ := newtonColourLogFactor δ a u
  let ψ := newtonColourAffineFactor δ u
  let x (f : NearLabel n D) := newtonProfileCentre c L (r j) (1/R) f.val
  let z (f : NearLabel n D) := newtonProfileCentre c L (r j) (u^32/R) f.val
  let X (f : NearLabel n D) := Complex.I • weightAmp (newtonChargeWeight c L (r j) (1/R)) f.val
  let Z (f : NearLabel n D) := Complex.I • weightAmp (newtonChargeWeight c L (r j) (u^32/R)) f.val
  let α (f : NearLabel n D) := newtonCubicScalar C w i L f.val / L^2
  let φ (f : NearLabel n D) := χ (x f) * ψ (z f)
  let k (f : NearLabel n D) := (-(2*L)/c.hbar) * (φ f * α f)
  let V (f : NearLabel n D) := newtonCubicVelocity C w i hL f.valid
  have hu : 2 ≤ u := (by norm_num : (2:ℝ) ≤ 3).trans (w.stage i).1
  obtain ⟨M, hM, hJet⟩ := newtonColourFactor_jet_bound hδ ha 2
  have hMu : 0 ≤ M * u^2 := by positivity
  obtain ⟨hχ, hψ⟩ := newtonColourFactor_smooth hδ ha hu
  obtain ⟨hχV, hχD⟩ := near_profile_comp (near_center c L (r j) (1/R) hD.le : NearBound x) hχ hMu
    (fun m hm q => (hJet u hu m hm q).1)
  obtain ⟨hψV, hψD⟩ := near_profile_comp (near_center c L (r j) (u^32/R) hD.le : NearBound z) hψ hMu
    (fun m hm q => (hJet u hu m hm q).2)
  have hφ : NearBound φ := hχV.mul hψV
  have hα : NearBound α := near_shell_scalar C w hL i hD.le
  have hk : NearBound k := (NearBound.const _).mul (hφ.mul hα)
  have hX : NearVectorBound X := near_charge c L (r j) (1/R) hD.le
  have hZ : NearVectorBound Z := near_charge c L (r j) (u^32/R) hD.le
  have hV : NearVectorBound V := near_shell_velocity C w hL i hD.le
  have hP : NearVectorBound (fun f => broadProfileDirection χ ψ (x f) (z f) (X f) (Z f)) :=
    (NearVectorBound.smul (hχV.mul hψD) hZ).add (NearVectorBound.smul (hχD.mul hψV) hX)
  have hSquare : NearBound (fun f => φ f ^ 2) := by simpa only [pow_two] using hφ.mul hφ
  have hNear : NearVectorBound (fun f : NearLabel n D => broadNearDirection C w δ a j hL f.valid i) := by
    have hEq (f : NearLabel n D) : broadNearDirection C w δ a j hL f.valid i =
        k f • broadProfileDirection χ ψ (x f) (z f) (X f) (Z f) + φ f ^ 2 • V f := by
      unfold broadNearDirection newtonCubicDirection
      dsimp only [k, φ, α, χ, ψ, x, z, X, Z, V, R, u]
      congr 2
      ring
    simpa only [← hEq] using (NearVectorBound.smul hk hP).add (NearVectorBound.smul hSquare hV)
  obtain ⟨_, _, K, hK, _, hSub⟩ := hNear.2
  refine ⟨K, hK, ?_⟩
  intro f g hf hg hfW hgW price hfD hgD
  let F : NearLabel n D := ⟨f, hf, hfW n, hfD⟩
  let G : NearLabel n D := ⟨g, hg, hgW n, hgD⟩
  have h := hSub F G
  rw [← ampLp_sub (hNear.1 F) (hNear.1 G), ampLp_norm (amplitude_sub (hNear.1 F) (hNear.1 G)),
    ← weightAmp_sub] at h
  exact h

/-- At fixed dilation, the near scalar is continuous along a path that is
continuous in any one of the weighted label norms. -/
theorem opening_near_scalar_continuous (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) (n j : ℕ) {L : ℝ} (hL : 1 ≤ L) (i : ℕ)
    {T : Set ℝ} {f : ℝ → Amp} (hf : ∀ s, Amplitude (f s))
    (hw : ∀ s, Amplitude (weightAmp (labelWeight n) (f s)))
    (hc : ContinuousOn (fun s => ampLp (weightAmp (labelWeight n) (f s))) T) :
    ContinuousOn (fun s => broadNearScalar C w δ a j L (f s) i) T := by
  have hBare : ContinuousOn (fun s => ampLp (f s)) T := by
    intro t ht
    apply (ampLp_tendsto hf (hf t)).2
    have hW := (ampLp_tendsto hw (hw t)).1 (hc t ht)
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun s => ?_) hW
    rw [← weightAmp_sub]
    exact bare_norm_le_weighted (amplitude_sub (hf s) (hf t)) n
      (by rw [weightAmp_sub]; exact amplitude_sub (hw s) (hw t))
  have hu : (2 : ℝ) ≤ w.J i := (by norm_num : (2:ℝ) ≤ 3).trans (w.stage i).1
  obtain ⟨hχ, hψ⟩ := newtonColourFactor_smooth hδ ha hu
  have hx := (broad_charge_continuous c L (r j) (1/idealColourCutRadius w i) hf hBare).1
  have hz := (broad_charge_continuous c L (r j) ((w.J i)^32/idealColourCutRadius w i) hf hBare).1
  have hScalar := (broad_shell_continuous C w hL i hf hBare).1
  exact (((hχ.continuous.comp_continuousOn hx).mul (hψ.continuous.comp_continuousOn hz)).pow 2).mul
    (hScalar.div_const (L^2))

end QG.Scalar.Dynamics.Einstein
