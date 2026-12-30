import QG.Scalar.Fields.Newton.Cubic.NewtonConfigOpening
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs

/-! Uniform power graphs for the installed opening on compact label sets. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Integration
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private selectedCutCenter_eq_add_drift from QG.Scalar.Integration.Calibration.SelectedCutCenterWeights
open private scaleCost_pow_eventually_le from QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption
open private charge_energy_nonnegative from QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs
open private weighted_amplitude_norm_continuous from QG.Boson.LabelBounds

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem compact_weighted_bound (c : Constants) (D : Set Label)
    (hD : IsCompact D) (m : ℕ) :
    ∃ N ≥ (0 : ℝ), ∀ z ∈ D, normAmp (weightAmp (labelWeight m) (amplitude c.hbar z)) ≤ N := by
  obtain ⟨N, hN⟩ := hD.bddAbove_image (weighted_amplitude_norm_continuous m c.quantum).continuousOn
  refine ⟨max 0 N, le_max_left _ _, ?_⟩
  intro z hz
  exact (hN (Set.mem_image_of_mem _ hz)).trans (le_max_right _ _)

private theorem newtonOpening_compact_center {c : Constants} (A : Shear c)
    (D : Set Label) (hD : IsCompact D) (m : ℕ) :
    ∃ H ≥ (0 : ℝ), ∀ {L : ℝ} (hL : 0 < L) (z : Label), z ∈ D →
      let F := responseLargeKickCenterLabel A hL (amplitude c.hbar z)
      Amplitude (weightAmp (labelWeight m) F) ∧ normAmp (weightAmp (labelWeight m) F) ≤ H := by
  obtain ⟨P, hP, hPnorm⟩ := compact_weighted_bound c D hD m
  obtain ⟨Q, hQ, hQnorm⟩ := compact_weighted_bound c D hD (m+2)
  obtain ⟨C, hC, hPrice⟩ := RegisteredQuiet.shear_label_price A m
  obtain ⟨K, hK, hDrift⟩ := RegisteredQuiet.selectedCutDrift_comoving_weighted A m hC hPrice
  refine ⟨P + K * Q^2, by positivity, ?_⟩
  intro L hL z hz F
  let f := amplitude c.hbar z
  let drift := L⁻¹ • dilate L⁻¹ (configuration ((A.form (shift (dilate L (L • f)))).drift (-1/c.hbar)))
  have hf := amplitude_valid c.quantum z
  have hw (j : ℕ) := weighted_amplitude_valid j c.quantum z
  obtain ⟨hd, hdN⟩ := hDrift hL hf (hw (m+2))
  change Amplitude (weightAmp (labelWeight m) drift) at hd
  change normAmp (weightAmp (labelWeight m) drift) ≤
    K * normAmp (weightAmp (labelWeight (m+2)) f)^2 at hdN
  have he : f + drift =ᵐ[volume] F := by
    simpa only [selectedCutCenter_eq_add_drift A hL f] using
      selectedCutCenter_ae_responseLargeKickCenter A hL f
  have hW : weightAmp (labelWeight m) (f+drift) =ᵐ[volume]
      weightAmp (labelWeight m) F := he.mono (fun k hk => by simp only [weightAmp, hk])
  have hAdd : Amplitude (weightAmp (labelWeight m) (f+drift)) := by
    rw [weighted_amp_add]
    exact amplitude_add (hw m) hd
  refine ⟨(amplitude_congr hW).mp hAdd, ?_⟩
  rw [← normAmp_congr hW, weighted_amp_add]
  exact (normAmp_add_bound (hw m) hd).trans
    (add_le_add (hPnorm z hz) (hdN.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hQnorm z hz) 2) hK)))

private theorem one_add_div_power_le {L e : ℝ} (hL : 0 < L) (he : 0 ≤ e) (m : ℕ) :
    (1 + L⁻¹ * e)^m ≤ 2^m * (1 + L⁻¹ ^ m * (1 + e)^m) := by
  let y := L⁻¹ * (1 + e)
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hBase : 1 + L⁻¹ * e ≤ 2 * max 1 y := by
    have hi : L⁻¹ * e ≤ y := by
      dsimp [y]
      gcongr
      linarith
    linarith [le_max_left (1 : ℝ) y, hi.trans (le_max_right 1 y)]
  calc
    _ ≤ (2 * max 1 y)^m := pow_le_pow_left₀ (by positivity) hBase m
    _ = 2^m * (max 1 y)^m := mul_pow _ _ _
    _ ≤ 2^m * (1 + y^m) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total y 1 with h | h
      · rw [max_eq_left h, one_pow]
        exact le_add_of_nonneg_right (pow_nonneg hy _)
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left zero_le_one
    _ = _ := by rw [show y^m = L⁻¹ ^ m * (1+e)^m from mul_pow _ _ _]

private theorem newtonOpening_scaling_power {H : Hilbert} (c : Constants) (S : Sectors H)
    {L : ℝ} (hL : 0 < L) (m : ℕ) {v z : H.E}
    (hz : Graph ((S.fock c.hbar).energy.power m) v z) :
    (S.fock c.hbar).energy.graphBound m (S.scaling L v)
      (2^m * (‖v‖ + L⁻¹ ^ m * ‖z‖)) := by
  let F := S.fock c.hbar
  let U := S.scaling L
  let A := F.charge
  let q (a : Four) := L⁻¹ * a.1
  have hq : Measurable q := by unfold q; fun_prop
  have hMap : ∀ u : H.E, F.energy.law (U u) = (marginal A hq).spectral.law u := by
    intro u
    change (A.law (U u)).map Prod.fst = (A.law u).map q
    have ht := scaled_charge_law c S hL (U u)
    change (A.law (U u)).map (fun a => L • a) = A.law (U.symm (U u)) at ht
    rw [U.symm_apply_apply] at ht
    rw [← ht, Measure.map_map hq (by fun_prop)]
    congr 1
    funext a
    change a.1 = L⁻¹ * (L * a.1)
    rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
  let p : Four → ℂ := powerSymbol m ∘ Prod.fst
  have hp : Measurable p := (powerMeas m).comp measurable_fst
  let b : ℝ := L⁻¹ ^ m
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let g : Four → ℂ := (fun _ => (1 : ℂ)) + (b : ℂ) • p
  have hg : Measurable g := measurable_const.add (hp.const_smul (b : ℂ))
  have hc : Graph (A.mult p) v z := (charge_power F m v z).mp hz
  have hSum : Graph (A.mult g) v (v + (b : ℂ) • z) := by
    simpa only [one_smul] using
      graphAdd measurable_const (hp.const_smul (b : ℂ)) (graphConst A v 1)
        (graphSmul hp hc (b : ℂ))
  obtain ⟨y, hy, hyn⟩ := graphOfDomination ((powerMeas m).comp hq) hg hSum
    (by positivity : 0 ≤ (2 : ℝ)^m)
    ((charge_energy_nonnegative c S v).mono fun a ha => by
      change ‖powerSymbol m (L⁻¹ * a.1)‖ ≤ (2 : ℝ)^m * ‖(1 : ℂ) + (b : ℂ) * powerSymbol m a.1‖
      rw [powerSymbol, powerSymbol, Real.rpow_natCast, Real.rpow_natCast, ← Complex.ofReal_mul,
        ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact one_add_div_power_le hL ha m)
  refine ⟨U y, (transferGraph hMap (powerMeas m) v y).mp
    ((marginalGraph A hq (powerMeas m) v y).mpr hy), ?_⟩
  rw [U.norm_map]
  apply hyn.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_add_le _ _).trans (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hb])

/-- Every fixed physical graph order of the actual opening has its natural
power of length up to an arbitrarily small loss, uniformly on compact labels. -/
theorem newtonOpening_compact_powerGraph {c : Constants} {x : Realized c}
    {factors : Factors x} (hAssigned : Assigned x factors) (hOrders : RegisteredCutOrders x)
    (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (D : Set Label) (hD : IsCompact D) (m : ℕ) :
    ∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ z ∈ D,
      x.D.energy.graphBound m (launch w z L) (L^(m+δ : ℝ)) := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have ho : x.o = S.vac := by
    change x.C.D.S.vacuum = S.vac
    rw [x.Q.vacuum, hx]
    rfl
  have hJ : x.J S.vac = x.o := ho ▸ fieldMap_preserves_vacuum hAssigned
  obtain ⟨N, hN, hNbound⟩ := compact_weighted_bound c D hD (2*(m+2))
  obtain ⟨Q, hQ, hQuadratic⟩ := RegisteredQuiet.quadratic_power A S B hN m
  obtain ⟨H, hH, hCentre⟩ := newtonOpening_compact_center A D hD (m+2)
  obtain ⟨C, hC, hOrdinary⟩ := ordinaryDisplacement_powerPolynomial c.quantum S m
  obtain ⟨M, hM, hForward⟩ := hOrders.forward m (Nat.cast_nonneg m)
  let P := 1 + C*H + c.hbar*H^2
  have hP : 0 < P := by dsimp [P]; positivity [c.quantum]
  let n := 3*m*(2*(m+2))
  let K := (1+M) * (2 : ℝ)^m * (1+P^m*Q)
  have hK : 0 < K := by dsimp [K]; positivity
  intro δ hδ
  have hLog : ∀ᶠ L : ℝ in atTop, RegisteredQuiet.scaleCost L^n ≤ K⁻¹ * L^δ := by
    simpa only [mul_one] using scaleCost_pow_eventually_le one_pos hδ (inv_pos.mpr hK) n
  filter_upwards [eventually_ge_atTop (1 : ℝ), hLog] with L hL hLog
  intro z hz
  have hL₀ := zero_lt_one.trans_le hL
  let f := amplitude c.hbar z
  have hf := amplitude_valid c.quantum z
  have hw (j : ℕ) := weighted_amplitude_valid j c.quantum z
  let F := responseLargeKickCenterLabel A hL₀ f
  let v := (responseLargeKickQuadratic A hL₀ f).action S B (-1/c.hbar) S.vac
  obtain ⟨hFA, ζ, hζ, hFactor⟩ := response_large_first_kick_displaced_center w A S B hx hL₀ hf
  obtain ⟨hFW, hFN⟩ := hCentre hL₀ z hz
  obtain ⟨r, hr, hrN⟩ := hQuadratic hL₀ hf hw (hNbound z hz)
    (relativeEntry_vacuum_joint_graph S c.hbar m)
  change Graph ((S.jointEnergy c.hbar 1).power m) v r at hr
  have hrN' : ‖r‖ ≤ Q * RegisteredQuiet.scaleCost L^n := by
    simpa only [S.vac_norm, mul_one, n] using hrN
  obtain ⟨y, hy, hyN⟩ := (JointOrders.marginals c.quantum (Nat.cast_nonneg m) hr).2
  have hLF : Amplitude (L • F) := line_valid hFA L
  have hLFW : Amplitude (weightAmp (labelWeight (m+2)) (L • F)) := by
    rw [weightAmp_real_smul]
    exact line_valid hFW L
  have hLFN : normAmp (weightAmp (labelWeight (m+2)) (L • F)) ≤ L*H := by
    rw [weightAmp_real_smul, normAmp_real_smul _ hFW, abs_of_nonneg hL₀.le]
    exact mul_le_mul_of_nonneg_left hFN hL₀.le
  let u := S.displacement (L • F) v
  have hu : ‖u‖ = 1 := by simp only [u, v, LinearIsometryEquiv.norm_map, S.vac_norm]
  obtain ⟨t, ht, htN⟩ := hOrdinary hLF hLFW hy
  change Graph ((S.fock c.hbar).energy.power m) u t at ht
  have hBase : 1 + C*(L*H) + c.hbar*(L*H)^2 ≤ P*L^2 := by
    have hL₂ : L ≤ L^2 := le_self_pow₀ hL (by decide)
    calc
      _ = 1 + (C*H)*L + (c.hbar*H^2)*L^2 := by ring
      _ ≤ L^2 + (C*H)*L^2 + (c.hbar*H^2)*L^2 := by
        exact add_le_add (add_le_add (hL.trans hL₂)
          (mul_le_mul_of_nonneg_left hL₂ (mul_nonneg hC.le hH))) le_rfl
      _ = _ := by dsimp [P]; ring
  have htN' : ‖t‖ ≤ P^m * L^(2*m) * (Q * RegisteredQuiet.scaleCost L^n) := by
    calc
      _ ≤ (1 + C*(L*H) + c.hbar*(L*H)^2)^m * ‖y‖ := by
        have hAmpN : 0 ≤ normAmp (weightAmp (labelWeight (m+2)) (L • F)) :=
          Real.sqrt_nonneg _
        have hbar := c.quantum.le
        apply htN.trans
        gcongr
      _ ≤ (P*L^2)^m * (Q * RegisteredQuiet.scaleCost L^n) := by
        exact mul_le_mul (pow_le_pow_left₀ (by positivity [c.quantum]) hBase _)
          (hyN.trans hrN') (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_pow, pow_mul L 2 m]
  obtain ⟨a, ha, haN⟩ := newtonOpening_scaling_power c S hL₀ m ht
  have hInv : L⁻¹ ^ m * L^(2*m) = L^m := by
    rw [show 2*m = m+m by omega, pow_add, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hL₀.ne', one_pow, one_mul]
  have haN' : ‖a‖ ≤ 2^m * ((1 + P^m*Q) * (L^m * RegisteredQuiet.scaleCost L^n)) := by
    have hOne : 1 ≤ L^m * RegisteredQuiet.scaleCost L^n :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL)
        (one_le_pow₀ (RegisteredQuiet.scaleCost_one hL₀))
    rw [hu] at haN
    calc
      _ ≤ 2^m * (1 + L⁻¹ ^ m * (P^m * L^(2*m) * (Q * RegisteredQuiet.scaleCost L^n))) := by
        exact haN.trans (by gcongr)
      _ = 2^m * (1 + (P^m*Q) * (L^m * RegisteredQuiet.scaleCost L^n)) := by
        rw [show L⁻¹ ^ m * (P^m * L^(2*m) * (Q * RegisteredQuiet.scaleCost L^n)) =
          (L⁻¹ ^ m * L^(2*m)) * (P^m*Q) * RegisteredQuiet.scaleCost L^n by ring, hInv]
        ring
      _ ≤ _ := by rw [add_mul, one_mul]; gcongr
  have hLaunch : launch w z L = x.J (ζ • S.scaling L u) := by
    have he := congrArg x.J (hFactor S.vac)
    rw [S.scaling_vac hL₀, hJ, LinearIsometryEquiv.apply_symm_apply] at he
    rw [launch]
    change w.W (L • dilate L f) x.o = _
    rw [show L • dilate L f = dilate L (L • f) from (dilate_smul_amp L L f).symm]
    exact he
  have hCut : Graph (x.F.energy.power m) (ζ • S.scaling L u) (ζ • a) := by
    rw [hF]
    exact graphMem.mpr (((S.fock c.hbar).energy.power m).graph.smul_mem ζ (graphMem.mp ha))
  obtain ⟨s, hs, hsN⟩ := hForward _ _ hCut
  refine ⟨s, hLaunch.symm ▸ hs, ?_⟩
  rw [norm_smul, hζ, one_mul] at hsN
  calc
    _ ≤ M * (2^m * ((1 + P^m*Q) * (L^m * RegisteredQuiet.scaleCost L^n))) :=
      hsN.trans (mul_le_mul_of_nonneg_left haN' hM)
    _ ≤ K * (L^m * RegisteredQuiet.scaleCost L^n) := by
      have hScale := zero_le_one.trans (RegisteredQuiet.scaleCost_one hL₀)
      simp only [K, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ K * (L^m * (K⁻¹ * L^δ)) := by gcongr
    _ = _ := by
      rw [Real.rpow_add hL₀, Real.rpow_natCast]
      calc
        _ = (K*K⁻¹) * (L^m * L^δ) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hK.ne', one_mul]

end QG.Scalar.Fields
