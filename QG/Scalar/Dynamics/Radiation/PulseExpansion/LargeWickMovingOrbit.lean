import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingOrbitCentre
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMoving
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingTail
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledSpectral

/-! Full scaled energy control on the moving clipped orbit. -/

noncomputable section

open Set NormedSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private movingOrbit_pulse_displacement from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingOrbitCentre
open private outgoing_scaling_absorbs_moment from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingTailMoments
open private ordered_signed_interval from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledOrbit
open private pulseWick_clipped_borel pulseWick_multiplierGraph
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickQuadraticComm

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert} {c : Constants}

/-- Dilation transports the comoving graph to the scaled laboratory
calibration in both directions with the applied graph norm unchanged. -/
theorem idealColourFinite_moving_orbit_scaling (S : Sectors H) (c : Constants)
    {L : ℝ} (hL : 0 < L) (p : ℝ) (v : H.E) (B : ℝ) :
    (S.fock (L*c.hbar)).energy.graphBound p (S.scaling L v) B ↔
      (S.fock c.hbar).energy.graphBound p v B := by
  constructor
  · rintro ⟨w, hw, hwN⟩
    have h := (rareReturn_ordered_scaledGraph S c hL p (S.scaling L v) w).mp hw
    exact ⟨(S.scaling L).symm w, by simpa only [LinearIsometryEquiv.symm_apply_apply] using h,
      by simpa only [LinearIsometryEquiv.norm_map] using hwN⟩
  · rintro ⟨w, hw, hwN⟩
    refine ⟨S.scaling L w, (rareReturn_ordered_scaledGraph S c hL p _ _).mpr ?_, ?_⟩
    · simpa only [LinearIsometryEquiv.symm_apply_apply] using hw
    · simpa only [LinearIsometryEquiv.norm_map] using hwN

private theorem movingOrbit_lab_price {x : Realized c} (S : Sectors x.H) (n : ℕ)
    {L R D : ℝ} (hL : 1 ≤ L) (hR : R ≤ L) (hR₀ : 0 ≤ R) {v : x.H.E} (hv : ‖v‖ ≤ D)
    (hTop : (S.fock (L*c.hbar)).energy.graphBound n v (D * R^n)) :
    (S.fock c.hbar).energy.graphBound n v ((2 : ℝ)^(n+1)*D) := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hD : 0 ≤ D := (norm_nonneg v).trans hv
  obtain ⟨w, hw, hwN⟩ := hTop
  have hw' := (rareReturn_ordered_scaledGraph S c hL₀ n v w).mp hw
  obtain ⟨z, hz, hzN⟩ := outgoing_scaling_absorbs_moment (c := c) S hL₀ n hw'
  simp only [LinearIsometryEquiv.apply_symm_apply] at hz
  simp only [LinearIsometryEquiv.norm_map, Real.rpow_natCast] at hzN
  have hR' : (R/L)^n ≤ 1 := by
    apply pow_le_one₀ (div_nonneg hR₀ hL₀.le)
    exact (div_le_one hL₀).mpr hR
  refine ⟨z, hz, hzN.trans ?_⟩
  calc
    _ ≤ (2 : ℝ)^n * (D + L⁻¹^n * (D*R^n)) :=
      mul_le_mul_of_nonneg_left (add_le_add hv (mul_le_mul_of_nonneg_left hwN (by positivity))) (by positivity)
    _ = (2 : ℝ)^n * (D + D*(R/L)^n) := by rw [div_eq_mul_inv, mul_pow]; ring
    _ ≤ (2 : ℝ)^n * (D + D) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (mul_le_of_le_one_right hD hR')) (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- Moving clipped transport and coarse laboratory propagation combine
to preserve the full scaled graph ball, uniformly on either signed interval. -/
theorem idealColourFinite_moving_orbit_graph (x : Realized c) (S : Sectors x.H)
    (m : ℕ) (hm : 1 ≤ m) (A : ℕ → ℝ) {C : ℝ} (hC : 1 ≤ C) :
    ∃ K ≥ (1 : ℝ), ∀ {L R : ℝ}, 1 ≤ L → 1 ≤ R → R ≤ L^(901/1000 : ℝ) →
      ∀ {t : ℝ}, |t| ≤ 1 → ∀ X : IdealColourFinitePath (-1/c.hbar) t,
      (∀ s ∈ uIcc 0 t, ∃ y, PulseCentre c L A y ∧ X.centre s = dilate L (L • toAmp c y)) →
      (∀ s ∈ uIcc 0 t, Amplitude (weightAmp (softConcentrationWeight c 255) (X.centre s))) →
      ∀ {A₀ : Op x.H}, IsSelfAdjoint A₀ → ∀ {U : ℝ → Unitary x.H x.H},
      (∀ s v, U s v = exp ((((-1/c.hbar * s : ℝ) : ℂ) * Complex.I) • A₀) v) →
      RareReturnOrderedPowerFlow (S.fock c.hbar).energy U 253 C →
      RareReturnOrderedPowerFlow (S.fock c.hbar).energy U (2*m : ℕ) C →
      let q : ℕ := 2000*m
      let W := (S.fock c.hbar).energy.bounded
        (wickVertexDyadic_homogeneousCut (q : ℝ) ((L^(-96/1000 : ℝ))^q))
      (∀ s ∈ uIcc 0 t, ∀ v ∈ (idealColourEnergyPower S c).domain,
        ∀ {Y : Spectrum x.H}, Stone Y (fun r => S.displacement (r • X.velocity s)) →
        ∀ {y yw : x.H.E}, Graph Y.operator v y → Graph Y.operator (W v) yw →
        let F := S.displacement (X.centre s)
        ‖W ((-1/c.hbar : ℝ) • F.symm (A₀ (F v)) - y) -
          ((-1/c.hbar : ℝ) • F.symm (A₀ (F (W v))) - yw)‖ ≤ C * ((L⁻¹)^q * ‖v‖ + ‖W v‖)) →
      ∀ {v : x.H.E} {D : ℝ}, ‖v‖ ≤ D →
        (∀ j : ℕ, j ≤ q → (S.fock (L*c.hbar)).energy.graphBound j v (D*R^j)) →
          (S.fock (L*c.hbar)).energy.graphBound (m : ℝ)
            ((S.displacement (X.centre t)).symm (U t (S.displacement (X.centre 0) v)))
            (K*D*R^m) := by
  let E := (S.fock c.hbar).energy
  let N : ℕ := 2*m
  let P₀ := (2 : ℝ)^(N+1)
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  have hP₀ : 1 ≤ P₀ := one_le_pow₀ (by norm_num)
  obtain ⟨K₀, hK₀, hDisp⟩ := movingOrbit_pulse_displacement S c A N
  let Kcoarse := K₀ * (C * (K₀ * P₀))
  let Kclip := 2 * Real.exp (4*C)
  let A' := max Kcoarse Kclip
  have hA' : 1 ≤ A' := by
    have hKcoarse : 1 ≤ Kcoarse :=
      one_le_mul_of_one_le_of_one_le hK₀
        (one_le_mul_of_one_le_of_one_le hC (one_le_mul_of_one_le_of_one_le hK₀ hP₀))
    exact hKcoarse.trans (le_max_left _ _)
  refine ⟨(2 * (2 : ℝ)^m + 1) * A', one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (by positivity)) hA', ?_⟩
  intro L R hL hR hRange t ht X hCentres hWeight A₀ hA₀ U hU hFlow253 hFlowN q W hComm v D hv hIn
  let F (s : ℝ) := S.displacement (X.centre s)
  let u := U t (F 0 v)
  let w := (F t).symm u
  let d := L^(-96/1000 : ℝ)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hRL : R ≤ L := hRange.trans
    ((Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (901/1000 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one L))
  have hD : 0 ≤ D := (norm_nonneg v).trans hv
  have hd : 0 ≤ d := Real.rpow_nonneg hL₀.le _
  have hNq : N ≤ q := by dsimp only [N, q]; omega
  have h253q : 253 ≤ q := by dsimp only [q]; omega
  have hNin : E.graphBound N v (P₀*D) :=
    movingOrbit_lab_price S N hL hRL hR₀ hv (hIn N hNq)
  obtain ⟨z, hz, _⟩ := movingOrbit_lab_price S 253 hL hRL hR₀ hv (hIn 253 h253q)
  have hvDom : v ∈ (idealColourEnergyPower S c).domain := hz.choose
  have hDomain (s : ℝ) (hs : s ∈ uIcc 0 t) (a : x.H.E) (ha : a ∈ (idealColourEnergyPower S c).domain) :
      U s a ∈ (idealColourEnergyPower S c).domain := by
    have hGraph : Graph (E.power 253) a (idealColourEnergyPower S c ⟨a, ha⟩) := ⟨ha, rfl⟩
    obtain ⟨b, hb, _⟩ := hFlow253 s (ordered_signed_interval ht hs) hGraph
    exact hb.choose
  have hWDom (a : x.H.E) (ha : a ∈ (idealColourEnergyPower S c).domain) :
      W a ∈ (idealColourEnergyPower S c).domain :=
    (pulseWick_multiplierGraph S c (pulseWick_clipped_borel q (pow_nonneg hd q)) ⟨a, ha⟩).property
  have hNorm (s : ℝ) : ‖(F s).symm (U s (F 0 v))‖ = ‖v‖ := by
    simp only [LinearIsometryEquiv.norm_map]
  have hCoarse : E.graphBound N w (A'*D) := by
    obtain ⟨y₀, hy₀, hEq₀⟩ := hCentres 0 left_mem_uIcc
    obtain ⟨yt, hyt, hEqt⟩ := hCentres t right_mem_uIcc
    have hv₀ := hv.trans (le_mul_of_one_le_left hD hP₀)
    have hFirst : E.graphBound N (F 0 v) (K₀ * (P₀*D)) := by
      rw [show F 0 = S.displacement (dilate L (L • toAmp c y₀)) by dsimp only [F]; rw [hEq₀]]
      exact (hDisp hL hy₀ hv₀ hNin).1
    obtain ⟨a, ha, haN⟩ := hFirst
    obtain ⟨b, hb, hbN⟩ := hFlowN t (ordered_signed_interval ht right_mem_uIcc) ha
    have hb' := hbN.trans (mul_le_mul_of_nonneg_left haN (zero_le_one.trans hC))
    have hn : ‖u‖ ≤ C * (K₀ * (P₀*D)) := (powerExpansive hE (Nat.cast_nonneg N) hb).trans hb'
    obtain ⟨a', ha', ha'N⟩ := (hDisp hL hyt hn ⟨b, hb, hb'⟩).2
    have hw : Graph (E.power N) w a' := by
      simpa only [w, F, hEqt] using ha'
    refine ⟨a', hw, ha'N.trans ?_⟩
    rw [show K₀ * (C * (K₀ * (P₀*D))) = Kcoarse * D by dsimp only [Kcoarse]; ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hD
  have hClipIn : ‖W v‖ ≤ D*(R/L)^q :=
    idealColourFinite_moving_clip_scaled_input S c q hL₀ hd (hIn q le_rfl)
  have hClipRaw : ‖W w‖ ≤ Real.exp (4*C) * ((L⁻¹)^q * ‖v‖ + ‖W v‖) :=
    idealColourFinite_moving_clipped_bound S c ht X hA₀ hU hDomain hWeight
      W hWDom (pow_nonneg (inv_nonneg.mpr hL₀.le) _) (zero_le_one.trans hC) hComm hvDom
  have hScale : (L⁻¹)^q ≤ (R/L)^q := pow_le_pow_left₀ (by positivity) (by
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_left (inv_nonneg.mpr hL₀.le) hR) _
  have hClip : ‖W w‖ ≤ A'*D*(R/L)^q := by
    calc
      _ ≤ Real.exp (4*C) * ((L⁻¹)^q * D + D*(R/L)^q) :=
        hClipRaw.trans (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity)) hClipIn) (by positivity))
      _ ≤ Real.exp (4*C) * ((R/L)^q * D + D*(R/L)^q) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hScale hD) (le_refl _))
          (by positivity)
      _ = Kclip * D * (R/L)^q := by dsimp only [Kclip]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hD) (by positivity)
  exact idealColourFinite_moving_unclip_scaled_graph S c m hL hR hRange hA' hD
    ((hNorm t).trans_le hv) hCoarse hClip

end QG.Scalar.Dynamics.Radiation
