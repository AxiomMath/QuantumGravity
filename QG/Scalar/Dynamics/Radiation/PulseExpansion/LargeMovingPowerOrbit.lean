import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingOrbit
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerCentre
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerTail

/-! Full scaled energy control on the moving clipped orbit. -/

noncomputable section

open Set NormedSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private movingOrbit_lab_weight movingOrbit_lab_energy
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingOrbitCentre
open private movingOrbit_lab_price from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingOrbit
open private ordered_signed_interval from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledOrbit
open private pulseWick_clipped_borel pulseWick_multiplierGraph
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickQuadraticComm

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert} {c : Constants}

private theorem movingPowerOrbit_displacement (S : Sectors H) (c : Constants)
    (M : ℕ → ℝ) (N : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {δ : ℝ} {y : Amp}, MovingPowerCentre c L M δ y →
      ∀ {v : H.E} {B : ℝ}, ‖v‖ ≤ B → (S.fock c.hbar).energy.graphBound N v (B*L^N) →
        let D := S.displacement (dilate L (L • toAmp c y))
        (S.fock c.hbar).energy.graphBound N (D v) (K*B*L^N) ∧
        (S.fock c.hbar).energy.graphBound N (D.symm v) (K*B*L^N) := by
  let n := N+2
  let R := 1 + (M 0)^2 + ((2 : ℝ)^n * |M n|)^2
  have hR : 1 ≤ R := by dsimp only [R]; linarith [sq_nonneg (M 0), sq_nonneg ((2:ℝ)^n*|M n|)]
  obtain ⟨K, hK, hBall⟩ := softBall_displacement (c := c) S N
  refine ⟨K*R^N, one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hR), ?_⟩
  intro L hL δ y hy v B hv hTop D
  have hL₀ := zero_lt_one.trans_le hL
  let g := dilate L (L • toAmp c y)
  let A (i : ℕ) := L*(M i)^2
  have hA (i : ℕ) : 0 ≤ A i := by dsimp only [A]; positivity
  have hy' : PulseCentre c L A y := ⟨hy.smooth, hy.amplitude, fun i =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Geometry.xNorm_nonneg i y) (hy.bound i) 2) hL₀.le⟩
  have hg := dilate_valid hL₀ (line_valid hy.amplitude L)
  have hLR : L ≤ R*L := le_mul_of_one_le_left hL₀.le hR
  have hEnergy : 1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re ≤ R*L := by
    have h := movingOrbit_lab_energy c A hL hy'
    rw [abs_of_nonneg (hA 0)] at h
    dsimp only [A] at h
    calc
      _ ≤ L + L*(M 0)^2 := add_le_add hL h
      _ = (1+(M 0)^2)*L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) hL₀.le
  obtain ⟨hgW,hgN⟩ := movingOrbit_lab_weight c A n hL hy'
  have hWeight : normAmp (weightAmp (softConcentrationWeight c n) g) ≤ Real.sqrt (R*L) := by
    apply hgN.trans
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), abs_of_nonneg (hA n)]
    dsimp only [A]
    calc
      _ = (((2:ℝ)^n*|M n|)^2)*L := by rw [mul_pow, sq_abs]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hL₀.le
  obtain ⟨z,hz,hzN⟩ := hTop
  have hB := (norm_nonneg _).trans hv
  have hTop' : (S.fock c.hbar).energy.graphBound N v (B*(R*L)^N) :=
    ⟨z,hz,hzN.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀.le hLR N) hB)⟩
  have hOut := hBall (hL.trans hLR) hg hEnergy hgW hWeight hv hTop'
  rw [show K*R^N*B*L^N = K*B*(R*L)^N by rw [mul_pow]; ring]
  exact hOut

/-- Moving clipped transport and coarse laboratory propagation combine
to preserve the full scaled graph ball, uniformly on either signed interval. -/
theorem idealColourFinite_moving_orbit_power_graph (x : Realized c) (S : Sectors x.H)
    (m : ℕ) (hm : 1 ≤ m) (A : ℕ → ℝ) (δ : ℝ) {C : ℝ} (hC : 1 ≤ C) :
    ∃ K ≥ (1 : ℝ), ∀ {L R : ℝ}, 1 ≤ L → 1 ≤ R → R ≤ L^(901/1000 : ℝ) →
      ∀ {t : ℝ}, |t| ≤ 1 → ∀ X : IdealColourFinitePath (-1/c.hbar) t,
      (∀ s ∈ uIcc 0 t, ∃ y, MovingPowerCentre c L A δ y ∧ X.centre s = dilate L (L • toAmp c y)) →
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
  obtain ⟨K₀, hK₀, hDisp⟩ := movingPowerOrbit_displacement S c A N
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
  have hCoarse : E.graphBound N w (A'*D*L^(4*m)) := by
    obtain ⟨y₀, hy₀, hEq₀⟩ := hCentres 0 left_mem_uIcc
    obtain ⟨yt, hyt, hEqt⟩ := hCentres t right_mem_uIcc
    have hv₀ := hv.trans (le_mul_of_one_le_left hD hP₀)
    obtain ⟨z₀,hz₀,hz₀N⟩ := hNin
    have hFirst : E.graphBound N (F 0 v) (K₀*(P₀*D)*L^N) := by
      rw [show F 0 = S.displacement (dilate L (L • toAmp c y₀)) by dsimp only [F]; rw [hEq₀]]
      exact (hDisp hL hy₀ hv₀ ⟨z₀,hz₀,hz₀N.trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))⟩).1
    obtain ⟨a, ha, haN⟩ := hFirst
    obtain ⟨b, hb, hbN⟩ := hFlowN t (ordered_signed_interval ht right_mem_uIcc) ha
    have hb' := hbN.trans (mul_le_mul_of_nonneg_left haN (zero_le_one.trans hC))
    have hn : ‖u‖ ≤ C*(K₀*(P₀*D)) := by
      simp only [u, LinearIsometryEquiv.norm_map]
      calc
        _ ≤ P₀*D := hv₀
        _ ≤ K₀*(P₀*D) := le_mul_of_one_le_left (by positivity) hK₀
        _ ≤ _ := le_mul_of_one_le_left (by positivity) hC
    have hb'' : ‖b‖ ≤ (C*(K₀*(P₀*D)))*L^N := hb'.trans_eq (by ring)
    obtain ⟨a', ha', ha'N⟩ := (hDisp hL hyt hn ⟨b, hb, hb''⟩).2
    have hw : Graph (E.power N) w a' := by
      simpa only [w, F, hEqt] using ha'
    refine ⟨a', hw, ha'N.trans ?_⟩
    rw [show K₀*(C*(K₀*(P₀*D))) = Kcoarse*D by dsimp only [Kcoarse]; ring]
    have hCost : L^N ≤ L^(4*m) := pow_le_pow_right₀ hL (by dsimp only [N]; omega)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hD) hCost
      (by positivity) (mul_nonneg (zero_le_one.trans hA') hD)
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
  exact idealColourFinite_moving_unclip_scaled_power_graph S c m hL hR hRange hA' hD
    ((hNorm t).trans_le hv) hCoarse hClip

end QG.Scalar.Dynamics.Radiation
