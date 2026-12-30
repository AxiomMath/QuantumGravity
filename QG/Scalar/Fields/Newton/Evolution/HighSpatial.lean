import QG.Scalar.Fields.Newton.Cubic.NewtonSpatialOpening
import QG.Scalar.Fields.Newton.Cubic.NewtonClippedEntry
import QG.Scalar.Laboratory.Newton.Flow.NewtonOrderedPlateau
import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabels
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadAdditiveStone
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentrationLinear
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel

/-! Uniform high spatial moments from energy-coordinate labels with no
uniform bound on the undifferentiated displacement amplitude. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral
open Scattering.RadialRegistration (base before)
open QG.Scalar.Dynamics.Radiation Boson.Removal
open private flux_component from QG.Scalar.Laboratory.Newton.Flow.NewtonOrderedPlateau
open private window_weight_pair from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private amp_energy_density from QG.Scalar.Fields.Returns.Closing.RareReturnSingleRate
open private softLabel_energy_ae from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private broad_amplitude_of_smooth from QG.Scalar.Dynamics.Radiation.Shares.LargeBroadDensity
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private softLabel_unscaled from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private softConcentration_labels from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentration
open private softConcentration_half_energy from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentrationLinear
open private halfOrder from QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private movingEnergyCore_isGraphCore from QG.Scalar.Fields.Newton.Profiles.NewtonCoordinateGraph
open private movingCorePower_zero bound_power graph_power from QG.Scalar.Integration.Calibration.SelectedReceiverOffScale

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096

private theorem high_spatial_centre (c : Constants) {y : Amp} (hy : Amplitude y) (j : Fin 3) :
    (pairAmp (toAmp c y) (weightAmp (fun k => c.hbar * k j) (toAmp c y))).re =
      flux y j := by
  rw [window_weight_pair, flux_component hy j]
  apply integral_congr_ae
  filter_upwards [softLabel_energy_ae c y, Measure.ae_ne (volume : Measure Space3) 0] with k hk hne
  have hDensity : ScalarModel.sq y k = (c.hbar * ‖k‖) * ScalarModel.sq (toAmp c y) k := by
    calc
      _ = ScalarModel.sq (toEnergy c (toAmp c y)) k := by rw [ScalarModel.sq, ScalarModel.sq, hk]
      _ = _ := amp_energy_density c (toAmp c y) k
  rw [hDensity]
  change c.hbar * k j * ScalarModel.sq (toAmp c y) k =
    (‖k‖⁻¹ • k : Space3) j * ((c.hbar * ‖k‖) * ScalarModel.sq (toAmp c y) k)
  rw [PiLp.smul_apply, smul_eq_mul]
  field_simp [norm_ne_zero_iff.mpr hne]

variable {c : Constants} {σ : Comparison completedHilbert} {pack : Packets (before c σ)}
  {collision : CollisionData} {F : Factors (before c σ)}

private theorem high_spatial_pulse (R₀ : Canonical.RadialProduct.Data pack collision F)
    (m : ℕ) (P : Space3) (w : (base c).H.E) (B : ℝ)
    (hCoord : ∀ j : Fin 3, ∃ z, Graph
      ((base c).F.charge.mult fun p => ((p.2 j - P j : ℝ) : ℂ)^m) w z ∧ ‖z‖ ≤ B) :
    ∃ z, Graph (R₀.upper.fit.flat.mult fun p => (‖p.2-P‖ : ℂ)^m) (R₀.pulse.apply w) z ∧
      ‖z‖ ≤ (3 : ℝ)^m * (3*B) := by
  choose z hz hzN using hCoord
  obtain ⟨t, ht, htN⟩ := newton_spatial_norm (base c).F.charge P m w z hz
  let g (p : Space3) : ℂ := (‖p-P‖ : ℂ)^m
  have hg : Measurable g := by unfold g; fun_prop
  have hPulse := (newton_spatial_transport R₀ hg w t ht).1
  refine ⟨R₀.pulse.apply t, (newton_fitted_spatial_graph R₀.upper.fit hg _ _).mpr hPulse, ?_⟩
  refine (R₀.pulse.apply.norm_map t).le.trans ?_
  calc
    _ ≤ (3 : ℝ)^m * ∑ j, ‖z j‖ := htN
    _ ≤ (3 : ℝ)^m * ∑ _j : Fin 3, B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hzN j) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]

private theorem high_spatial_projection {P : Space3} {w : completedHilbert.E} {a : ℝ}
    (ha : 0 < a) (m : ℕ) (R₀ : Canonical.RadialProduct.Data pack collision F)
    {z : completedHilbert.E}
    (hz : Graph (R₀.upper.fit.flat.mult fun p => (‖p.2 - P‖ : ℂ)^m) w z) :
    ‖R₀.upper.fit.flat.P {p | a < ‖p.2 - P‖} w‖ ≤ (a^m)⁻¹ * ‖z‖ := by
  let E := R₀.upper.fit.flat
  let J : Set Four := {p | a < ‖p.2 - P‖}
  let g (p : Four) : ℂ := (‖p.2 - P‖ : ℂ)^m
  have hJ : MeasurableSet J := measurableSet_lt measurable_const (measurable_snd.sub_const _).norm
  have hg : Measurable g := by unfold g; fun_prop
  have haM : 0 < a^m := pow_pos ha m
  have hDom (p : Four) : ‖ind J p‖ ≤ (a^m)⁻¹ * ‖g p‖ := by
    by_cases hp : p ∈ J
    · dsimp only [g]
      rw [show ind J p = 1 by simp [ind, hp], norm_one, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      exact (inv_mul_cancel₀ haM.ne').ge.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le (show a < ‖p.2-P‖ from hp).le m)
          (inv_nonneg.mpr haM.le))
    · rw [show ind J p = 0 by simp [ind, hp], norm_zero]
      positivity
  obtain ⟨y, hy, hyN⟩ := graphOfDomination (indBB hJ).1 hg hz
    (inv_nonneg.mpr haM.le) (Eventually.of_forall hDom)
  have hProj : Graph (E.mult (ind J)) w (E.P J w) := by
    rw [← boundedInd E hJ]
    exact graphBounded E (indBB hJ) w
  rw [graphUnique hProj hy]
  exact hyN

private theorem high_spatial_cut_of_moments (R₀ : Canonical.RadialProduct.Data pack collision F)
    {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {u : ℕ → (base c).H.E}
    {P : ℕ → Space3} (hL : Tendsto L atTop atTop) (h : BroadInputs (base c) L R D v)
    (moments : ∀ m : ℕ, ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop,
      ∃ z, Graph (R₀.upper.fit.flat.mult fun p => (‖p.2-P n‖ : ℂ)^m) (u n) z ∧
        ‖z‖ ≤ K * D n * (R n)^m) (k : ℕ) :
    ∀ᶠ n in atTop,
      ‖R₀.upper.fit.flat.P {p | (L n)^(9/10:ℝ) < ‖p.2-P n‖} (u n)‖ ≤ (L n^k)⁻¹ * D n := by
  let m := 3*(k+1)
  obtain ⟨K, _, hMoment⟩ := moments m
  filter_upwards [hMoment, h.1, hL.eventually_ge_atTop 1, hL.eventually_ge_atTop K]
    with n moment range hl hKL
  let l := L n
  have hl₀ := zero_lt_one.trans_le hl
  have hD := (norm_nonneg _).trans range.2.2
  obtain ⟨z, hz, hzN⟩ := moment
  have hEdge : 0 < l^(9/10:ℝ) := Real.rpow_pos_of_pos hl₀ _
  have hExponent : 1-(49/100:ℝ)*(m:ℝ) ≤ -(k:ℝ) := by
    dsimp only [m]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  change ‖R₀.upper.fit.flat.P {p | l^(9/10:ℝ) < ‖p.2-P n‖} (u n)‖ ≤ (l^k)⁻¹ * D n
  calc
    _ ≤ ((l^(9/10:ℝ))^m)⁻¹ * ‖z‖ := high_spatial_projection hEdge m R₀ hz
    _ ≤ ((l^(9/10:ℝ))^m)⁻¹ * (K * D n * (R n)^m) :=
      mul_le_mul_of_nonneg_left hzN (by positivity)
    _ ≤ ((l^(9/10:ℝ))^m)⁻¹ * (l * D n * (l^(41/100:ℝ))^m) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_right hKL hD)
        (pow_le_pow_left₀ (zero_le_one.trans range.1) range.2.1 _)
        (pow_nonneg (zero_le_one.trans range.1) _) (mul_nonneg hl₀.le hD)) (by positivity)
    _ = l^(1-(49/100:ℝ)*(m:ℝ)) * D n := by
      rw [← Real.rpow_natCast (l^(9/10:ℝ)) m, ← Real.rpow_natCast (l^(41/100:ℝ)) m,
        ← Real.rpow_mul hl₀.le, ← Real.rpow_mul hl₀.le, ← Real.rpow_neg hl₀.le]
      calc
        _ = (l^(1:ℝ) * l^(-(9/10:ℝ) * (m:ℝ)) * l^((41/100:ℝ)*(m:ℝ))) * D n := by
          rw [Real.rpow_one, neg_mul]
          ring
        _ = _ := by
          rw [← Real.rpow_add hl₀, ← Real.rpow_add hl₀]
          congr 2
          ring
    _ ≤ l^(-(k:ℝ)) * D n :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hl hExponent) hD
    _ = _ := by rw [Real.rpow_neg hl₀.le, Real.rpow_natCast]

private theorem high_coordinate_le_energy (c : Constants) (j : Fin 3) (k : Space3) :
    |c.hbar * k j| ≤ c.hbar * ‖k‖ := by
  rw [abs_mul, abs_of_nonneg c.quantum.le]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le k j)) c.quantum.le

private theorem high_coordinate_removal (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (hf : Amplitude (toAmp c y)) (j : Fin 3) (m : ℕ) :
    let g := Complex.I • weightAmp (fun k => c.hbar * k j) (toAmp c y)
    Amplitude (weightAmp (linearRemovalWeight m) g) ∧
      normAmp (weightAmp (linearRemovalWeight m) g) ≤
        (2 * Real.sqrt c.hbar * 2^(m+2)) * xNorm (m+2) y := by
  intro g
  let ω (k : Space3) := c.hbar * ‖k‖
  let q (k : Space3) : ℝ := unitDirection k j
  let G := Complex.I • weightAmp ω (toAmp c y)
  obtain ⟨hW, hWN⟩ := softLabel_unscaled c hy (m+2)
  obtain ⟨_, _, hG, hGN⟩ := softConcentration_labels c m hf hW
  change Amplitude (weightAmp (linearRemovalWeight m) G) at hG
  have hq : Measurable q := by unfold q unitDirection; fun_prop
  have hQ (k : Space3) : |q k| ≤ 1 :=
    ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ j)).trans (norm_unitDirection_le_one _)
  have hIdentity (k : Space3) : c.hbar * k j = q k * ω k := by
    by_cases hk : k = 0
    · subst k
      simp [ω]
    · dsimp only [q, unitDirection, ω]
      rw [PiLp.smul_apply, smul_eq_mul]
      field_simp [norm_ne_zero_iff.mpr hk]
  have he : weightAmp (linearRemovalWeight m) g = weightAmp q (weightAmp (linearRemovalWeight m) G) := by
    funext k i
    simp only [g, G, weightAmp, Pi.smul_apply, smul_eq_mul, hIdentity, Complex.ofReal_mul]
    ring
  have hOne : weightAmp (fun _ => (1 : ℝ)) (weightAmp (linearRemovalWeight m) G) =
      weightAmp (linearRemovalWeight m) G := by
    funext k
    simp [weightAmp]
  obtain ⟨hQG, hQGN⟩ := weightAmp_budget hG hq (W := fun _ => 1)
    (hOne.symm ▸ hG) zero_le_one (fun k => by simpa only [abs_one, one_mul] using hQ k)
  rw [hOne, one_mul] at hQGN
  rw [he]
  exact ⟨hQG, hQGN.trans (hGN.trans ((mul_le_mul_of_nonneg_left hWN (by positivity)).trans_eq (by ring)))⟩

/-- The removal weight is charged on the differentiated coordinate label.
This supplies a uniform moment from the weighted energy amplitude alone. -/
private theorem high_coordinate_broad (c : Constants) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (j : Fin 3) {l : ℝ}, 1 ≤ l →
      ∀ {y : Amp}, SmoothEnergy y → Amplitude (toAmp c y) →
      ∀ {v e : completedHilbert.E}, Graph ((completedSectors.fock c.hbar).energy.power m) v e →
        let f := toAmp c y
        let w := fun k : Space3 => c.hbar * k j
        let a := (pairAmp f (weightAmp w f)).re
        let A := (sharpAdditiveObservable w (by dsimp only [w]; fun_prop)).spectral completedSectors
        ∃ z, Graph (A.mult fun t => ((t/l-l*a : ℝ) : ℂ)^m)
            (completedSectors.displacement (l • f) v) z ∧
          ‖z‖ ≤ (1+C*xNorm (m+2) y)^m * ‖e‖ := by
  choose C hC half using fun n => softConcentration_half_energy (c := c) completedSectors n
  let P (n : ℕ) := C n * (2 * Real.sqrt c.hbar * 2^(n+2))
  have hP (n : ℕ) : 0 ≤ P n := mul_nonneg (hC n).le (by positivity)
  refine ⟨P m, hP m, ?_⟩
  intro j l hl y hy hf v e he f w a A
  let S := completedSectors
  let E := (S.fock c.hbar).energy
  let U := S.displacement (l • f)
  let d (t : ℝ) : ℂ := (t/l-l*a : ℝ)
  let g := Complex.I • weightAmp w f
  have hd : Measurable d := by unfold d; fun_prop
  have hw : Measurable w := by unfold w; fun_prop
  have hW (k : Space3) : |w k| ≤ 1 * (c.hbar * ‖k‖) := (high_coordinate_le_energy c j k).trans_eq (one_mul _).symm
  have hl₀ := zero_lt_one.trans_le hl
  have hE := (S.energyScale c.quantum).nonnegative
  have hω := broad_additive_free c hf (broad_positive_valid c hy hf 1)
  have hfw := (moving_amplitude_energy_domination hw zero_le_one hW hf hω).1
  have hfw₁ := (broad_additive_weight hw zero_le_one hW hf (show 1+1 ≤ 2 by decide)
    (broad_positive_valid c hy hf 2)).1
  have hg : Amplitude g := amplitude_smul _ hfw
  obtain ⟨X, hX⟩ := ordinaryStone_exists S hg
  have hLinear (N k : ℕ) (hk : k ≤ N) (u : movingEnergyCore E) :
      ∃ z, Graph X.operator u.1 z ∧
        E.graphBound k z ((P N * xNorm (N+2) y) * ‖movingCorePower E (k+1) u‖) := by
    obtain ⟨hLabel, hLabelN⟩ := high_coordinate_removal c hy hf j N
    have hExp : (k : ℝ) + halfOrder ≤ ((k+1 : ℕ) : ℝ) := by
      rw [halfOrder, Nat.cast_succ]
      linarith
    obtain ⟨r, hr, hrN⟩ := powerMono hE hExp (movingCorePower_graph E (k+1) u)
    obtain ⟨z, hz, t, ht, htN⟩ := half N k (Nat.cast_nonneg k) (by exact_mod_cast hk) hg hLabel hX hr
    refine ⟨z, hz, t, ht, htN.trans ?_⟩
    calc
      _ ≤ (C N * ((2 * Real.sqrt c.hbar * 2^(N+2)) * xNorm (N+2) y)) *
          ‖movingCorePower E (k+1) u‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hLabelN (hC N).le) hrN
          (norm_nonneg _) (mul_nonneg (hC N).le (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
      _ = _ := by dsimp only [P]; ring
  obtain ⟨B, hB, _⟩ := movingCore_lift X.operator 1 (fun k => P k * xNorm (k+2) y)
    (fun k => hLinear k k le_rfl)
  have hBcost (k : ℕ) (hk : k < m) : movingCoreBound B k (k+1) (P m * xNorm (m+2) y) := by
    intro u
    obtain ⟨z, hz, t, ht, htN⟩ := hLinear m k hk.le u
    have ht' : Graph (E.power k) (B u).1 t := (graphUnique (hB u) hz).symm ▸ ht
    rwa [graphUnique (movingCorePower_graph E k (B u)) ht']
  obtain ⟨G, hG, hGcost⟩ := movingCore_additive S c.quantum hw (κ := 1) zero_le_one hW
  let K := ((l⁻¹ : ℝ) : ℂ) • G + B
  have hOne (u : movingEnergyCore E) : Graph (A.mult d) (U u.1) (U (K u).1) := by
    have hFirst : Graph (E.power 1) u.1 (movingCorePower E 1 u) := by
      simpa only [Nat.cast_one] using movingCorePower_graph E 1 u
    have hExact := broad_additive_action S c hl₀ hw hf hω hfw hfw₁ hX hFirst (hG u) (hB u)
    change Graph (A.mult d) (U u.1) (U (l⁻¹ • (G u).1 + (B u).1)) at hExact
    change Graph (A.mult d) (U u.1) (U (((l⁻¹ : ℝ) : ℂ) • (G u).1 + (B u).1))
    simpa only [Complex.coe_smul] using hExact
  have hStep (k : ℕ) (hk : k < m) : movingCoreBound K k (k+1) (1+P m*xNorm (m+2) y) := by
    have h := movingCoreBound_add
      (movingCoreBound_smul ((l⁻¹ : ℝ) : ℂ) (hGcost k)) (hBcost k hk)
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hl₀.le), mul_one] at h
    exact movingCoreBound_mono (add_le_add (inv_le_one_of_one_le₀ hl) le_rfl) h
  have hBase : 0 ≤ 1+P m*xNorm (m+2) y :=
    add_nonneg zero_le_one (mul_nonneg (hP m) (Real.sqrt_nonneg _))
  apply extendGraphBound (movingEnergyCore_isGraphCore E m)
    (multClosed A (hd.pow_const m)) (unitaryOp U) (pow_nonneg hBase m) ?_ he
  intro u hu e' he'
  let V : movingEnergyCore E := ⟨u, hu⟩
  have hn := bound_power K hBase hStep V
  rw [movingCorePower_zero, graphUnique (movingCorePower_graph E m V) he'] at hn
  refine ⟨U ((K^m) V).1, ?_, by rwa [U.norm_map]⟩
  exact graph_power K U hd hOne m V

/-- The fitted spatial moment on the pulsed laboratory column for the
moving energy-coordinate label. -/
theorem high_spatial_moment_of_labels (R₀ : Canonical.RadialProduct.Data pack collision F)
    {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : QG.Scalar.Dynamics.Einstein.OrbitLabels c L y) (h : BroadInputs (base c) L R D v)
    (m : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop,
      let u := R₀.pulse.apply (pulseLabFrame (base c) completedSectors (L n)
        (L n • toAmp c (y n)) (v n))
      let P := L n • flux (y n)
      ∃ z, Graph (R₀.upper.fit.flat.mult fun p => (‖p.2 - P‖ : ℂ)^m) u z ∧
        ‖z‖ ≤ K * D n * (R n)^m := by
  obtain ⟨C, hC, hCoord⟩ := high_coordinate_broad c m
  obtain ⟨M, hM, hWeight⟩ := hy.bounded
  let K := (1+C*M (m+2))^m
  have hK : 0 ≤ K := pow_nonneg (add_nonneg zero_le_one (mul_nonneg hC (hM _))) m
  refine ⟨3^m * (3*K) * 2, by positivity, ?_⟩
  filter_upwards [hL.eventually_ge_atTop 1, hy.smooth, hWeight, h.2 m]
    with n hl smooth weight incident
  intro u P
  obtain ⟨e, he, heN⟩ := incident
  let a : completedHilbert.E := completedSectors.displacement (L n • toAmp c (y n)) (v n)
  let w : completedHilbert.E := completedSectors.scaling (L n) a
  have hc (j : Fin 3) : ∃ z,
      Graph ((completedSectors.fock c.hbar).charge.mult fun p => ((p.2 j-P j : ℝ) : ℂ)^m) w z ∧
        ‖z‖ ≤ K * ‖e‖ := by
    let g (t : ℝ) : ℂ := ((t-P j : ℝ) : ℂ)^m
    obtain ⟨z, hz, hzN⟩ := hCoord j hl smooth.1 smooth.2
      (show Graph ((completedSectors.fock c.hbar).energy.power m) (v n) e from he)
    have hs := newton_spatial_scaling c completedSectors j (zero_lt_one.trans_le hl)
      (g := g) (by unfold g; fun_prop) a z
    refine ⟨completedSectors.scaling (L n) z, hs ?_, ?_⟩
    · have hP : P j = L n * flux (y n) j := rfl
      dsimp only [g]
      rw [hP, ← high_spatial_centre c (broad_amplitude_of_smooth smooth.1) j]
      exact hz
    · rw [LinearIsometryEquiv.norm_map]
      exact hzN.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (add_nonneg zero_le_one (mul_nonneg hC (Real.sqrt_nonneg _)))
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (weight (m+2)) hC)) m) (norm_nonneg _))
  obtain ⟨t, ht, htN⟩ := high_spatial_pulse R₀ m P w (K * ‖e‖) hc
  refine ⟨t, ht, htN.trans ?_⟩
  rw [← mul_assoc 3 K, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left heN (by positivity)).trans_eq (by ring)

/-- Arbitrary fitted spatial projection precision on the same pulsed
laboratory column and the same moving energy-coordinate label. -/
theorem high_spatial_cut_of_labels (R₀ : Canonical.RadialProduct.Data pack collision F)
    {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : QG.Scalar.Dynamics.Einstein.OrbitLabels c L y) (h : BroadInputs (base c) L R D v)
    (k : ℕ) :
    ∀ᶠ n in atTop,
      let u := R₀.pulse.apply (pulseLabFrame (base c) completedSectors (L n)
        (L n • toAmp c (y n)) (v n))
      let P := L n • flux (y n)
      ‖R₀.upper.fit.flat.P {p | (L n)^(9/10:ℝ) < ‖p.2-P‖} u‖ ≤ (L n^k)⁻¹ * D n :=
  high_spatial_cut_of_moments R₀ hL h (high_spatial_moment_of_labels R₀ hL hy h) k

end QG.Scalar.Fields
