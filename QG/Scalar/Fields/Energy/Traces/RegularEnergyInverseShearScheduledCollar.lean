import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedActionOverlap
import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearCoordinateCollar
import QG.Scalar.Fields.Energy.Traces.RegularEnergyPlacedInfraredSlope

/-! One priced inverse-shear numerator on the scheduled compact collar. -/

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace Nat

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
  NativeAperture NativeCoefficientPlacedCover NativeAntiWickCoherent NativeMeshInputSymbol
open ScalarModel.BH (Schedule units)
open private taperedPhaseRate taperedPhaseRate_nonneg
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearCoordinatePrice
open private regularEnergyInverseShear_recentered_action
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearScheduledNumerator
open private compactScale_pos compactScale_inv compactScale_sqrt_four
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh
open private scheduledTube_deriv_price_on_smaller_ball
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeADMBounds

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4

/-- A common reduced action and its numerator prices on the closed projected
collar follow from physical recentered coverage. The admissible discrepancy
and phase derivative price are independent of the mesh and its dimension. -/
theorem regularEnergyInverseShear_scheduled_collar_on_compact_scales
    {J : ℝ}
    {shape : Bool → ScalarModel.BH.Shape} {gap : Bool → ℝ}
    {geo : ∀ i, ScalarModel.BH.Geometry (shape i) (gap i)}
    (A : ∀ i, Continuation (geo i) J)
    {K : Bool → Set ℝ} (hK : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nonempty)
    {Lmax : ℝ} (hLmax : 1 ≤ Lmax) (k : ℕ) :
    ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j)
      {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi), ∃ F : Amp → ℝ,
      let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
      let y (L : ℝ) (x : Space3) (q : Coeff S) :=
        DS.translate x (dilatedEnergy L⁻¹ (prepare (amplitude S q)))
      let G (q : Coeff S) := F (amplitude S q) - regularEnergyNativeFree S (amplitude S q)
      (∀ i (t : K i) (L : ℝ) (x : Space3), L⁻¹ ∈ Icc Lmax⁻¹ Lmax →
        ∀ p, xNorm 6 (y L x p - (A i).y t) < ε →
          ∀ᶠ q in 𝓝 p, F (amplitude S q) = Energy.action units (prepare (amplitude S q)) 0
            (dilatedSolve L
              (fun w => shiftAuxFields x ((A i).solve t (DS.translate x w)))
              (prepare (amplitude S q)))) ∧
      (1 ≤ k →
        ∀ (_hMesh : ∀ u, Amplitude u → S.project u = nativeRadialPhysicalProject s j u)
          (i : Bool) (t : K i) (L : ℝ) (x a : Space3), L⁻¹ ∈ Icc Lmax⁻¹ Lmax →
          ∀ {z v : Amp}, Amplitude z → Amplitude v →
          ∀ {ρ : ℝ}, ρ ≤ 1 → 4 * ρ < lo → (∀ ξ : Space3, ρ < ‖ξ‖ → v ξ = 0) →
          let q (τ : ℝ) := S.project (DS.translate x (z + τ • v))
          let e := toEnergy units (weightedAmp (q 0) fun ξ => S.taper ‖ξ‖)
          xNorm 6 (DS.translate a (dilatedEnergy L⁻¹ (prepare (q 0))) - (A i).y t) < ε →
          |deriv (fun τ => F (q τ) - regularEnergyNativeFree S (q τ)) 0| ≤
            (Lmax * (Real.sqrt Lmax * Lmax ^ (6 : ℕ)) * (Real.sqrt 17)^6 * C + 2 * normAmp e) *
              (Real.sqrt (units.hbar * (4 * ρ)) * normAmp v)) ∧
      (∀ i (t : K i) (L : ℝ) (x : Space3), L⁻¹ ∈ Icc Lmax⁻¹ Lmax →
        ∀ p, xNorm 6 (y L x p - (A i).y t) < ε →
          |G p| ≤ Lmax * C +
            normAmp (toEnergy units (weightedAmp (amplitude S p) fun ξ => S.taper ‖ξ‖)) ^ 2) ∧
      ∀ {U : Set (MeshSpace S.modes)}, IsCompact U →
      ∀ {a R : ℝ}, 0 ≤ a → (∀ w ∈ U, ‖w‖ ≤ R) →
      let active := {w ∈ U | S.edge < probePower S.probe (amplitude S (projectCoefficients S w))}
      let V := closure (projectCoefficients S '' active)
      let Q := R + (4 * a) * (S.modes.d : ℝ)
      let B := regularEnergyInverseShearCoordinatePrice S D 6 Q Lmax
      (∀ p ∈ cthickening (4 * a) V, ∃ (i : Bool) (t : K i) (L : ℝ) (x : Space3),
        L⁻¹ ∈ Icc Lmax⁻¹ Lmax ∧ xNorm 6 (y L x p - (A i).y t) < ε) →
      let I := thickening (4 * a) V
      let price (n : ℕ) := Lmax * ((n ! : ℝ) * C * B ^ n) +
        (if n ≤ 2 then (2 : ℝ) ^ n else 0) *
          (units.hbar * s.band j) * (S.modes.d : ℝ) ^ 2 * max 1 Q ^ 2
      ContDiffOn ℝ k G I ∧
      (∀ p ∈ cthickening (4 * a) V, ∀ n ≤ k, ‖iteratedFDeriv ℝ n G p‖ ≤ price n) ∧
      ∀ {b d H : ℝ}, 0 < a → 0 < b → 0 < d → 0 ≤ H →
      ∀ (M : ℕ → ℝ), (∀ n, 0 ≤ M n) →
      (∀ p ∈ I, d ≤ aperture S p) →
      (∀ n, 1 ≤ n → n ≤ k → ∀ p ∈ I, ‖iteratedFDeriv ℝ n (aperture S) p‖ ≤ H ^ n) →
      (∀ n ≤ k, ∀ p ∈ I, ‖iteratedFDeriv ℝ n (regularHeatNativeMultiplier S) p‖ ≤ M n) →
      let E := regularEnergyNativeFree S
      let quotient := regularEnergyLocalQuotient S.probe S.cutoff F E
      ∃ Z : MeshSpace S.modes → ℝ, ContDiff ℝ k Z ∧ HasCompactSupport Z ∧
        (∀ n ≤ k, ∀ w, ‖iteratedFDeriv ℝ n Z w‖ ≤ regularHeatScheduled_profilePrice S
          (regularHeatScheduled_meshOrderPrice S.modes.d a) (regularHeatScheduled_meshOrderPrice S.modes.d b)
          M (regularHeatScheduledQuotientPrice d H price) n) ∧
        (∀ w ∈ U, Z w = quotient (amplitude S (projectCoefficients S w))) ∧
        (∀ w, probePower S.probe (amplitude S (projectCoefficients S w)) ≤ S.edge → Z w = 0) ∧
        (∀ z : Amp, (∀ x : Space3,
          S.edge < probePower S.probe (S.project (DS.translate x z)) →
          label S.modes (DS.translate x z) ∈ U) →
          E z + (∫ x : Space3, regularEnergyProbePower S.probe (DS.translate x z) ^ 2 *
            Z (label S.modes (DS.translate x z))) =
            regularNativeEnergySymbol S.probe E quotient S.project z) ∧
        (∀ w ∈ cthickening b U, projectCoefficients S w ∈ cthickening a V →
          Z w = quotient (amplitude S (projectCoefficients S w))) := by
  classical
  obtain ⟨e, he, hGlue⟩ := regularEnergyInverseShear_glue_scheduled_actions_on_compact_scales A hK hLmax
  choose d hd H hH hSelected using fun (i : Bool) (t : K i) =>
    regularEnergySelectedAction_phase (k := k) (A i) t
  choose r hr hrD C hC hPrice using fun (i : Bool) (t : K i) =>
    scheduledTube_deriv_price_on_smaller_ball (hd i t) (hH i t)
  let radius (i : Bool) (t : K i) := min e (r i t)
  choose δ hδ anchors hCover using fun i =>
    continuation_compact_selected_charts (A i) (hK i) (hKn i) (radius i)
      (fun t => lt_min he (hr i t))
  let E := min e (min (δ false) (δ true))
  let M := ∑ i : Bool, ∑ t ∈ anchors i, C i t
  have hE : 0 < E := lt_min he (lt_min (hδ false) (hδ true))
  have hM : 0 ≤ M := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun t _ => hC i t))
  refine ⟨E, hE, M, hM, ?_⟩
  intro s j S lo hi D
  let Chart := (Σ i, K i) × {L : ℝ // L⁻¹ ∈ Icc Lmax⁻¹ Lmax} × Space3
  let ref (c : Chart) := c.1.1
  let date (c : Chart) : K (ref c) := c.1.2
  let scale (c : Chart) : ℝ := c.2.1
  let shift (c : Chart) : Space3 := c.2.2
  obtain ⟨F, hF⟩ := hGlue S D ref date scale shift (fun c => c.2.1.property)
    (U := univ) isOpen_univ
  refine ⟨F, ?_⟩
  intro prepare y G
  have hMatch (i : Bool) (t : K i) (L : ℝ) (x : Space3)
      (hL : L⁻¹ ∈ Icc Lmax⁻¹ Lmax) (p : Coeff S)
      (hp : xNorm 6 (y L x p - (A i).y t) < e) :
      ∀ᶠ q in 𝓝 p, F (amplitude S q) = Energy.action units (prepare (amplitude S q)) 0
        (dilatedSolve L (fun w => shiftAuxFields x ((A i).solve t (DS.translate x w)))
          (prepare (amplitude S q))) :=
    hF (⟨⟨i, t⟩, ⟨L, hL⟩, x⟩ : Chart) p (mem_univ _) hp
  refine ⟨fun i t L x hL p hp => hMatch i t L x hL p (hp.trans_le (min_le_left _ _)), ?_, ?_, ?_⟩
  · intro hk hMesh i t L x a hL z v hz hv ρ hρ₁ hρ hLow q energy hNear
    let p (u : ℝ) := projectCoefficients S (label S.modes (DS.translate x (z + u • v)))
    obtain ⟨hy, _⟩ := regularEnergyAnnularInverse_coeff_coordinates_of_pos S D (compactScale_pos hLmax hL) a
    have hE' : E ≤ δ i := by cases i <;> exact (min_le_right _ _).trans (by simp)
    obtain ⟨τ, hτ, hNearτ⟩ := hCover i t
    have hNear' : xNorm 6 (y L a (p 0) - (A i).y τ) < radius i τ :=
      hNearτ _ (hy (p 0)) (hNear.trans_le hE')
    have hR := hNear'.trans_le (min_le_right e (r i τ))
    let η := coordinates 6 (y L a (p 0)) - coordinates 6 ((A i).y τ)
    have hPhase : η ∈ ball 0 (r i τ) := by
      rw [mem_ball, dist_zero_right]
      dsimp only [η]
      rw [← coordinates_sub (hy (p 0) 6) (((A i).lift τ).2.1 6)]
      exact (coordinates_norm_le_xNorm (x_sub (hy (p 0) 6) (((A i).lift τ).2.1 6))).trans_lt hR
    have hSelected' Y hY (hNearY : xNorm 6 (Y - (A i).y τ) < r i τ) :=
      hSelected i τ Y hY (hNearY.trans_le (hrD i τ))
    have hH' := (hH i τ).mono (ball_subset_ball (hrD i τ))
    have hDerivative : HasFDerivAt (H i τ) (fderiv ℝ (H i τ) η) η := by
      exact ((hH'.contDiffAt (isOpen_ball.mem_nhds hPhase)).differentiableAt
        (by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk)))).hasFDerivAt
    have hDerivativeBound : ‖fderiv ℝ (H i τ) η‖ ≤ M := by
      rw [← norm_iteratedFDeriv_one]
      exact (hPrice i τ 1 hk _ hPhase).trans
        ((Finset.single_le_sum (fun t _ => hC i t) hτ).trans
          (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun t _ => hC i t))
            (Finset.mem_univ i)))
    have hContinuous : Continuous p := by
      have hAffine := (affine_label_contDiff S hz (n := 1) (v := fun _ => v)
        (fun _ => hv) 1).continuous.comp
          ((continuous_pi fun _ : Fin 1 => continuous_id).prodMk
            (continuous_const (y := x)))
      exact (projectCoefficients_contDiff S 1).continuous.comp
        (by simpa only [Function.comp_def, Fin.sum_univ_one, id_eq] using hAffine)
    have hGerm := hContinuous.continuousAt (x := (0 : ℝ)).eventually
      (hMatch i τ L a hL (p 0) (hNear'.trans_le (min_le_left _ _)))
    obtain ⟨d, _, hD, _, hBound⟩ :=
      regularEnergyInverseShear_recentered_low_numerator_hasDerivAt_on_compact_scales
        (A i) τ S hMesh D hLmax hL hz hv hρ₁ hρ hLow x a F hSelected'
        (fderiv ℝ (H i τ) η) hDerivativeBound hR hDerivative hGerm
    rw [hD.deriv]
    exact hBound
  · intro i t L x hL p hp
    have hLi := compactScale_pos hLmax hL
    have hL₀ := inv_pos.mp hLi
    have hLcap : L ≤ Lmax := by
      simpa only [inv_inv] using (compactScale_inv hLmax hL).2
    obtain ⟨hy, _⟩ := regularEnergyAnnularInverse_coeff_coordinates_of_pos S D hLi x
    have hE' : E ≤ δ i := by cases i <;> exact (min_le_right _ _).trans (by simp)
    obtain ⟨τ, hτ, hNearτ⟩ := hCover i t
    have hNear : xNorm 6 (y L x p - (A i).y τ) < radius i τ :=
      hNearτ _ (hy p) (hp.trans_le hE')
    let η := coordinates 6 (y L x p) - coordinates 6 ((A i).y τ)
    have hPhase : η ∈ ball 0 (r i τ) := by
      rw [mem_ball, dist_zero_right]
      dsimp only [η]
      rw [← coordinates_sub (hy p 6) (((A i).lift τ).2.1 6)]
      exact (coordinates_norm_le_xNorm (x_sub (hy p 6) (((A i).lift τ).2.1 6))).trans_lt
        (hNear.trans_le (min_le_right _ _))
    have hSelected' := hSelected i τ (y L x p) (hy p)
      (hNear.trans_le ((min_le_right _ _).trans (hrD i τ)))
    have hGerm : (fun q : Coeff S => F (amplitude S q)) =ᶠ[𝓝 p]
        fun q => Energy.action units (prepare (amplitude S q)) 0
          (dilatedSolve L (fun w => shiftAuxFields x ((A i).solve τ (DS.translate x w)))
            (prepare (amplitude S q))) :=
      hMatch i τ L x hL p (hNear.trans_le (min_le_left _ _))
    have hAction : F (amplitude S p) = L * H i τ η :=
      (hGerm.eq_of_nhds.trans
        (regularEnergyInverseShear_recentered_action S D hL₀ (A i) τ x (amplitude S p))).trans
        (congrArg (L * ·) hSelected'.symm)
    have hValue : |H i τ η| ≤ M := by
      rw [← Real.norm_eq_abs]
      exact (by simpa only [norm_iteratedFDeriv_zero] using hPrice i τ 0 (Nat.zero_le _) η hPhase :
        ‖H i τ η‖ ≤ C i τ).trans
        ((Finset.single_le_sum (fun t _ => hC i t) hτ).trans
          (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun t _ => hC i t))
            (Finset.mem_univ i)))
    change |F (amplitude S p) - regularEnergyNativeFree S (amplitude S p)| ≤ _
    rw [hAction]
    refine (show |L * H i τ η - regularEnergyNativeFree S (amplitude S p)| ≤
      |L * H i τ η| + |regularEnergyNativeFree S (amplitude S p)| by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (L * H i τ η) (-regularEnergyNativeFree S (amplitude S p))).trans
        (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hL₀]
      exact mul_le_mul hLcap hValue (abs_nonneg _) (zero_le_one.trans hLmax)
    · change |normAmp (toEnergy units (weightedAmp (amplitude S p) fun ξ => S.taper ‖ξ‖)) ^ 2| ≤ _
      rw [abs_of_nonneg (sq_nonneg _)]
  intro U hU a R ha hCap active V Q B hCovered I price
  have hLocal (p : Coeff S) (hp : p ∈ cthickening (4 * a) V) :
      ContDiffAt ℝ k G p ∧ ∀ n ≤ k,
        ‖iteratedFDeriv ℝ n G p‖ ≤ Lmax * ((n ! : ℝ) * M * B ^ n) +
          (if n ≤ 2 then (2 : ℝ) ^ n else 0) *
            (units.hbar * s.band j) * (S.modes.d : ℝ) ^ 2 * max 1 Q ^ 2 := by
    obtain ⟨i, t, L, x, hL, hNear⟩ := hCovered p hp
    obtain ⟨hy, _⟩ := regularEnergyAnnularInverse_coeff_coordinates_of_pos S D (compactScale_pos hLmax hL) x
    have hE' : E ≤ δ i := by cases i <;> exact (min_le_right _ _).trans (by simp)
    obtain ⟨τ, hτ, hNearτ⟩ := hCover i t
    have hNear' : xNorm 6 (y L x p - (A i).y τ) < radius i τ :=
      hNearτ _ (hy p) (hNear.trans_le hE')
    have hMatch' := hMatch i τ L x hL p (hNear'.trans_le (min_le_left _ _))
    have hR := hNear'.trans_le (min_le_right e (r i τ))
    have hH' := (hH i τ).mono (ball_subset_ball (hrD i τ))
    have hSelected' : ∀ Y : Amp, SmoothEnergy Y → xNorm 6 (Y - (A i).y τ) < r i τ →
        H i τ (coordinates 6 Y - coordinates 6 ((A i).y τ)) =
          Energy.action units Y 0 ((A i).solve τ Y) :=
      fun Y hY hNearY => hSelected i τ Y hY (hNearY.trans_le (hrD i τ))
    have hPhase : coordinates 6 (y L x p) - coordinates 6 ((A i).y τ) ∈ ball 0 (r i τ) := by
      rw [mem_ball, dist_zero_right, ← coordinates_sub (hy p 6) (((A i).lift τ).2.1 6)]
      exact (coordinates_norm_le_xNorm (x_sub (hy p 6) (((A i).lift τ).2.1 6))).trans_lt hR
    have hPrice' (n : ℕ) (hn : n ≤ k) :
        ‖iteratedFDeriv ℝ n (H i τ) (coordinates 6 (y L x p) - coordinates 6 ((A i).y τ))‖ ≤ M :=
      (hPrice i τ n hn _ hPhase).trans
        ((Finset.single_le_sum (fun t _ => hC i t) hτ).trans
          (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun t _ => hC i t))
            (Finset.mem_univ i)))
    exact ⟨regularEnergyInverseShear_numerator_contDiffAt_of_pos S D
      (inv_pos.mp (compactScale_pos hLmax hL)) (A i) τ hH' hSelected' x F p
      hR hMatch', regularEnergyInverseShear_numerator_jet_bound_on_collar_on_compact_scales S hU ha hCap D hLmax hL
        (A i) τ hH' hSelected' x F p hp hR hMatch' hPrice'⟩
  have hG : ContDiffOn ℝ k G I :=
    fun p hp => (hLocal p (thickening_subset_cthickening _ _ hp)).1.contDiffWithinAt
  refine ⟨hG, fun p hp => (hLocal p hp).2, ?_⟩
  intro b d H ha' hb hd hH' W hW hAp hApPrice hMul E₀ quotient
  have hBand : 0 < s.band j := (s.slow s.band (by simp)).2.2 j
  have hB : 0 ≤ B := by
    dsimp only [B, regularEnergyInverseShearCoordinatePrice]
    apply mul_nonneg _ (pow_nonneg hBand.le _)
    apply add_nonneg (add_nonneg zero_le_one (mul_nonneg (taperedPhaseRate_nonneg Lmax 6 (zero_le_one.trans hLmax)) (Nat.cast_nonneg _)))
    exact mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (taperedPhaseRate_nonneg Lmax 6 (zero_le_one.trans hLmax))
        (mul_nonneg (div_nonneg (by norm_num) units.quantum.le) (norm_nonneg D.form)))) (sq_nonneg _)
  have hPrice₀ (n : ℕ) : 0 ≤ price n := by
    dsimp only [price]
    have hStep : 0 ≤ (if n ≤ 2 then (2 : ℝ) ^ n else 0) := by split <;> positivity
    positivity [units.quantum, zero_le_one.trans hLmax]
  exact regularEnergyPreparedScalar_scheduled_symbol S F hU ha' hb hd hH' k
    W price hW hPrice₀ hG hAp hApPrice
    (fun n hn p hp => (hLocal p (thickening_subset_cthickening _ _ hp)).2 n hn) hMul

theorem regularEnergyInverseShear_scheduled_collar
    {J : ℝ}
    {shape : Bool → ScalarModel.BH.Shape} {gap : Bool → ℝ}
    {geo : ∀ i, ScalarModel.BH.Geometry (shape i) (gap i)}
    (A : ∀ i, Continuation (geo i) J)
    {K : Bool → Set ℝ} (hK : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nonempty)
    (k : ℕ) :
    ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j)
      {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi), ∃ F : Amp → ℝ,
      let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
      let y (L : ℝ) (x : Space3) (q : Coeff S) :=
        DS.translate x (dilatedEnergy L⁻¹ (prepare (amplitude S q)))
      let G (q : Coeff S) := F (amplitude S q) - regularEnergyNativeFree S (amplitude S q)
      (∀ i (t : K i) (L : ℝ) (x : Space3), L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 →
        ∀ p, xNorm 6 (y L x p - (A i).y t) < ε →
          ∀ᶠ q in 𝓝 p, F (amplitude S q) = Energy.action units (prepare (amplitude S q)) 0
            (dilatedSolve L
              (fun w => shiftAuxFields x ((A i).solve t (DS.translate x w)))
              (prepare (amplitude S q)))) ∧
      (1 ≤ k →
        ∀ (_hMesh : ∀ u, Amplitude u → S.project u = nativeRadialPhysicalProject s j u)
          (i : Bool) (t : K i) (L : ℝ) (x a : Space3), L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 →
          ∀ {z v : Amp}, Amplitude z → Amplitude v →
          ∀ {ρ : ℝ}, ρ ≤ 1 → 4 * ρ < lo → (∀ ξ : Space3, ρ < ‖ξ‖ → v ξ = 0) →
          let q (τ : ℝ) := S.project (DS.translate x (z + τ • v))
          let e := toEnergy units (weightedAmp (q 0) fun ξ => S.taper ‖ξ‖)
          xNorm 6 (DS.translate a (dilatedEnergy L⁻¹ (prepare (q 0))) - (A i).y t) < ε →
          |deriv (fun τ => F (q τ) - regularEnergyNativeFree S (q τ)) 0| ≤
            (8 * 4 ^ (6 : ℕ) * (Real.sqrt 17)^6 * C + 2 * normAmp e) *
              (Real.sqrt (units.hbar * (4 * ρ)) * normAmp v)) ∧
      ∀ {U : Set (MeshSpace S.modes)}, IsCompact U →
      ∀ {a R : ℝ}, 0 ≤ a → (∀ w ∈ U, ‖w‖ ≤ R) →
      let active := {w ∈ U | S.edge < probePower S.probe (amplitude S (projectCoefficients S w))}
      let V := closure (projectCoefficients S '' active)
      let Q := R + (4 * a) * (S.modes.d : ℝ)
      let B := regularEnergyInverseShearCoordinatePrice S D 6 Q
      (∀ p ∈ cthickening (4 * a) V, ∃ (i : Bool) (t : K i) (L : ℝ) (x : Space3),
        L⁻¹ ∈ Icc (1 / 4 : ℝ) 4 ∧ xNorm 6 (y L x p - (A i).y t) < ε) →
      let I := thickening (4 * a) V
      let price (n : ℕ) := 4 * ((n ! : ℝ) * C * B ^ n) +
        (if n ≤ 2 then (2 : ℝ) ^ n else 0) *
          (units.hbar * s.band j) * (S.modes.d : ℝ) ^ 2 * max 1 Q ^ 2
      ContDiffOn ℝ k G I ∧
      (∀ p ∈ cthickening (4 * a) V, ∀ n ≤ k, ‖iteratedFDeriv ℝ n G p‖ ≤ price n) ∧
      ∀ {b d H : ℝ}, 0 < a → 0 < b → 0 < d → 0 ≤ H →
      ∀ (M : ℕ → ℝ), (∀ n, 0 ≤ M n) →
      (∀ p ∈ I, d ≤ aperture S p) →
      (∀ n, 1 ≤ n → n ≤ k → ∀ p ∈ I, ‖iteratedFDeriv ℝ n (aperture S) p‖ ≤ H ^ n) →
      (∀ n ≤ k, ∀ p ∈ I, ‖iteratedFDeriv ℝ n (regularHeatNativeMultiplier S) p‖ ≤ M n) →
      let E := regularEnergyNativeFree S
      let quotient := regularEnergyLocalQuotient S.probe S.cutoff F E
      ∃ Z : MeshSpace S.modes → ℝ, ContDiff ℝ k Z ∧ HasCompactSupport Z ∧
        (∀ n ≤ k, ∀ w, ‖iteratedFDeriv ℝ n Z w‖ ≤ regularHeatScheduled_profilePrice S
          (regularHeatScheduled_meshOrderPrice S.modes.d a) (regularHeatScheduled_meshOrderPrice S.modes.d b)
          M (regularHeatScheduledQuotientPrice d H price) n) ∧
        (∀ w ∈ U, Z w = quotient (amplitude S (projectCoefficients S w))) ∧
        (∀ w, probePower S.probe (amplitude S (projectCoefficients S w)) ≤ S.edge → Z w = 0) ∧
        (∀ z : Amp, (∀ x : Space3,
          S.edge < probePower S.probe (S.project (DS.translate x z)) →
          label S.modes (DS.translate x z) ∈ U) →
          E z + (∫ x : Space3, regularEnergyProbePower S.probe (DS.translate x z) ^ 2 *
            Z (label S.modes (DS.translate x z))) =
            regularNativeEnergySymbol S.probe E quotient S.project z) ∧
        (∀ w ∈ cthickening b U, projectCoefficients S w ∈ cthickening a V →
          Z w = quotient (amplitude S (projectCoefficients S w))) := by
  have hFour : (4 : ℝ) * (2 * 4 ^ (6 : ℕ)) = 8 * 4 ^ (6 : ℕ) := by ring
  obtain ⟨ε, hε, C, hC, h⟩ :=
    regularEnergyInverseShear_scheduled_collar_on_compact_scales A hK hKn (Lmax := 4) (by norm_num) k
  refine ⟨ε, hε, C, hC, ?_⟩
  intro s j S lo hi D
  obtain ⟨F, hMatch, hSlope, _, hCollar⟩ := h S D
  refine ⟨F, ?_⟩
  simpa only [compactScale_sqrt_four, hFour, one_div] using And.intro hMatch (And.intro hSlope (@hCollar))

end QG.Scalar.Fields
