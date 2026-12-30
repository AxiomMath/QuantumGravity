import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateCharts
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateLocalizedSymbol
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateNativeRow
import QG.Scalar.Fields.Energy.Traces.RegularFittedLaunchRows

/-! The selected reduced action on the full energy gate. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Nat Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Canonical QG.Canonical.BH QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
  NativeAntiWickCoherent NativeMeshInputSymbol NativeAperture QG.Canonical.BH.RegularFlow
open QG.Canonical.BH.FractionSymbol
open NativeCoefficientPlacedCover (native_low_direction_support_norm)
open private amplitude_of_ae from QG.Scalar.Geometry.CalibrationNative.NativePlaneLocality

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

/-- The selected action on a recentered physical chart, with the original
annular inverse, taper, dilated solve and stationary branch. -/
def regularEnergyGateActionGerm {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (n : ℕ) (H ε : ℝ) {s : Schedule} {j : ℕ} (S : Stage s j)
    {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi) (F : Amp → ℝ) : Prop :=
  let K (i : Bool) := regularEnergyActivationDates a n i
  let A (i : Bool) := (a.ref i).evolution
  let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
  let Y (L : ℝ) (x : Space3) (p : Coeff S) :=
    DS.translate (-(L⁻¹ • x)) (dilatedEnergy L⁻¹ (prepare (amplitude S p)))
  ∀ i (t : K i) (L : ℝ) (x : Space3), L⁻¹ ∈ Icc H⁻¹ H →
    ∀ p : Coeff S, xNorm 6 (Y L x p - (A i).y t) < ε →
    ∀ᶠ q in 𝓝 p, F (amplitude S q) = Energy.action units (prepare (amplitude S q)) 0
      (dilatedSolve L
        (fun u => shiftAuxFields (-(L⁻¹ • x)) ((A i).solve t (DS.translate (-(L⁻¹ • x)) u)))
        (prepare (amplitude S q)))

/-- Select the signed inverse-shear action before choosing the fitted labels.
Only the compact differentiability witness depends on the entire label
family. The launch value and slope use depthwise physical energy costs. -/
theorem regularEnergyGate_selected_action {J : ℝ} (a : QG.Canonical.BH.Pair J) (n : ℕ)
    {H : ℝ} (hH : 1 ≤ H) :
    ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ {s : Schedule} {j : ℕ} (S : Stage s j)
        {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi),
      ∃ F : Amp → ℝ,
        let K (i : Bool) := regularEnergyActivationDates a n i
        let A (i : Bool) := (a.ref i).evolution
        let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
        let E := regularEnergyNativeFree S
        let Q := regularEnergyLocalQuotient S.probe S.cutoff F E
        let Y (L : ℝ) (x : Space3) (p : Coeff S) :=
          DS.translate (-(L⁻¹ • x)) (dilatedEnergy L⁻¹ (prepare (amplitude S p)))
        let slope (M : ℝ) := H * (Real.sqrt H * H ^ (6 : ℕ)) * (Real.sqrt 17)^6 * C + 2 * M
        let value (M : ℝ) := H * C + M^2
        regularEnergyGateActionGerm a n H ε S D F ∧
        ∀ (_hModes : S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes)
          (_hMesh : S.project = nativeRadialPhysicalProject s j)
          {Γ : Type*} (i : Γ → Bool) (t : ∀ γ, K (i γ)) (R : Γ → ℝ)
          (y : Γ → Amp)
          (_hR : ∀ γ, 0 < R γ)
          (_hL : ∀ γ, (R γ / r j)⁻¹ ∈ Icc H⁻¹ H)
          (_hy : ∀ γ, Amplitude (y γ) ∧ Amplitude (toAmp units (y γ)))
          {M₀ M σ lower : ℝ} (_hM₀ : 0 ≤ M₀) (_hM : 0 ≤ M)
          (_hσ : 0 < σ) (_hl : 0 < lower),
          let z (γ : Γ) := native (R γ) j (y γ)
          (∀ γ, X 0 (toEnergy units (z γ)) ∧ xNorm 0 (toEnergy units (z γ)) ≤ M₀) →
          (∀ γ x, S.edge < probePower S.probe (S.project (DS.translate x (z γ))) →
            x ∈ closedBall (0 : Space3) (s.band j)) →
          (∀ γ x, x ∈ closedBall (0 : Space3) (s.band j) → ∀ p : Coeff S,
            dist p (projectCoefficients S (label S.modes (DS.translate x (z γ)))) ≤ 6 * σ →
              xNorm 6 (Y (R γ / r j) x p - (A (i γ)).y (t γ)) < ε ∧
              normAmp (toEnergy units (weightedAmp (amplitude S p) fun ξ => S.taper ‖ξ‖)) ≤ M ∧
              lower ≤ aperture S p) →
          ∀ (b : Fits), b.energy j = regularNativeEnergySymbol S.probe E Q S.project →
          ∀ γ {ρ c D₄ : ℝ} (_hρ : 0 ≤ ρ) (_hc : 0 < c) (_hcY : c ≤ e₀ (y γ))
            (_hD₄ : 0 ≤ D₄),
            R γ * e₀ (y γ) ∈ tsupport (s.χ j) →
            let L := R γ / r j
            ρ / L ≤ s.band j / 2 → ρ / L ≤ 1 → 4 * (ρ / L) < lo →
            (∀ k ξ, ‖ξ‖ ≤ 4 * (ρ / L) → S.probe k ξ = 0) →
            (∫ x : Space3, probePower S.probe (DS.translate x (z γ))^2) ≤
              D₄ * L^2 * normAmp (y γ)^4 →
            ∀ v, Amplitude v → (∀ ξ : Space3, ρ ≤ ‖ξ‖ → v ξ = 0) →
            ∃ g : ℝ, HasDerivAt (fun τ : ℝ =>
                (r j / R γ) * b.energy j (native (R γ) j (y γ + τ • toEnergy units v))) g 0 ∧
              |g - 2 * (pairAmp (y γ) (toEnergy units v)).re| ≤
                (2 * slope M / (S.edge^2 * lower) * D₄ * ((2 / c) * Real.sqrt (2 / c)) *
                  normAmp (y γ)^4) * Real.sqrt (units.hbar * ρ) * normAmp v ∧
              |(r j / R γ) * b.energy j (z γ) - e₀ (y γ)| ≤
                (1 + 2 * (value M / (S.edge^2 * lower)) * D₄) * e₀ (y γ) := by
  let K (i : Bool) := regularEnergyActivationDates a n i
  let A (i : Bool) := (a.ref i).evolution
  have hK (i : Bool) : IsCompact (K i) := isCompact_Icc
  have hKn (i : Bool) : (K i).Nonempty := by
    refine ⟨(A i).launch 8, le_rfl, ?_⟩
    apply le_add_of_nonneg_right
    exact mul_nonneg (by norm_num) (le_trans (by norm_num : (0 : ℝ) ≤ 100) (le_max_left _ _))
  obtain ⟨ε, hε, C, hC, hSelected⟩ :=
    regularEnergyInverseShear_scheduled_collar_on_compact_scales A hK hKn hH 1
  refine ⟨ε, hε, C, hC, ?_⟩
  intro s j S lo hi D
  obtain ⟨F, hAction, hSlope, hValue, hCollar⟩ := hSelected S D
  refine ⟨F, ?_⟩
  refine ⟨fun i t L x hL p hp => hAction i t L (-(L⁻¹ • x)) hL p hp, ?_⟩
  intro hModes hMesh Γ i t R y hR hL hy M₀ M σ lower hM₀ hM hσ hl z hNative hStrip hChart
  let U := closure (regularEnergyGateRawLabels S z)
  let V := regularEnergyGateProjectedClosure S z
  let E := regularEnergyNativeFree S
  let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
  let Y (γ : Γ) (x : Space3) (p : Coeff S) :=
    DS.translate (-((R γ / r j)⁻¹ • x)) (dilatedEnergy (R γ / r j)⁻¹ (prepare (amplitude S p)))
  obtain ⟨B, hB, hU, hUB⟩ := regularEnergyGate_labels_compact S hModes z hM₀
    (fun γ => (hNative γ).1) (fun γ => (hNative γ).2)
  have hCover := regularEnergyGate_active_collar_charts S z hσ hStrip
    (fun γ x p => xNorm 6 (Y γ x p - (A (i γ)).y (t γ)) < ε ∧
      normAmp (toEnergy units (weightedAmp (amplitude S p) fun ξ => S.taper ‖ξ‖)) ≤ M ∧
      lower ≤ aperture S p) hChart
  have hCovered (p : Coeff S) (hp : p ∈ cthickening (4 * σ) V) :
      ∃ (γ : Γ) (x : Space3), xNorm 6 (Y γ x p - (A (i γ)).y (t γ)) < ε ∧
        normAmp (toEnergy units (weightedAmp (amplitude S p) fun ξ => S.taper ‖ξ‖)) ≤ M ∧
        lower ≤ aperture S p := by
    obtain ⟨γ, x, _, _, _, hpBall, hBall⟩ := hCover p hp
    exact ⟨γ, x, hBall p hpBall⟩
  have hPriceInput (p : Coeff S) (hp : p ∈ cthickening (4 * σ) V) :
      ∃ (ι : Bool) (τ : K ι) (L : ℝ) (x : Space3),
        L⁻¹ ∈ Icc H⁻¹ H ∧
        xNorm 6 (DS.translate x (dilatedEnergy L⁻¹ (prepare (amplitude S p))) - (A ι).y τ) < ε := by
    obtain ⟨γ, x, hp⟩ := hCovered p hp
    exact ⟨i γ, t γ, R γ / r j, -((R γ / r j)⁻¹ • x), hL γ, hp.1⟩
  obtain ⟨hG, hPrice, _⟩ := hCollar hU hσ.le hUB hPriceInput
  have hAperture (p : Coeff S) (hp : p ∈ cthickening (4 * σ) V) : lower ≤ aperture S p := by
    obtain ⟨γ, x, hp⟩ := hCovered p hp
    exact hp.2.2
  let price (m : ℕ) := max 0
    (H * ((m ! : ℝ) * C * (regularEnergyInverseShearCoordinatePrice S D 6
      (B + (4 * σ) * (S.modes.d : ℝ)) H) ^ m)
      + (if m ≤ 2 then (2 : ℝ) ^ m else 0) * (units.hbar * s.band j) *
        (S.modes.d : ℝ) ^ 2 * max 1 (B + (4 * σ) * (S.modes.d : ℝ)) ^ 2)
  obtain ⟨Z, hZ, _, hAgree, hZero⟩ := regularEnergyGate_compact_native_symbol
    S F hU hσ hσ hl 1 price (fun m => le_max_left _ _) hG hAperture
    (fun m hm p hp => (hPrice p (thickening_subset_cthickening _ _ hp) m hm).trans (le_max_right _ _))
  intro b hb γ ρ c D₄ hρ hc hcY hD₄ hGate L hTap hLo hCut hProbe hMoment v hv hSupport
  have hBase (x : Space3) (hx : S.edge < probePower S.probe (S.project (DS.translate x (z γ)))) :
      x ∈ closedBall (0 : Space3) (s.band j) ∧ label S.modes (DS.translate x (z γ)) ∈ U :=
    ⟨hStrip γ x hx, subset_closure ⟨γ, x, rfl⟩⟩
  have hAperture₀ (p : Coeff S) (hp : p ∈ V) :
      lower ≤ regularEnergyNormalization S.probe S.cutoff (amplitude S p) := by
    rw [regularEnergyNormalization_eq_stage]
    exact hAperture p (self_subset_cthickening (δ := 4 * σ) V hp)
  have hSlopePrice : 0 ≤ H * (Real.sqrt H * H ^ (6 : ℕ)) * (Real.sqrt 17)^6 * C + 2 * M := by
    have hH₀ : 0 ≤ H := zero_le_one.trans hH
    positivity
  have hValuePrice : 0 ≤ H * C + M^2 := by
    have hH₀ : 0 ≤ H := zero_le_one.trans hH
    positivity
  have hInstalled (w : Amp) (_ : Amplitude w) := congrFun hMesh w
  apply regularEnergyGate_native_launch_row S b hInstalled F (hR γ) (hy γ).1 (hy γ).2 hv hρ hSupport hc hcY
    hGate hσ hσ hl Z hZ hSlopePrice hD₄ hValuePrice
    hTap hProbe hAgree hZero hAperture₀ (H := s.band j) hBase _ _ _ hMoment
  · exact Filter.Eventually.of_forall fun τ => congrFun hb _
  · intro x hx
    let p := projectCoefficients S (label S.modes (DS.translate x (z γ)))
    obtain ⟨hNear, hCap, _⟩ := hChart γ x (hStrip γ x hx) p (by simp [p, hσ.le])
    have huA : Amplitude (toAmp units (toEnergy units v)) :=
      amplitude_of_ae hv (toAmp_toEnergy units v).symm
    have hu := NativePlaneLocality.amplitude_native (hR γ) j huA
    have hz := NativePlaneLocality.amplitude_native (hR γ) j (hy γ).2
    have hLow := (native_low_direction_support_norm (hR γ) j hv hSupport).1
    have hDeriv := hSlope le_rfl hInstalled (i γ) (t γ) L x (-(L⁻¹ • x)) (hL γ) hz hu hLo hCut
      hLow
    have hp : amplitude S p = S.project (DS.translate x (z γ)) := rfl
    change xNorm 6 (DS.translate (-(L⁻¹ • x))
      (dilatedEnergy L⁻¹ (prepare (amplitude S p))) - (A (i γ)).y (t γ)) < ε at hNear
    rw [hp] at hNear
    have hNear' := hDeriv (by simpa only [zero_smul, add_zero] using hNear)
    simp only [zero_smul, add_zero] at hNear'
    exact hNear'.trans (mul_le_mul_of_nonneg_right (add_le_add_right
      (mul_le_mul_of_nonneg_left hCap (by norm_num)) _)
      (mul_nonneg (Real.sqrt_nonneg _) (by unfold normAmp; positivity)))
  · intro x hx
    let p := projectCoefficients S (label S.modes (DS.translate x (z γ)))
    obtain ⟨hNear, hCap, _⟩ := hChart γ x (hStrip γ x hx) p (by simp [p, hσ.le])
    exact (hValue (i γ) (t γ) L (-(L⁻¹ • x)) (hL γ) p hNear).trans
      (add_le_add_right (pow_le_pow_left₀ (by unfold normAmp; positivity) hCap 2) _)

end QG.Scalar.Fields
