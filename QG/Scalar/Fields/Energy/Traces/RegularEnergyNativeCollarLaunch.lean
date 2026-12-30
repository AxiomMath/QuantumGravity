import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarPhase
import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarEnergy
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateDepthBudget
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateLaunchBudget
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateMismatch
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateNativeCap
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateCommonBank
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateCommonPrice

/-! The order-three entrance and ordinary comparison on one paid full-gate clock. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
  QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Integration
  NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol NativeCoefficientPlacedCover
open QG.Canonical.ClockMargins (referencePath)
open NativeFractionFit (launchCentres)
open QG.Scalar.Geometry.Dirichlet
open private compactScale_inv from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh

set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096

/-- The actual fitted and reference projected translates admitted by the
original dyadic gate, with a strict margin for the order-three phase cover. -/
def NativeCollarGateCentres {J : ℝ} (a : QG.Canonical.BH.Pair J) (k : ℕ)
    (H δ M₀ α lower radius : ℕ → ℝ) (s : Schedule) (S : ∀ j, Stage s j) {lo hi : ℕ → ℝ}
    (D : ∀ j, RegularEnergyAnnularCubic units (lo j) (hi j)) (P : FittedPath s a) : Prop :=
  ∃ j₀ : ℕ, ∀ i : Bool, ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
    ∀ j ≥ j₀, R * e₀ (P.z i R t) ∈ tsupport (s.χ j) →
    let τ := (a.ref i).evolution.launch 8 + t
    let L := R / r j
    τ ∈ regularEnergyActivationDates a (s.m j + k) i ∧
      L⁻¹ ∈ Icc (H (s.m j))⁻¹ (H (s.m j)) ∧
      ∀ f : Bool,
        let z := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
        Amplitude z ∧ X 0 (toEnergy units z) ∧ xNorm 0 (toEnergy units z) ≤ M₀ (s.m j) ∧
          (∀ x ∉ closedBall (0 : Space3) (s.band j),
            probePower (S j).probe ((S j).project (DS.translate x z)) ≤ (S j).edge / 2) ∧
          ∀ x ∈ closedBall (0 : Space3) (s.band j),
            let p := projectCoefficients (S j) (label (S j).modes (DS.translate x z))
            xNorm 6 (nativeCollarPrepared (S j) (D j) L x p - (a.ref i).evolution.y τ) <
              δ (s.m j) / 4 ∧
            ∀ q : Coeff (S j),
              xNorm 0 (toEnergy units (amplitude (S j) q - amplitude (S j) p)) < α (s.m j) / 2 →
              lower (s.m j) ≤ aperture (S j) q ∧ Function.support
                (weight (S j).probe (S j).cutoff (amplitude (S j) q)) ⊆
                  closedBall (0 : Space3) (radius (s.m j) + s.band j)

/-- Select the common native probe bank and all Fourier preparation and
launch costs before the starts. On a clock paying these costs, select the
physical symbols before the fitted path. The ordinary amplitude
comparison follows on both reference branches and every contributing
dyad, using the same projections and probe bank as the native symbol. -/
theorem exists_nativeCollarGate_launch {J : ℝ} (a : QG.Canonical.BH.Pair J)
    {base : Schedule} (T : Stage base 0) (extra : ℕ → Stage base 0 → ℝ → ℝ)
     :
    ∃ (G : ∀ n, RegularHeatScheduledTubeDepthProbeBudget a T n) (W : ℕ → ℝ),
      (∀ n, 0 ≤ W n) ∧
      ∃ (k : ℕ) (H ε δ C M₀ α lower radius : ℕ → ℝ),
      (∀ n, 1 ≤ H n ∧ 0 < ε n ∧ 0 < δ n ∧ 0 ≤ C n ∧ 0 ≤ M₀ n ∧
        0 < α n ∧ 0 < lower n ∧ 0 < radius n) ∧
      (∀ n, max (max (H n) (C n)) (max (M₀ n) ((δ n)⁻¹)) ≤ W n ∧
        max (max (α n)⁻¹ (lower n)⁻¹) (radius n) ≤ W n ∧
        extra n (G n).template (M₀ n) ≤ W n) ∧
      (∀ n, ∃ emb : Fin T.count ↪ Fin (G n).template.count,
        ∀ q, (G n).template.probe (emb q) = T.probe q) ∧
      ∀ (s : Schedule) (_hStep : ∀ j, s.m (j+1) ≤ s.m j + 1)
        (_hHeight : ∀ j, s.h j ≤ max 100 (s.m j : ℝ))
        (_hχ : s.χ = dyadicGate s.floor)
        (_hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s 0 j (r j ^ ScheduleInputs.exponent (s.m j)))
        (_hPay : ∀ᶠ j in atTop, W (s.m j) ≤ min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j)),
      ∀ {lo hi : ℕ → ℝ} (D : ∀ j, RegularEnergyAnnularCubic units (lo j) (hi j)),
        (∀ j, 0 < lo j) → (∀ j, lo j ≤ hi j) →
        (∀ᶠ j in atTop, max (regularEnergyPreparedFixedAnnulusRate (D j) 6) (8 / lo j) ≤
          Real.sqrt (s.band j)) →
      ∀ (S : ∀ j, Stage s j),
        (∀ j, (G (s.m j)).stageMatches (S j)) →
        (∀ j, (S j).modes = (nativeRadialMeshSpeciesCoordinates s j).modes) →
        (∀ j, (S j).project = nativeRadialPhysicalProject s j) →
        ∃ F : ℕ → Amp → ℝ,
          (∀ j, regularEnergyGateActionGerm a (s.m j + k) (H (s.m j)) (ε (s.m j))
            (S j) (D j) (F j)) ∧
          (∀ j, NativeCollarPhaseCover a (s.m j + k) (H (s.m j)) (δ (s.m j)) (C (s.m j))
            (S j) (D j) (F j)) ∧
          let energy (j : ℕ) := regularNativeEnergySymbol (S j).probe (regularEnergyNativeFree (S j))
            (regularEnergyLocalQuotient (S j).probe (S j).cutoff (F j) (regularEnergyNativeFree (S j)))
            (S j).project
          ∀ (P : FittedPath s a), P.symbols.energy = energy →
          NativeCollarGateCentres a k H δ M₀ α lower radius s S D P ∧
          ∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
            normAmp (toAmp units (P.z i R t - referencePath a i t)) ≤ R⁻¹ ∧
            lpNorm (fun k => toAmp units (P.z i R t - referencePath a i t) k sc) 2 volume ≤ R⁻¹ ∧
            normAmp (toAmp units (P.z i R t)) ≤ normAmp (toAmp units (referencePath a i t)) + 1 := by
  classical
  obtain ⟨k, H, hH₄, hGate⟩ := exists_regularEnergyGateChartBounds a
  have hH (n : ℕ) : 1 ≤ H n := (by norm_num : (1 : ℝ) ≤ 4).trans (hH₄ n)
  choose ε hε C hC hAction using fun n => regularEnergyGate_selected_action a (n+k) (hH n)
  choose δ hδ C₃ hC₃ hPhase using fun n => nativeCollarPhase a (n+k) (hH n) (hε n)
  let entrance (n : ℕ) := min (ε n) (δ n) / 4
  have hEntrance (n : ℕ) : 0 < entrance n := div_pos (lt_min (hε n) (hδ n)) (by norm_num)
  have hLaunchEntrance (n : ℕ) : entrance n ≤ ε n :=
    (div_le_self (lt_min (hε n) (hδ n)).le (by norm_num)).trans (min_le_left _ _)
  have hCollarEntrance (n : ℕ) : entrance n ≤ δ n / 4 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  obtain ⟨M, hM, E, hE, hPrep⟩ :=
    exists_regularEnergyGatePreparationBudget a k H hH hGate entrance hEntrance
  obtain ⟨M₀, hM₀, hCap⟩ := exists_regularEnergyGate_native_X₀_caps a k H
  choose G hKeep _ hPower using fun n => exists_regularEnergyGate_common_depth_probe_budget a n k (hH₄ n) T
  let V (n : ℕ) := (G n).template
  obtain ⟨lower, _, clear, D₄, W₀, hW₀, hMoment, hExterior, hAperture⟩ :=
    exists_regularEnergyGate_depth_probe_cost_of_templates a k H hH V hPower (fun _ => 2) (fun _ => by norm_num)
  let slope (n : ℕ) := H n * (Real.sqrt (H n) * H n ^ (6 : ℕ)) * (Real.sqrt 17)^6 * C n + 2 * M n
  let value (n : ℕ) := H n * C n + M n ^ 2
  let A (n : ℕ) := regularEnergyGateLaunchCost (clear n) (slope n) (value n) (D₄ n)
    (V n).edge (lower n)
  choose α hα lower₃ hLower₃ radius hRadius hMargin using fun n =>
    regularEnergyGate_template_aperture_margin a (n+k) (hH n) (V n) (hPower n)
  obtain ⟨K₀, hK₀, hMesh₀⟩ := exists_regularEnergyGate_reference_mesh a k H hH 0 1 (by decide)
  let Q (n : ℕ) := 4 * (2 + K₀ n) / α n
  let B (n : ℕ) := max (max (H n) (C₃ n)) (max (M₀ n) ((δ n)⁻¹))
  let B₀ (n : ℕ) := max (max (α n)⁻¹ (lower₃ n)⁻¹) (radius n)
  let Wbase (n : ℕ) := max (E n) (max (W₀ n) (A n))
  let W (n : ℕ) := max (Wbase n) (max (max (Q n) (B n)) (max (B₀ n) (extra n (V n) (M₀ n))))
  have hWbase n : Wbase n ≤ W n := le_max_left _ _
  have hWq n : Q n ≤ W n :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨G, W, fun n => (hE n).trans ((le_max_left _ _).trans (hWbase n)),
    k, H, ε, δ, C₃, M₀, α, lower₃, radius, ?_, ?_, hKeep, ?_⟩
  · intro n
    exact ⟨hH n, hε n, hδ n, hC₃ n, hM₀ n, hα n, hLower₃ n, hRadius n⟩
  · intro n
    exact ⟨(le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  intro s hStep hHeight hχ hCost hPay lo hi D hlo hhi hAnnulus S hBank hModes hProj
  have hMatch (j : ℕ) : RegularEnergyGateProbeMatch (V (s.m j)) (S j) :=
    regularEnergyGate_probeMatch_of_stageMatches _ (hBank j)
  choose F hF using fun j => hAction (s.m j) (S j) (D j)
  refine ⟨F, fun j => (hF j).1, fun j => hPhase (s.m j) (S j) (D j) (F j) (hF j).1, ?_⟩
  intro energy P hP
  have hStage : ∀ᶠ j in atTop, (S j).modes = (nativeRadialMeshSpeciesCoordinates s j).modes ∧
      (S j).project = nativeRadialPhysicalProject s j := .of_forall fun j => ⟨hModes j, hProj j⟩
  have hPayE := hPay.mono fun j hj => (show E (s.m j) ≤ W (s.m j) from (le_max_left _ _).trans (hWbase _)).trans
    (hj.trans (min_le_right _ _))
  have hPayW₀ := hPay.mono fun j hj =>
    (show W₀ (s.m j) ≤ W (s.m j) from (le_max_left _ _).trans ((le_max_right _ _).trans (hWbase _))).trans hj
  have hPayA := hPay.mono fun j hj => regularEnergyGate_paid_le_radius
    ((show A (s.m j) ≤ W (s.m j) from (le_max_right _ _).trans ((le_max_right _ _).trans (hWbase _))).trans
      (hj.trans (min_le_left _ _)))
  obtain ⟨j₀, hPrep⟩ := hPrep s hStep hHeight hPayE D hlo hhi
    (hAnnulus.mono fun _ h => (le_max_left _ _).trans h) P S hStage
  obtain ⟨j₁, hMismatch⟩ := regularEnergyGate_projected_mismatch_two_paths a s
  have hDepth : ∀ᶠ j in atTop, 1 ≤ s.m j := by
    filter_upwards [(s.slow (fun j => (s.m j : ℝ)) (by simp)).1.eventually_ge_atTop 1] with j h
    exact_mod_cast h
  have hBand := (s.slow s.band (by simp)).1.eventually_ge_atTop 1
  have hLoPrice : ∀ᶠ j in atTop, 8 / lo j ≤ r j := by
    filter_upwards [hAnnulus, hBand, (s.slow s.band (by simp)).2.1 1 (by norm_num)]
      with j hAnnulus hb hUpper
    have hBandPrice : s.band j ≤ r j := by
      simpa only [abs_of_nonneg (zero_le_one.trans hb), zero_add, Real.rpow_one] using hUpper
    exact ((le_max_right _ _).trans hAnnulus).trans
      ((Real.sqrt_le_self_iff.mpr (Or.inr hb)).trans hBandPrice)
  obtain ⟨j₂, hLate⟩ := eventually_atTop.mp
    (hDepth.and (hPayW₀.and (hPayA.and ((hAperture s).and (hBand.and hLoPrice)))))
  obtain ⟨j₃, hLate₃⟩ := eventually_atTop.mp ((hMesh₀ s).and hPay)
  let first := max j₀ (max j₁ (max j₂ (max 1 j₃)))
  let σ (j : ℕ) := (1 + s.band j ^ (8 : ℕ) * 6 * ((S j).modes.d : ℝ))⁻¹
  have hσ (j : ℕ) : 0 < σ j := by
    have hb := (s.slow s.band (by simp)).2.2 j
    dsimp only [σ]
    positivity
  have hWidth (j : ℕ) : s.band j ^ (8 : ℕ) * (6 * σ j) * ((S j).modes.d : ℝ) ≤ 1 := by
    let q := s.band j ^ (8 : ℕ) * 6 * ((S j).modes.d : ℝ)
    have hq : 0 ≤ q := by dsimp only [q]; positivity
    calc
      _ = q / (1 + q) := by dsimp only [q, σ]; rw [div_eq_mul_inv]; ring
      _ ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  let K (j : ℕ) (i : Bool) := regularEnergyActivationDates a (s.m j + k) i
  let Y (f i : Bool) (R t : ℝ) := regularHeatScheduledPath (referencePath a) P.z f i R t
  let z (j : ℕ) (f i : Bool) (R t : ℝ) := native R j (Y f i R t)
  let near (j : ℕ) (i : Bool) (R t : ℝ) (x : Space3) (p : Coeff (S j)) :=
    xNorm 6 (DS.translate (-((R / r j)⁻¹ • x)) (dilatedEnergy (R / r j)⁻¹
      (regularEnergyInverseShearPrepare (S j) (regularEnergyAnnularInverse (D j))
        (amplitude (S j) p))) - (a.ref i).evolution.y ((a.ref i).evolution.launch 8 + t))
  have hGateData (i : Bool) : ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ j ≥ first,
      R * e₀ (P.z i R t) ∈ tsupport (s.χ j) →
      let τ := (a.ref i).evolution.launch 8 + t
      τ ∈ K j i ∧ (R / r j)⁻¹ ∈ Icc (H (s.m j))⁻¹ (H (s.m j)) ∧
      ∀ f : Bool,
        Amplitude (Y f i R t) ∧ Amplitude (toAmp units (Y f i R t)) ∧
        X 0 (toEnergy units (z j f i R t)) ∧ xNorm 0 (toEnergy units (z j f i R t)) ≤ M₀ (s.m j) ∧
        (∀ x ∉ closedBall (0 : Space3) (s.band j),
          probePower (S j).probe ((S j).project (DS.translate x (z j f i R t))) ≤ (S j).edge / 2) ∧
        ∀ x ∈ closedBall (0 : Space3) (s.band j), ∀ p : Coeff (S j),
          dist p (projectCoefficients (S j) (label (S j).modes (DS.translate x (z j f i R t)))) ≤ 6 * σ j →
          near j i R t x p < entrance (s.m j) ∧
            normAmp (toEnergy units (weightedAmp (amplitude (S j) p) fun ξ => (S j).taper ‖ξ‖)) ≤ M (s.m j) ∧
            lower (s.m j) ≤ aperture (S j) p := by
    filter_upwards [hPrep i, hMismatch P i, hCap s P i, eventually_gt_atTop (0 : ℝ)]
      with R hPrep hMismatch hCap hR t ht j hj hGate
    have hj₀ := (le_max_left _ _).trans hj
    have hj₁ := (le_max_left _ _).trans ((le_max_right _ _).trans hj)
    have hj₂ := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hj))
    obtain ⟨hDate, hScale, hInverse, hLocal⟩ := hPrep t ht j hj₀ hGate
    obtain ⟨hm, hW₀', _, hAperture', _⟩ := hLate j hj₂
    let n := s.m j
    have hWBand := hW₀'.trans (min_le_right _ _)
    have hWRadius : W₀ n ≤ 2 * r j :=
      (regularEnergyGate_paid_le_radius (hW₀'.trans (min_le_left _ _))).trans
        (le_mul_of_one_le_left (by unfold r; positivity) (by norm_num))
    refine ⟨hDate, hInverse, fun f => ?_⟩
    obtain ⟨hy, hyA, hz, hX, hN⟩ := hCap t ht j hDate hScale.2 f
    refine ⟨hy, hyA, hX, hN, ?_, ?_⟩
    · intro x hOut
      obtain ⟨_, hX, hNorm⟩ := hMismatch t ht j hj₁ (S j) (hProj j) f x
      exact hExterior n (S j) (hMatch j) (hProj j) hm hWBand hWRadius i _ hDate
        hScale hz x hOut hX hNorm
    · intro x hx p hp
      have hx' := mem_closedBall_zero_iff.mp hx
      obtain ⟨hNear, hCap⟩ := hLocal f x hx' (hWidth j) p hp
      obtain ⟨_, hX, hNorm⟩ := hMismatch t ht j hj₁ (S j) (hProj j) f x
      have hAperture := hAperture' n (S j) (hMatch j) (hModes j) (hProj j) hWBand i _ hDate
        R hScale x hx' _ p (hWidth j) hp hX hNorm
      exact ⟨hNear, hCap, hAperture.1⟩
  refine ⟨⟨first, fun i => ?_⟩, ?_⟩
  · filter_upwards [hGateData i, hMismatch P i] with R hR hMis t ht j hj hGate
    obtain ⟨hDate, hScale, hData⟩ := hR t ht j hj hGate
    let n := s.m j
    let L := R / r j
    let τ := (a.ref i).evolution.launch 8 + t
    have hForward : L ∈ Icc (H n)⁻¹ (H n) := by
      simpa only [inv_inv] using compactScale_inv (hH n) hScale
    have hj₁ : j₁ ≤ j := (le_max_left _ _).trans ((le_max_right _ _).trans hj)
    have hj₃ : j₃ ≤ j := by dsimp only [first] at hj; omega
    obtain ⟨hMesh, hPaid⟩ := hLate₃ j hj₃
    refine ⟨hDate, hScale, fun f => ?_⟩
    obtain ⟨_, _, hX, hCap, hActive, hLocal⟩ := hData f
    refine ⟨(hMis t ht j hj₁ (S j) (hProj j) f 0).1, hX, hCap, hActive, fun x hx => ?_⟩
    let p := projectCoefficients (S j) (label (S j).modes (DS.translate x (z j f i R t)))
    obtain ⟨hNear, _, _⟩ := hLocal x hx p (by rw [dist_self]; exact mul_nonneg (by norm_num) (hσ j).le)
    refine ⟨hNear.trans_le (hCollarEntrance n), fun q hq => ?_⟩
    let w := DS.translate x (native R j ((a.ref i).evolution.y τ))
    let u := (S j).project w
    obtain ⟨_, hFX, hFN⟩ := hMis t ht j hj₁ (S j) (hProj j) f x
    obtain ⟨hEX, hEN⟩ := hMesh n i τ hDate R hForward x (mem_closedBall_zero_iff.mp hx)
    rw [← hProj j] at hEX hEN
    have hQX := (nativeCollar_mesh_energy_le (S j) (q - p) 0).1
    have hSub : amplitude (S j) (q - p) = amplitude (S j) q - amplitude (S j) p := by
      simp only [NativeAperture.amplitude, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [hSub] at hQX
    have hSum : toEnergy units (amplitude (S j) q - w) =
        (toEnergy units (amplitude (S j) q - amplitude (S j) p) +
          toEnergy units (amplitude (S j) p - u)) + toEnergy units (u - w) := by
      funext ξ c
      simp only [toEnergy, weightedAmp, Pi.add_apply, Pi.sub_apply, smul_sub]
      abel
    have hAllX : X 0 (toEnergy units (amplitude (S j) q - w)) :=
      hSum.symm ▸ x_add (x_add hQX hFX) hEX
    have hb : 0 < s.band j := (s.slow s.band (by simp)).2.2 j
    have hBudget : (2 + K₀ n) / s.band j ≤ α n / 2 := by
      have h := (hWq n).trans (hPaid.trans (min_le_right _ _))
      have h' := (div_le_iff₀ (hα n)).mp h
      exact (div_le_iff₀ hb).2 (by nlinarith only [h'])
    have hAll : xNorm 0 (toEnergy units (amplitude (S j) q - w)) < α n := by
      rw [hSum]
      refine (xNorm_add_le (x_add hQX hFX) hEX).trans_lt ?_
      have hRem : 2 / s.band j + K₀ n / s.band j ≤ α n / 2 := by
        rw [← add_div]
        exact hBudget
      have hQ := (xNorm_add_le hQX hFX).trans_lt (add_lt_add_of_lt_of_le hq hFN)
      have hT := add_lt_add_of_lt_of_le hQ (by simpa only [pow_one] using hEN)
      linarith only [hT, hRem]
    have hPhysical := hMargin n i τ hDate L hForward x (amplitude (S j) q)
      (amplitude_valid (S j) q) hAllX hAll
    refine ⟨?_, ?_⟩
    · change lower₃ n ≤ normalization (S j).probe (S j).cutoff (amplitude (S j) q)
      rw [normalization, (hMatch j).weight, ← normalization]
      exact hPhysical.1
    · rw [(hMatch j).weight]
      exact hPhysical.2.trans (closedBall_subset_closedBall
        (add_le_add_right (mem_closedBall_zero_iff.mp hx) _))
  choose R₀ hR₀ using fun i => eventually_atTop.mp (hGateData i)
  obtain ⟨c, hc, hFloor⟩ := launchCentres_clock_energy_floor P
  let B₀ := (2 / c) * Real.sqrt (2 / c)
  let C₀ := max 1 B₀
  have hC₀ : 0 ≤ C₀ := zero_le_one.trans (le_max_left _ _)
  let price (j : ℕ) := C₀ * r j
  have hPrice : ∀ᶠ j in atTop, price j ≤ C₀ * (r j)^1 :=
    .of_forall fun j => by rw [pow_one]
  intro i
  apply regularFittedPath_launchAmplitude_of_native_rows P hχ hCost i price hC₀ 1 hPrice
  have hLateStage := PhysicalNumberWindow.relevant_stage_eventually (L := 2 / c)
    (div_pos (by norm_num) hc) (eventually_ge_atTop first)
  have hClear := regularEnergyGate_launch_clearance P hCost (fun j => (r j)⁻¹)
    (.of_forall fun j => ⟨inv_pos.mpr (by unfold r; positivity), by rw [inv_inv]⟩) i 7
  filter_upwards [hFloor, hLateStage, hClear, eventually_ge_atTop (max 1 (R₀ i))]
    with R hFloor hLateStage hClear hR t ht v hv hSupport j hGatej
  have hRpos := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  have hr : 0 < r j := by unfold r; positivity
  obtain ⟨_, _, hcY⟩ := hFloor _ ⟨i, t, ht, Or.inl rfl⟩
  have hRat := (clock_ratio_of_support hRpos hGatej hc hcY).1
  have hReq : R / (2 / c) ≤ r j :=
    (div_le_iff₀ (div_pos (by norm_num) hc)).2 (by simpa only [mul_comm] using (div_le_iff₀ hr).mp hRat)
  have hj := hLateStage j hReq
  have hj₂ := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hj))
  obtain ⟨_, _, hPaid, _, hBand, hLoPrice⟩ := hLate j hj₂
  have hj₁ : 1 ≤ j := by dsimp only [first] at hj; omega
  have hr₂ : 2 ≤ r j := by
    simpa only [r, pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj₁
  let ρ := ((R ^ (7 + 3 : ℕ))⁻¹)^2 / units.hbar
  have hρ : 0 ≤ ρ := div_nonneg (sq_nonneg _) units.quantum.le
  have hSmall := hClear t ht j hGatej
  let n := s.m j
  obtain ⟨hl, _, hclear, hD, _, _⟩ := hW₀ n
  have hEdge : (S j).edge = (V n).edge := (hMatch j).edge
  have hPaid' : regularEnergyGateLaunchCost (clear n) (slope n) (value n)
      (D₄ n) (S j).edge (lower n) ≤ r j := by rw [hEdge]; exact hPaid
  obtain ⟨hTap, hLo, hClearance, hSlopePrice, hValuePrice⟩ :=
    regularEnergyGate_launch_budget hclear hBand hr₂ hSmall hPaid'
  have hEight : 8 * (r j)⁻¹ ≤ lo j := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hr).2 (by simpa only [mul_comm (lo j) (r j)]
      using (div_le_iff₀ (hlo j)).mp hLoPrice)
  have hCut : 4 * (ρ / (R / r j)) < lo j :=
    ((mul_le_mul_of_nonneg_left hSmall (by norm_num : 0 ≤ (4 : ℝ))).trans_lt
      (by linarith [inv_pos.mpr hr])).trans_le hEight
  obtain ⟨hProbe, hMoment⟩ := hMoment n (S j) (hMatch j)
  let Γ := {z : Bool × Bool × ℝ × ℝ //
    0 < z.2.2.1 ∧ R₀ z.1 ≤ z.2.2.1 ∧ z.2.2.2 ∈ Icc 0 (2 * activation s z.2.2.1 / z.2.2.1) ∧
    z.2.2.1 * e₀ (P.z z.1 z.2.2.1 z.2.2.2) ∈ tsupport (s.χ j)}
  let dates (γ : Γ) := hR₀ γ.val.1 γ.val.2.2.1 γ.property.2.1 γ.val.2.2.2
    γ.property.2.2.1 j hj γ.property.2.2.2
  let γ : Γ := ⟨⟨i, true, R, t⟩, hRpos, (le_max_right _ _).trans hR, ht, hGatej⟩
  have hFj := (hF j).2 (hModes j) (hProj j)
    (fun γ : Γ => γ.val.1)
    (fun γ => ⟨(a.ref γ.val.1).evolution.launch 8 + γ.val.2.2.2, (dates γ).1⟩)
    (fun γ => γ.val.2.2.1) (fun γ => Y γ.val.2.1 γ.val.1 γ.val.2.2.1 γ.val.2.2.2)
    (fun γ => γ.property.1) (fun γ => (dates γ).2.1)
    (fun γ => let h := (dates γ).2.2 γ.val.2.1; ⟨h.1, h.2.1⟩)
    (hM₀ n) (hM n) (hσ j) hl
    (fun γ => let h := (dates γ).2.2 γ.val.2.1; ⟨h.2.2.1, h.2.2.2.1⟩)
    (fun γ x hActive => by
      by_contra hOut
      have hOff := ((dates γ).2.2 γ.val.2.1).2.2.2.2.1 x hOut
      linarith only [hOff, hActive, (S j).edgePositive])
    (fun γ x hx p hp =>
      let h := ((dates γ).2.2 γ.val.2.1).2.2.2.2.2 x hx p hp
      ⟨h.1.trans_le (hLaunchEntrance n), h.2⟩)
    P.symbols (congrFun hP j)
  have hy : Amplitude (P.z i R t) := ((dates γ).2.2 true).1
  obtain ⟨g, hg, hDerivative, hValue⟩ := hFj γ hρ hc hcY hD hGatej
    hTap hLo hCut (fun k ξ hξ => hProbe k ξ (hξ.trans hClearance))
    (hMoment hRpos hy) v hv.1 hSupport
  refine ⟨g, hg, hDerivative.trans ?_, hValue.trans
    (mul_le_mul_of_nonneg_right (hValuePrice.trans ?_) (sq_nonneg _))⟩
  · have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
    have hY : 0 ≤ normAmp (P.z i R t)^4 := by unfold normAmp; positivity
    have hRoot : Real.sqrt (units.hbar * ρ) = (R ^ (7 + 3 : ℕ))⁻¹ := by
      rw [show units.hbar * ρ = ((R ^ (7 + 3 : ℕ))⁻¹)^2 by dsimp only [ρ]; field_simp [units.quantum.ne']]
      exact Real.sqrt_sq (by positivity)
    rw [hRoot]
    have hProd : (2 * slope n / ((S j).edge^2 * lower n) * D₄ n) * B₀ ≤ price j :=
      (mul_le_mul hSlopePrice (le_max_right _ _) hB₀ hr.le).trans_eq (mul_comm ..)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hProd hY) (by positivity))
      (by unfold normAmp; positivity)
  · exact le_mul_of_one_le_left hr.le (le_max_left _ _)

end QG.Scalar.Fields
