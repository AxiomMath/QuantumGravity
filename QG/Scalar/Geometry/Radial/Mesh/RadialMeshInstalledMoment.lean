import QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshWindowMoment
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTT
import QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth

/-! The first moments of the actual scalar windows and the selected radial tube. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace ENNReal Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Scalar.Laboratory QG.Canonical.BH
open QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule active r units)
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private retainedIndex from QG.Scalar.Geometry.Radial.Mesh.RadialMeshRetainedWindows
open private radialMeshWeight norm_radialMeshPoint from QG.Scalar.Geometry.Radial.Mesh.RadialMeshLocalModes

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 850000

local instance installedMomentFiniteSolid : IsFiniteMeasure solid :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)

local instance installedMomentPositivePeriod : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

private theorem radialMeshPoint_ae (a : ℝ) {p : Space3 → Prop}
    (h : ∀ᵐ k ∂(volume : Measure Space3), p k) :
    ∀ᵐ x ∂radialMeshMeasure 2, p (radialMeshPoint 2 a x) := by
  let d (x : Angle × AddCircle (2 : ℝ)) := ENNReal.ofReal (radialMeshDensity 2 (radialMeshLift 2 a x.2))
  have hD : Measurable d := ((radialMeshDensity_measurable 2).comp
    ((radialMeshLift_measurable 2 a).comp measurable_snd)).ennreal_ofReal
  have hP := (radialMesh_measurePreserving 2 a).quasiMeasurePreserving.ae (ae_restrict_of_ae h)
  filter_upwards [(ae_withDensity_iff hD).mp hP] with x hx
  exact hx ((ENNReal.ofReal_pos.mpr (radialMeshDensity_pos _)).ne')

private theorem installed_window_coefficients {s : Schedule} {j : ℕ}
    (i : Fin (nativeRadialMeshWindows s j).count) (m : ℤ)
    (hLeft : (nativeRadialMeshWindows s j).left i = (m : ℝ) / 2 - 1)
    (hWindow : ∀ u (v : Space3), ‖v‖ = 1 →
      (nativeRadialMeshWindows s j).window i (radialMeshRadius u • v) = logMeshWindow m u)
    {z : Amp} (hz : Amplitude z) (a : Space3) (L : ℝ) (F : ℝ → ℂ)
    (hNative : ∀ᵐ k ∂(volume : Measure Space3), z k sc =
      ((Real.sqrt (2 * Real.log 2))⁻¹ * (Real.sqrt ‖k‖)⁻¹) • F (L * ‖k‖))
    (hP : MemLp (radialMeshPlacedWindow m L F a) 2 (radialMeshMeasure 2))
    (q : RadialMeshIndex) :
    let W := nativeRadialMeshWindows s j
    letI : Fact (0 < W.period) := ⟨W.period_pos⟩
    radialMeshCoefficient W.period (W.left i) (fun k => W.window i k • DS.translate a z k sc) q =
      (radialMeshProductBasis 2).repr (hP.toLp _) q := by
  let W := nativeRadialMeshWindows s j
  let l := (m : ℝ) / 2 - 1
  let f (k : Space3) := W.window i k • DS.translate a z k sc
  have hz' := amplitude_translated hz a
  have hF : AEStronglyMeasurable f volume :=
    (W.measurable i).aestronglyMeasurable.smul (hz'.1 sc).aestronglyMeasurable
  let g := hF.mk f
  have hg : Measurable g := hF.stronglyMeasurable_mk.measurable
  change radialMeshCoefficient 2 (W.left i) f q = _
  rw [hLeft, radialMeshCoefficient_congr_ae hF.ae_eq_mk, radialMeshCoefficient_pull hg,
    radialMeshProduct_repr hP]
  apply integral_congr_ae
  filter_upwards [radialMeshPoint_ae l hNative, radialMeshPoint_ae l hF.ae_eq_mk] with p hn hg'
  let u := radialMeshLift 2 l p.2
  let ρ := radialMeshRadius u
  have hρ : 0 < ρ := radialMeshRadius_pos _
  have hq : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have h : Real.sqrt (radialMeshDensity 2 u) * (Real.sqrt (2 * Real.log 2))⁻¹ *
      (Real.sqrt ρ)⁻¹ = ρ := by
    rw [radialMeshDensity, show radialMeshRadius u ^ 3 = ρ^2 * ρ by dsimp [ρ]; ring,
      Real.sqrt_mul hq.le, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le]
    field_simp [(Real.sqrt_pos.mpr hq).ne', (Real.sqrt_pos.mpr hρ).ne']
  congr 1
  rw [radialMeshPull]
  change radialMeshWeight 2 l p • g (radialMeshPoint 2 l p) = _
  change f (radialMeshPoint 2 l p) = g (radialMeshPoint 2 l p) at hg'
  rw [← hg']
  change radialMeshWeight 2 l p •
    (W.window i (radialMeshPoint 2 l p) •
      (cis (-⟪radialMeshPoint 2 l p, a⟫_ℝ) • z (radialMeshPoint 2 l p) sc)) = _
  rw [hn, norm_radialMeshPoint]
  change Real.sqrt (radialMeshDensity 2 u) •
    (W.window i (ρ • p.1.val) •
      (cis (-⟪ρ • p.1.val, a⟫_ℝ) •
        (((Real.sqrt (2 * Real.log 2))⁻¹ * (Real.sqrt ρ)⁻¹) • F (L * ρ)))) = _
  rw [hWindow u p.1.val (mem_sphere_zero_iff_norm.mp p.1.property), real_inner_smul_left,
    real_inner_comm a p.1.val]
  unfold radialMeshPlacedWindow radialMeshNormalizedProfile radialMeshPlacedProfile
  change _ = ((logMeshWindow m u * ρ) • F (L * ρ)) * cis (-⟪a, p.1.val⟫_ℝ * ρ)
  rw [show -(ρ * ⟪a, p.1.val⟫_ℝ) = -⟪a, p.1.val⟫_ℝ * ρ by ring]
  rw [smul_comm (cis _), smul_smul, smul_smul, Complex.real_smul, Complex.real_smul, smul_eq_mul]
  have h' : Real.sqrt (radialMeshDensity 2 u) * logMeshWindow m u *
      ((Real.sqrt (2 * Real.log 2))⁻¹ * (Real.sqrt ρ)⁻¹) = logMeshWindow m u * ρ := by
    calc
      _ = logMeshWindow m u * (Real.sqrt (radialMeshDensity 2 u) *
          (Real.sqrt (2 * Real.log 2))⁻¹ * (Real.sqrt ρ)⁻¹) := by ring
      _ = _ := congrArg (logMeshWindow m u * ·) h
  rw [h']
  ring

private def installedScalarMesh {s : Schedule} {j : ℕ} (S : Stage s j)
    (hBasis : (nativeRadialMeshCoordinates s j).modes = S.modes)
    (hGram : S.mesh = radialMeshGram ((nativeRadialMeshCoordinates s j).inModes hBasis))
    {z : Amp} (hz : Amplitude z)
    (hMom : let W := nativeRadialMeshWindows s j
      letI : Fact (0 < W.period) := ⟨W.period_pos⟩
      ∀ i, Summable (fun q : RadialMeshIndex =>
        (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ)^2 *
          ‖radialMeshCoefficient W.period (W.left i) (fun k => W.window i k • z k sc) q‖ ^ 2)) :
    ScalarLogAngularMesh S z 1 := by
  let C := nativeRadialMeshCoordinates s j
  exact radialMesh_scalarLogAngularMesh S (nativeRadialMeshWindows s j) hz 1
    (fun q => C.inModes hBasis (.inl q)) nativeRadialMeshTTMode
    (fun q => C.inModes hBasis (.inr q))
    (fun q => C.inModes_exact hBasis (.inl q)) (fun q => C.inModes_exact hBasis (.inr q))
    nativeRadialMeshTTMode_scalar (hGram.trans (radialMeshGram_sum _)) hMom

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The actual translated native scalar amplitude has installed first
log/angular moment bounded by a fixed fifth power of the bandwidth.
The bound is uniform over active scales and translations in the band-scale ball. -/
theorem continuation_installed_native_firstMoment (A : Continuation g J) (t : ℝ)
    {s : Schedule} (S : ∀ j, Stage s j)
    (hBasis : ∀ j, (nativeRadialMeshCoordinates s j).modes = (S j).modes)
    (hGram : ∀ j, (S j).mesh = radialMeshGram ((nativeRadialMeshCoordinates s j).inModes (hBasis j))) :
    ∃ K ≥ (0 : ℝ), ∀ j R, active R j → ∀ a : Space3, ‖a‖ ≤ s.band j →
      ∃ M : ScalarLogAngularMesh (S j) (DS.translate a (native R j (A.y t))) 1,
        M.momentNorm ≤ K * s.band j ^ 5 := by
  obtain ⟨F, C, hC, hF, hNative⟩ := continuation_native_radial_euler A t
  obtain ⟨D, hD, hχ⟩ := logMeshWindow_deriv_bound
  let κ := Real.sqrt (2 * Real.log 2) * 16 / Real.sqrt units.hbar
  let B := κ * C
  let V := ‖(memLp_const (p := 2) (1 : ℂ) (μ := radialMeshMeasure 2)).toLp
    (fun _ => (1 : ℂ))‖
  let Q := (2 / (2 * Real.pi)) ^ 2 * (D + 3 * Real.log 2) ^ 2 + 16
  let K := Real.sqrt (Q * (4 * B * V)^2 * 8)
  have hB : 0 ≤ B := by dsimp [B, κ]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨K, Real.sqrt_nonneg _, fun j R hAct a ha => ?_⟩
  let b := s.band j
  let z := native R j (A.y t)
  let L := R / r j
  let W := nativeRadialMeshWindows s j
  let c := Real.sqrt (2 * Real.log 2) * L ^ 2 / Real.sqrt units.hbar
  let F' (u : ℝ) := c • F u
  let : Fact (0 < W.period) := ⟨W.period_pos⟩
  have hR := active_ratio R j hAct
  have hL : 0 < L := lt_of_lt_of_le (by norm_num) hR.1
  have hb : 1 ≤ b := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcB : c ≤ κ := by
    have hL2 : L^2 ≤ 16 := (pow_le_pow_left₀ hL.le hR.2 2).trans_eq (by norm_num)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have hF' (u : ℝ) (hu : 0 < u) : ContDiffAt ℝ 1 F' u ∧ ‖F' u‖ ≤ B ∧ ‖u • deriv F' u‖ ≤ B := by
    obtain ⟨hs, hb, hd⟩ := hF u hu
    refine ⟨hs.const_smul c, ?_, ?_⟩
    · change ‖c • F u‖ ≤ B
      rw [norm_smul, Real.norm_of_nonneg hc]
      exact mul_le_mul hcB hb (norm_nonneg _) (by dsimp [κ]; positivity)
    · change ‖u • deriv (fun q => c • F q) u‖ ≤ B
      rw [deriv_fun_const_smul _ (hs.differentiableAt (by norm_num)),
        smul_comm u c, norm_smul, Real.norm_of_nonneg hc]
      exact mul_le_mul hcB hd (norm_nonneg _) (by dsimp [κ]; positivity)
  have hNative' : ∀ᵐ k ∂(volume : Measure Space3), z k sc =
      ((Real.sqrt (2 * Real.log 2))⁻¹ * (Real.sqrt ‖k‖)⁻¹) • F' (L * ‖k‖) := by
    filter_upwards [hNative R j hAct] with k hk
    change z k sc = _ at hk
    rw [hk]
    change (L^2 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) • F (L * ‖k‖) =
      ((Real.sqrt (2 * Real.log 2))⁻¹ * (Real.sqrt ‖k‖)⁻¹) • c • F (L * ‖k‖)
    rw [smul_smul]
    congr 1
    have hp : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
    dsimp only [c]
    field_simp [(Real.sqrt_pos.mpr hp).ne']
  have hz : Amplitude z := (continuation_active_native_fourier A t R j hAct).1
  let Mq (i : Fin W.count) (q : RadialMeshIndex) :=
    (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ)^2 *
      ‖radialMeshCoefficient W.period (W.left i)
        (fun k => W.window i k • DS.translate a z k sc) q‖ ^ 2
  have hLocal (i : Fin W.count) : Summable (Mq i) ∧
      ∑' q, Mq i q ≤ Q * (B * nativeRadialMeshWindowRadius s j i * (2*b^2)^2 * V)^2 := by
    let m := (retainedIndex s j i).val
    obtain ⟨k, hLeft, hWindow, hRadius⟩ := nativeRadialMeshWindow_unwrap s j i
    have hmk : k = m := by
      have hl : W.left i = (m : ℝ) / 2 - 1 := rfl
      rw [hl] at hLeft
      exact_mod_cast (show (k : ℝ) = m by linarith)
    subst k
    have hUpper : logMeshWindowRadius m ≤ 2*b := by
      apply hRadius
      rw [show (m : ℝ) / 2 + 3/8 - (m : ℝ) / 2 = 3/8 by ring]
      norm_num
    have hS : 1 ≤ 2*b^2 := by nlinarith [one_le_pow₀ hb (n := 2)]
    have hScale : logMeshWindowRadius m * ‖a‖ ≤ 2*b^2 := by
      calc
        _ ≤ (2*b)*b := mul_le_mul hUpper ha (norm_nonneg _) (by positivity)
        _ = _ := by ring
    obtain ⟨hPm, hSm, hBm⟩ := radialMeshPlacedWindow_firstMoment hL hB hD hF' hχ m a hS hScale
    have he (q : RadialMeshIndex) := installed_window_coefficients i m hLeft hWindow hz a L F' hNative' hPm q
    have hEq : Mq i = fun q =>
        (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ)^2 *
          ‖(radialMeshProductBasis 2).repr (hPm.toLp _) q‖^2 := by
      funext q
      exact congrArg (fun w : ℂ =>
        (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) q : ℝ)^2 * ‖w‖^2) (he q)
    rw [hEq]
    exact ⟨hSm, hBm⟩
  let mesh := installedScalarMesh (S j) (hBasis j) (hGram j)
    (amplitude_translated hz a) (fun i => (hLocal i).1)
  refine ⟨mesh, ?_⟩
  change Real.sqrt (∑ i, ∑' q, Mq i q) ≤ K * b^5
  have hSum : (∑ i, ∑' q, Mq i q) ≤ Q * (4*B*V)^2 * (8*b^2) * b^8 := by
    calc
      _ ≤ ∑ i, Q * (B * nativeRadialMeshWindowRadius s j i * (2*b^2)^2 * V)^2 :=
        Finset.sum_le_sum (fun i _ => (hLocal i).2)
      _ = (Q * (4*B*V)^2 * b^8) * ∑ i, nativeRadialMeshWindowRadius s j i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := by
        rw [mul_right_comm _ (8*b^2)]
        exact mul_le_mul_of_nonneg_left (nativeRadialMeshWindowRadius_sum_sq s j) (by positivity)
  calc
    _ ≤ Real.sqrt (Q * (4*B*V)^2 * (8*b^2) * b^8) := Real.sqrt_le_sqrt hSum
    _ = _ := by
      rw [show Q * (4*B*V)^2 * (8*b^2) * b^8 = (Q * (4*B*V)^2 * 8) * (b^5)^2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- The installed mesh spends at most half the order-six chart width
on the actual placed centre. A scalar perturbation of the other half
remains inside the same chart after projection and undoing the placement. -/
theorem continuation_installed_native_orderSix_chart
    (A : Continuation g J) (t : ℝ) {s : Schedule} (S : ∀ j, Stage s j)
    (hBasis : ∀ j, (nativeRadialMeshCoordinates s j).modes = (S j).modes)
    (hGram : ∀ j, (S j).mesh = radialMeshGram ((nativeRadialMeshCoordinates s j).inModes (hBasis j)))
    {d : ℝ} (hd : 0 < d) :
    ∃ n : ℕ, ∃ p : Fin n → Amp, ∃ e : ℝ, ∃ he : 0 < e,
    ∃ hp : ∀ i, Annular (p i) ∧ scalar (p i) = p i ∧ radialScalar (p i),
    let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) p he hp
    ∃ c > (0 : ℝ), ∀ᶠ R in atTop, ∀ j, active R j →
      ∀ a ∈ Metric.closedBall (0 : Space3) (s.band j),
        let w := DS.translate a (native R j (A.y t))
        let ρ := c / s.band j ^ 7
        lpNorm (fun k => (T j).project w k sc - w k sc) 2 volume ≤ ρ / 2 ∧
        ∀ z : Amp, Amplitude z →
          lpNorm (fun k => z k sc - w k sc) 2 volume < ρ / 2 →
          let q := toEnergy units ((T j).radialData ((T j).project z))
          SmoothEnergy q ∧ xNorm 6 (q - toEnergy units (scalar (native R j (A.y t)))) < d := by
  obtain ⟨C, hC, hMom⟩ := continuation_installed_native_firstMoment A t S hBasis hGram
  refine continuation_native_mesh_inside_quantified_chart A t S 6 hd
    (fun j _ => s.band j) hC (order := 1) (growth := 5) (by decide) ?_
  exact .of_forall fun j R hR a ha =>
    hMom j R hR a (by simpa only [Metric.mem_closedBall, dist_zero_right] using ha)

end QG.Scalar.Geometry
