import QG.Scalar.Measurements.Survey.Rim.PilotSensitivity
import QG.Scalar.Measurements.Survey.Rim.PilotGrazingRayDerivative
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingChosenRank
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPairError

/-! Rank of the actual phase pair from the chronological scalar approximation. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.Scalar.Laboratory QG.Scalar.Laboratory.PilotGrazingCenterDerivative
open QG.Scalar.Laboratory.PilotGrazingChronologicalRank QG.Scalar.Laboratory.PilotGrazingSelectedRimJet
open QG.Scalar.Laboratory.PilotGrazingSecantExtension QG.Scalar.Laboratory.PilotChordInverse
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open QG.Canonical.StationSources
open QG.ScalarModel.Stations (Record)
open private measurable_wordPrimitive from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingChronologicalRank
open scoped Classical InnerProductSpace Topology

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {H : Harmonics}

private theorem grazingRank_window {t₀ : ℝ} (ht : 0 < t₀)
    {l : Fin 3} (hl : 0 < l.val) {i : Fin 6}
    (hi : i ∈ ({leftArm l,rightArm l} : Finset (Fin 6))) :
    Icc (pilotChosenGrazingStart t₀ i) (pilotChosenGrazingStop t₀ i) ⊆ Icc 0 t₀ := by
  have hLower : 2 ≤ i.val := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with hi | hi
    · rw [hi]
      change 2 ≤ 2*l.val
      omega
    · rw [hi]
      change 2 ≤ 2*l.val+1
      omega
  have h₂ : (2 : ℝ) ≤ i.val := by exact_mod_cast hLower
  have h₅ : (i.val : ℝ) ≤ 5 := by exact_mod_cast (show i.val ≤ 5 by omega)
  have hd : 0 ≤ t₀ / 32 := by positivity
  apply Icc_subset_Icc
  · exact mul_nonneg (by linarith : 0 ≤ 4 * (i.val : ℝ) - 7) hd
  · unfold pilotChosenGrazingStop pilotChosenGrazingStart
    have h := mul_le_mul_of_nonneg_right (show 4 * (i.val : ℝ) - 7 ≤ 13 by linarith) hd
    linarith

private theorem grazingRank_extend {A : Param →L[ℝ] ℝ} {R : Param} {B : ℝ}
    (h : ∀ a : Param, ‖a‖ = 1 → ‖A a - rowApply R a‖ ≤ B) :
    ∀ a : Param, ‖A a - rowApply R a‖ ≤ B * ‖a‖ := by
  intro a
  by_cases ha : a = 0
  · simp [ha, rowApply]
  let u : Param := (‖a‖⁻¹ : ℝ) • a
  have hu : ‖u‖ = 1 := norm_smul_inv_norm ha
  have heq : ‖a‖ • u = a := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha), one_smul]
  have hscale : rowApply R (‖a‖ • u) = ‖a‖ * rowApply R u := by
    simp only [rowApply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  conv_lhs => rw [← heq]
  rw [map_smul, hscale, smul_eq_mul, ← mul_sub, norm_mul,
    Real.norm_of_nonneg (norm_nonneg a), mul_comm B]
  exact mul_le_mul_of_nonneg_left (h u hu) (norm_nonneg a)

theorem SeedBox.pilot_grazingRayRank (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    {C₀ : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C₀)
    {I : Band} (hI : I.B ≤ 7*b/8)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (J : SeedPilotAnnulus B) (D : PilotSettings.Design)
    {m M : ℝ} (hm : 0 < m) (hM : 1 ≤ M) :
    let P := B.prior hτ V I hI
    ∃ t₁ > (0:ℝ), t₁ ≤ J.T ∧ ∀ t₀ ∈ Ioc 0 t₁, ∃ ε > (0:ℝ), ∃ μ > (0:ℝ),
    ∃ U ≥ (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ {L C : ℝ} (T : PilotPlan w P N L C)
      (S : History → Tangent) (r : Record) (l : Fin 3), 0 < l.val → 0 < C →
    let K := T.K (leftArm l)
    let β := (T.predict (leftArm l) r).val
    let F := phasePair S T r (leftArm l) (rightArm l)
    0 < K → DifferentiableAt ℝ F β →
    ∀ (y p : ℝ → Space3), ScalarModel.Stations.ray (B.D β).g 0 t₀ y p →
    b - ‖y 0‖ = D.depth / N → ‖p 0‖ = 1 →
    1 - (⟪y 0,p 0⟫_ℝ / ‖y 0‖)^2 = D.grazingSine^2 / N →
    (∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi ∧ 1/2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2 ∧
      D.depth / (2*N) ≤ (B.F β).radius t - ‖y t‖ ∧
      (B.F β).radius t - ‖y t‖ ≤ 2*D.depth / N ∧ ⟪y t,p t⟫_ℝ < 0) →
    ∀ (φ : Fin 6 → Param → ℝ),
    EqOn (fun q => (φ (leftArm l) q,φ (rightArm l) q)) F (domain T l r) →
    (∀ i ∈ ({leftArm l,rightArm l} : Finset (Fin 6)),
      m ≤ T.K i / K ∧ T.K i / K ≤ M ∧
      (∃ (y' p' : ℝ → Space3) (E' : Bool → BumpFrame w),
        T.sites i r = .grazing y' p' (D.endBump N i) (pilotChosenGrazingDate t₀ i) E') ∧
      DifferentiableAt ℝ (φ i) β ∧
      ∀ a : Param, ‖a‖ = 1 →
      let Q := Icc (pilotChosenGrazingStart t₀ i) (pilotChosenGrazingStop t₀ i)
      let g := fun t => (wordPrimitive (T.arms i r).h t)^2
      ∃ z : ℝ → ℝ, IntegrableOn (fun t => g t * z t) Q ∧
        (∀ t ∈ Q, |z t -
          fderiv ℝ (fun q => ScalarModel.Stations.coneFrequency (B.D q).g t (y t) (p t)) β a| ≤ ε) ∧
        ‖fderiv ℝ (φ i) β a - T.K i * (∫ t in Q, g t * z t)‖ ≤ ε*K) →
    (∀ v : Param, μ*K*‖v‖ ≤ ‖fderiv ℝ F β v‖) ∧ ‖fderiv ℝ F β‖ ≤ U*K := by
  intro P
  let v (θ : Param) (t s : ℝ) := (B.A θ).lightSpeed (t,s)
  let u (θ : Param) (t s : ℝ) := (B.A θ).shift (t,s)
  let d := incomingSensitivity v u (fun θ => (B.F θ).radius)
  let d' := incomingSensitivityTime (fun θ q => v θ q.1 q.2 + u θ q.1 q.2)
    (fun θ => (B.F θ).radius)
  obtain ⟨t₁, ht₁, htJ, γ, hγ, M₀, _, hChron⟩ := B.pilot_sensitivity hτ V hI E hLift hRadius J
  let m₁ := min m (1/2)
  let M₁ := max (max M M₀) 2
  have hm₁ : 0 < m₁ := lt_min hm (by norm_num)
  have hMM₁ : M ≤ M₁ := (le_max_left M M₀).trans (le_max_left _ _)
  have hM₁ : 1 ≤ M₁ := hM.trans hMM₁
  refine ⟨t₁, ht₁, htJ, ?_⟩
  intro t₀ ht₀
  obtain ⟨μ, hμ, U, hU, hRank⟩ := pilotGrazingChosenRank (w := w) (P := P) D ht₀.1 hγ hm₁ hM₁
  let ε := μ / (1 + 2 * M * t₀)
  have ht₀pos := ht₀.1
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hDen : 0 < 1 + 2 * M * t₀ := by positivity
  have hε : 0 < ε := div_pos hμ hDen
  have hBudget : ε * (1 + 2 * M * t₀) = μ := div_mul_cancel₀ _ hDen.ne'
  refine ⟨ε, hε, μ, hμ, U, hU, ?_⟩
  filter_upwards [hRank, B.pilot_grazingRayDerivative hτ V hI E hLift hRadius J D hε]
    with N hRankN hRayN
  intro L C T S r l hl hC K β F hK hF y p hRay hDepth hLaunch hSine hAnn φ hAgree hArms
  let pRad : ℝ → ℝ := fun t => ‖p t‖
  let ratio (i : Fin 6) := T.K i / K
  let Q (i : Fin 6) := Icc (pilotChosenGrazingStart t₀ i) (pilotChosenGrazingStop t₀ i)
  let row (i : Fin 6) := ∫ t in Q i, grazingChronologicalWeight (ratio i) (T.arms i r).h pRad t • d β t
  have hβ : β ∈ closedBall center B.r := (T.predict (leftArm l) r).property
  have ht₀J : t₀ ∈ Ioc 0 J.T := ⟨ht₀.1, ht₀.2.trans htJ⟩
  have hSub : Icc 0 t₀ ⊆ Icc 0 t₁ := Icc_subset_Icc_right ht₀.2
  obtain ⟨hDer, hCont, hOrient, hZ⟩ := hChron β hβ
  have hD (t : ℝ) (ht : t ∈ Icc 0 t₀) : HasDerivAt (d β) (d' β t) t :=
    hDer t (hSub ht)
  have hdCont : ContinuousOn (d β) (Icc 0 t₀) :=
    fun t ht => (hD t ht).continuousAt.continuousWithinAt
  have hp : ContinuousOn pRad (Icc 0 t₀) :=
    fun t ht => ((hRay t ht).2.2.continuousAt.norm).continuousWithinAt
  have hpBound (t : ℝ) (ht : t ∈ Icc 0 t₀) : m₁ ≤ |pRad t| ∧ |pRad t| ≤ M₁ := by
    rw [abs_of_nonneg (norm_nonneg (p t))]
    exact ⟨(min_le_right m (1/2)).trans (hAnn t ht).2.1,
      (hAnn t ht).2.2.1.trans (le_max_right _ _)⟩
  have hSites (i : Fin 6) (hi : i ∈ ({leftArm l,rightArm l} : Finset (Fin 6))) :
      m₁ ≤ ratio i ∧ ratio i ≤ M₁ ∧
      ∃ (y' p' : ℝ → Space3) (E' : Bool → BumpFrame w),
        T.sites i r = .grazing y' p' (D.endBump N i) (pilotChosenGrazingDate t₀ i) E' := by
    obtain ⟨hLo, hHi, hSite, _, _⟩ := hArms i hi
    exact ⟨(min_le_left _ _).trans hLo, hHi.trans hMM₁, hSite⟩
  refine hRankN T S r l hl (d β) (d' β) pRad ratio (σ := 1) (by simp) hD (hCont.mono hSub)
    (fun s hs t ht => by simpa only [one_mul] using hOrient s (hSub hs) t (hSub ht))
    (fun t ht => (hZ t (hSub ht)).trans ((le_max_right M M₀).trans (le_max_left _ _)))
    hp hpBound hSites hK ?_
  have hUnit (i : Fin 6) (hi : i ∈ ({leftArm l,rightArm l} : Finset (Fin 6)))
      (a : Param) (ha : ‖a‖ = 1) :
      ‖fderiv ℝ (φ i) β a - K * rowApply (row i) a‖ ≤ μ * K := by
    obtain ⟨hLo, hHi, ⟨y',p',E',hSite⟩, _, hApprox⟩ := hArms i hi
    obtain ⟨z,hzInt,hz,hPre⟩ := hApprox a ha
    let g (t : ℝ) := (wordPrimitive (T.arms i r).h t)^2
    let f (t : ℝ) := pRad t * rowApply (d β t) a
    let W := grazingChronologicalWeight (ratio i) (T.arms i r).h pRad
    have hI := grazingRank_window ht₀.1 hl hi
    have hκ₀ : 0 ≤ T.K i := (mul_nonneg hm.le hK.le).trans ((le_div_iff₀ hK).mp hLo)
    have hκ : T.K i ≤ M * K := (div_le_iff₀ hK).mp hHi
    have hfCont : ContinuousOn f (Q i) := by
      apply (hp.mono hI).mul
      unfold rowApply
      exact ((hdCont.mono hI).fst.mul continuousOn_const).add
        ((hdCont.mono hI).snd.mul continuousOn_const)
    have hWInt : IntegrableOn W (Q i) := (grazing_chronological_weight_integrable i r hSite
      (hm.le.trans hLo) ((hp.mono hI).integrableOn_Icc)).1
    have hRowInt := hWInt.smul_continuousOn (hdCont.mono hI) isCompact_Icc
    have hg (t : ℝ) : g t ≤ 1 := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) ((grazing_word_primitive i r hSite).2 t) 2
      simpa only [g, sq_abs, one_pow] using hh
    have hgMeas : Measurable g :=
      (measurable_wordPrimitive ((T.arms i r).valid.1 0).continuous.measurable).pow_const 2
    have hfInt : IntegrableOn (fun t => g t * f t) (Q i) := by
      refine hfCont.integrableOn_Icc.bdd_mul (c := 1) hgMeas.aestronglyMeasurable
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hg t
    have hRow : K * rowApply (row i) a = T.K i * (∫ t in Q i, g t * f t) := by
      change K * rowApply (∫ t in Q i, W t • d β t) a = _
      rw [rowApply_integral hRowInt, ← integral_const_mul, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        simp only [W, f, g, ratio, grazingChronologicalWeight, pRad, abs_norm]
        field_simp [hK.ne']
    have hPoint (t : ℝ) (ht : t ∈ Q i) : ‖g t * z t - g t * f t‖ ≤ 2 * ε := by
      have hActual := hRayN β hβ t₀ ht₀J y p hRay hDepth hLaunch hSine hAnn t (hI ht) a
      rw [ha, mul_one] at hActual
      have hzDiff : |z t - f t| ≤ 2 * ε := by
        have hsplit : z t - f t =
            (z t - fderiv ℝ (fun q => ScalarModel.Stations.coneFrequency (B.D q).g t (y t) (p t)) β a)
            + (fderiv ℝ (fun q => ScalarModel.Stations.coneFrequency (B.D q).g t (y t) (p t)) β a - f t) := by ring
        rw [hsplit]
        exact (abs_add_le _ _).trans (by linarith [hz t ht, hActual])
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hzDiff (sq_nonneg _)).trans
        (mul_le_of_le_one_left (by positivity) (hg t))
    have hInt : ‖(∫ t in Q i, g t * z t) - ∫ t in Q i, g t * f t‖ ≤ t₀ * (2 * ε) := by
      rw [← integral_sub hzInt hfInt]
      have hNorm := norm_setIntegral_le_of_norm_le_const (by simp [Q] : volume (Q i) < ⊤) hPoint
      have hVol : volume.real (Q i) ≤ t₀ := by
        calc
          _ ≤ volume.real (Icc (0 : ℝ) t₀) := measureReal_mono hI (by simp)
          _ = t₀ := by simp [Real.volume_real_Icc_of_le ht₀.1.le]
      exact hNorm.trans (mul_le_mul_of_nonneg_left hVol (by positivity)) |>.trans_eq (mul_comm _ _)
    let error := fderiv ℝ (φ i) β a - T.K i * (∫ t in Q i, g t * z t)
    let replacement := T.K i * ((∫ t in Q i, g t * z t) - ∫ t in Q i, g t * f t)
    have hSplit : fderiv ℝ (φ i) β a - K * rowApply (row i) a = error + replacement := by
      rw [hRow]
      dsimp only [error, replacement]
      ring
    rw [hSplit]
    calc
      _ ≤ ‖error‖ + ‖replacement‖ := norm_add_le _ _
      _ ≤ ε*K + (M*K) * (t₀ * (2*ε)) := by
        dsimp only [replacement]
        rw [norm_mul, Real.norm_of_nonneg hκ₀]
        exact add_le_add hPre (mul_le_mul hκ hInt (norm_nonneg _) (by positivity))
      _ = μ*K := by rw [← hBudget]; ring
  have hRowError (i : Fin 6) (hi : i ∈ ({leftArm l,rightArm l} : Finset (Fin 6))) :
      ∀ a : Param, ‖fderiv ℝ (φ i) β a - K * rowApply (row i) a‖ ≤ μ*K*‖a‖ := by
    have he (a : Param) : rowApply (K • row i) a = K * rowApply (row i) a := by
      simp only [rowApply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    simpa only [he] using grazingRank_extend (R := K • row i) (fun a ha => by
      rw [he]
      exact hUnit i hi a ha)
  exact pilotGrazingPairError (S := S) (T := T) r hC hK (φ (leftArm l)) (φ (rightArm l))
    (row (leftArm l)) (row (rightArm l)) hAgree
    (hArms (leftArm l) (by simp)).2.2.2.1 (hArms (rightArm l) (by simp)).2.2.2.1 hF
    (hRowError (leftArm l) (by simp)) (hRowError (rightArm l) (by simp))

end QG.Scalar.Measurements.Stations
