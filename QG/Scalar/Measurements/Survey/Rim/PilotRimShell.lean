import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigProfile
import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigActionBounds
import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigBackground

/-! Uniform stationary Hessian remainders on the two installed zero-time rim slots. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.Geometry QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.PilotSettings QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Laboratory.PilotGrazingNewtonMargin QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Scalar.Barriers (modes)
open Filter Set Metric MeasureTheory Matrix
open scoped Topology InnerProductSpace

open private rimShell_l2_sum_bound from QG.Scalar.Measurements.Survey.Rim.PilotRimShellMomentumAxis
open private rimFreeze_support from QG.Scalar.Measurements.Survey.Rim.PilotRimFreeze
open private seed_energy_smoothFamily from QG.Scalar.Measurements.Survey.Rim.SeedInteriorJets
open private rimShell_backgroundWeight from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigBackground

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2800000

private theorem SeedBox.pilotRimShell_configuration {c : Constants} {x : Realized c}
    {e : Canonical.Background x} (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    ∃ d > (0 : ℝ), ∀ {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
      (Z : SeedBox e hχ b τ center) (_hτ : 0 < τ) {C₀ : ℝ}
      (_V : ∀ θ ∈ closedBall center Z.r, Canonical.Null.Inverse modes (Z.D θ) true C₀)
      {I : Band} (_hI : I.B ≤ 7*b/8)
      (J : SeedPilotAnnulus Z) (χrim : ContDiffBump (0 : Space3)) {k ρ C : ℝ}
      (_hk : 0 < k) (_hρ : 0 < ρ),
      (∀ θ ∈ closedBall center Z.r, xNorm 6 (energyData c (Z.z θ)) < d) →
      ∀ ε > (0:ℝ), ∀ᶠ N : ℕ in atTop,
        let K := k*(N:ℝ)^(25/24 : ℝ)
        let r := ρ/(N:ℝ)
        ∀ (y p : Space3), J.lo ≤ ‖y‖ → ‖y‖ ≤ b → b-‖y‖ ≤ C/(N:ℝ) →
        ‖p‖ = K → ⟪y,p⟫_ℝ = 0 → (hr : 0 < r) →
        (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χrim.rOut < ‖q‖) →
        let f := pilotRimNormalize (pilotRimTensor χrim y p hr K hAnn)
        ∀ θ ∈ closedBall center Z.r,
        let A := fun t : ℝ => (Z.A θ).lapse (0,t) / (Z.A θ).ψ (0,t)^6
        let q := coordinates 2 (toEnergy c (pilotChosenRimAxis c 0 K f))
        let y₀ := coordinates 2 (energyData c (Z.z θ))
        |fderiv ℝ (fderiv ℝ E.e) y₀ q q/(c.hbar*K) -
          (∫ q, A ‖q‖ * (∑ j : Axis, pilotRimDensity (sliceD j (f,0)) q))/K^2| ≤ ε := by
  obtain ⟨δ,hδ,hAction⟩ := StationaryEnergy.rimShell_configurationAction_bounds (c := c)
  obtain ⟨G,hG,hQuad⟩ := E.graph_quadratic
  let d := min (1/G) (δ/2)
  refine ⟨d,lt_min (one_div_pos.mpr hG) (half_pos hδ),?_⟩
  intro χ hχ b τ center Z hτ C₀ V I hI J χrim k ρ C hk hρ hSize
  let y (θ : Param) := energyData c (Z.z θ)
  let U := closedBall center Z.r
  let O := Z.V ∩ {θ : Param | 0 < θ.1}
  let T : Set Space3 := {x | ‖x‖ ∈ Icc (b/2) (3*b/2)}
  have hO : IsOpen O := Z.opened.inter (isOpen_lt continuous_const continuous_fst)
  have hUO : U ⊆ O := fun θ hθ => ⟨Z.covers hθ,Z.pilot_positive hθ⟩
  have hT : IsCompact T := by
    apply (isCompact_closedBall (0 : Space3) (3*b/2)).of_isClosed_subset
    · exact isClosed_Icc.preimage continuous_norm
    · intro x hx
      exact mem_closedBall_zero_iff.mpr hx.2
  have hFam := seed_energy_smoothFamily (P := Z.prior hτ V I hI)
    (V := O) (fun _ h => h.2) (fun θ h => Z.label θ h.1)
  have hy (θ : Param) (hθ : θ ∈ O) : inBall E.radius (y θ) ∧ SmoothEnergy (y θ) := by
    have h := (rimDiamond_stationary_at_zero (Z.D θ)).1
    exact ⟨⟨h.1,h.2.trans_le hRadius⟩,hFam.1 θ hθ⟩
  obtain ⟨S,M,W,hS,hM,hW,hP,hBack⟩ := rimShell_stationary_family_background E hO
    (isCompact_closedBall center Z.r) hUO hy hFam.2 hT
  obtain ⟨A,hA,D,hD,hBound⟩ := hAction E hS hP hM hW
  let A₀ := A*486
  let B₀ := E.bound*(54*D)^2
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℕ),
    pilotRimGridEnergy χrim (hi := b) J.posRadius hk hρ 1 zero_lt_one,
    pilotRimGridEnergy_physical χrim (hi := b) J.posRadius hk hρ 1 zero_lt_one,
    rimShell_profile_annulus (C := C) (ρ := ρ) Z.spans.1,
    pilotRimShell_configurationScale (ρ := ρ) hk A₀ B₀ ε hε]
    with N hN hMass hGrad hAnnulus hErr
  intro K r z p hz hb hMargin hp hTan hr hAnn f θ hθ Aw q y₀
  have hK : 0 < K := mul_pos hk (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
  have hsupp := rimFreeze_support χrim z p (K := K) hr hAnn
  have hFlat := (hMass z p hz hb hp hTan hr hAnn).1
  have hGrad' := (abs_le.mp (hGrad z p hz hb hp hTan hr hAnn)).2
  have hGrad'' : (∑ j : Axis, flat (sliceD j (f,0)) (sliceD j (f,0))) ≤ 2*K^2 := by
    have h := (div_le_iff₀ (sq_pos_of_pos hK)).mp (show
        (∑ j : Axis, flat (sliceD j (f,0)) (sliceD j (f,0)))/K^2 ≤ 2 from by linarith)
    exact h
  have hQ := rimShell_l2_sum_bound f hFlat
  have hP₀ := rimShell_profile_gradient f hK.le hGrad''
  obtain ⟨hyθ,hs,_,hShift,ψ,hψ,_,hMetric,hRead⟩ :=
    Z.rimShell_background hτ E hLift hRadius hθ
  have h₂ : xNorm 2 (y θ) < d := (lower_X (by decide : 2 ≤ 6) (hs 6)).2.trans_lt (hSize θ hθ)
  have hp₀ := coordinates_norm_le_xNorm hyθ.1
  have hball : coordinates 2 (y θ) ∈ ball (0 : Phase) E.radius := by
    rw [mem_ball,dist_zero_right]
    exact hp₀.trans_lt hyθ.2
  have hminor : G * ‖coordinates 2 (y θ)‖ ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hG).mp ((hp₀.trans h₂.le).trans (min_le_left _ _))
  have hw₀ : ‖E.w (coordinates 2 (y θ))‖ ≤ ‖coordinates 2 (y θ)‖ :=
    (hQuad _ hball).trans (by nlinarith only [hminor,norm_nonneg (coordinates 2 (y θ))])
  have hSmall : xNorm 2 (y θ) + ‖E.w (coordinates 2 (y θ))‖ < δ := by
    have h := h₂.trans_le (min_le_right (1/G) (δ/2))
    linarith only [h,hw₀,hp₀]
  let a := E.lift (y θ)
  let w : Function3 := fun x => (1+a.2.1 x) / ψ x^6
  have hWeight : rimShell_backgroundWeight c (y θ) a = w := by
    funext x
    rw [rimShell_backgroundWeight,hMetric]
    change (1+a.2.1 x) / (Real.sqrt ((ψ x)^4 * (1:Mat3) 0 0))^3 = _
    rw [Matrix.one_apply_eq,mul_one,show ψ x ^ 4 = (ψ x ^ 2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _),← pow_mul]
  obtain ⟨hw,hBx⟩ := hBack θ hθ
  rw [hWeight] at hw hBx
  have hData (x : Space3) (hx : x ∈ closedBall z r) := hBx x (hAnnulus z hb hMargin hx)
  have hDensityShift (x : Space3) : (baseDensityValues c (y θ) a x).shift = 0 := by
    funext i
    change a.2.2 i x = 0
    exact congrFun (congrFun hShift i) x
  obtain ⟨hDiag,hMix⟩ := hBound hyθ hs hSmall f hr.le hsupp
    (fun x hx => ⟨(hData x hx).1,(hData x hx).2.1⟩) ψ hψ hMetric
    hDensityShift hw (fun j k x hx => (hData x hx).2.2 j k)
  have hRead' : (∫ x, w x * tensorGradient f x) =
      ∫ x, Aw ‖x‖ * ∑ j : Axis, pilotRimDensity (sliceD j (f,0)) x := by
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ x : Space3 ∂volume, x ≠ 0 from
      compl_mem_ae_iff.2 (measure_singleton 0)] with x hx
    obtain ⟨hψx,hNx⟩ := hRead x hx
    rw [rimShell_profile_gradient_read]
    change 1+a.2.1 x = _ at hNx
    exact congrArg (fun t => t * _) (by simp only [w,Aw,hψx,hNx])
  let L := 54*D*(1+r*(1+K))
  let D₀ := A₀*(1+K)
  have hL : 0 ≤ L := by positivity
  let Q := ∑ i, ∑ j, lpNorm (f.val i j : Function3) 2 volume
  let P := ∑ k, ∑ i, ∑ j, lpNorm (partialD (f.val i j) k) 2 volume
  have hQnn : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hPnn : 0 ≤ P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hPriceD : A * (Q^2+Q*P) ≤ D₀ := by
    calc
      _ ≤ A * (9^2+9*(54*K)) := mul_le_mul_of_nonneg_left
        (add_le_add (pow_le_pow_left₀ hQnn hQ _) (mul_le_mul hQ hP₀ hPnn (by norm_num))) hA
      _ ≤ _ := by dsimp only [D₀,A₀]; nlinarith only [hA]
  have hPriceL : D * (Q+r*(Q+P)) ≤ L := by
    calc
      _ ≤ D * (9+r*(9+54*K)) := mul_le_mul_of_nonneg_left
        (add_le_add hQ (mul_le_mul_of_nonneg_left (add_le_add hQ hP₀) hr.le)) hD
      _ ≤ _ := by dsimp only [L]; nlinarith only [hD,mul_nonneg hD hr.le]
  have hDiag' := hDiag.trans hPriceD
  have hMix' (b : TestAux) (hb : compactAux b) := (hMix b hb).trans
    (mul_le_mul_of_nonneg_right hPriceL (show 0 ≤ dirichlet (testAux b) from Real.sqrt_nonneg _))
  have h := pilotRimShell_configurationAxis_of_action E hyθ hs f hK hL hDiag' hMix'
  rw [hRead'] at h
  refine h.trans ?_
  change (D₀+E.bound*L^2)/K^2 ≤ ε
  convert hErr using 1
  dsimp only [L,D₀,B₀]
  ring

/-- The actual reduced stationary energy has the specified normalized
zero-time principal forms on both installed TT slots, uniformly over the
closed seed box and the scheduled rim launches. -/
theorem SeedBox.pilotRimShell {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {S : History → Tangent} {F : EinsteinFlow c}
    (_hF : QG.Scalar.Integration.PilotBounds F e S) {τ : ℝ} (hτ : 0 < τ)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius) :
    ∃ d > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (Z : SeedBox e hχ b τ center) {C₀ : ℝ}
      (_V : ∀ θ ∈ closedBall center Z.r, Canonical.Null.Inverse modes (Z.D θ) true C₀)
      {I : Band} (_hI : I.B ≤ 7*b/8)
      (J : SeedPilotAnnulus Z) (χrim : ContDiffBump (0 : Space3)) {k ρ C : ℝ}
      (_hk : 0 < k) (_hρ : 0 < ρ),
      (∀ θ ∈ closedBall center Z.r, xNorm 6 (energyData c (Z.z θ)) < d) →
      ∀ ε > (0:ℝ), ∀ᶠ N : ℕ in atTop,
        let K := k*(N:ℝ)^(25/24 : ℝ)
        let r := ρ/(N:ℝ)
        ∀ (y p : Space3), J.lo ≤ ‖y‖ → ‖y‖ ≤ b → b-‖y‖ ≤ C/(N:ℝ) →
        ‖p‖ = K → ⟪y,p⟫_ℝ = 0 → (hr : 0 < r) →
        (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χrim.rOut < ‖q‖) →
        let f := pilotRimNormalize (pilotRimTensor χrim y p hr K hAnn)
        ∀ θ ∈ closedBall center Z.r, ∀ i : Fin 6, i.val < 2 →
        let A := fun t : ℝ => (Z.A θ).lapse (0,t) / (Z.A θ).ψ (0,t)^6
        let B := fun t : ℝ => (Z.A θ).lapse (0,t) * (Z.A θ).ψ (0,t)^2
        let q := coordinates 2 (toEnergy c (pilotChosenRimAxis c i K f))
        let y₀ := coordinates 2 (energyData c (Z.z θ))
        let main := if i = 0 then
          (∫ q, A ‖q‖ * (∑ j : Axis, pilotRimDensity (sliceD j (f,0)) q))/K^2
          else (∫ q, B ‖q‖ * pilotRimDensity (f,0) q)
        |fderiv ℝ (fderiv ℝ F.base.e) y₀ q q/(c.hbar*K) - main| ≤ ε := by
  obtain ⟨d₁,hd₁,hPos⟩ := SeedBox.pilotRimShell_configuration F.base hLift hRadius
  obtain ⟨d₂,hd₂,hMom⟩ := SeedBox.pilotRimShell_momentum F.base hLift hRadius
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,?_⟩
  intro χ hχ b center Z C₀ V I hI J χrim k ρ C hk hρ hSize ε hε
  filter_upwards [hPos Z hτ V hI J χrim (C := C) hk hρ
    (fun θ hθ => (hSize θ hθ).trans_le (min_le_left _ _)) ε hε,
    hMom Z hτ (fun θ hθ => (hSize θ hθ).trans_le (min_le_right _ _)) J χrim hk hρ ε hε]
    with N hPosN hMomN
  intro K r y p hy hb hMargin hp hTan hr hAnn f θ hθ i _
  by_cases hi : i = 0
  · subst i
    simpa using hPosN y p hy hb hMargin hp hTan hr hAnn θ hθ
  · simpa only [hi,ite_false] using hMomN y p hy hb hp hTan hr hAnn θ hθ i hi

end QG.Scalar.Measurements.Stations
