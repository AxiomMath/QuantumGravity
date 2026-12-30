import QG.Scalar.Geometry.ForwardRates.ForwardFourNativeADM
import QG.Scalar.Geometry.ForwardRates.ForwardFourTaylorRows
import QG.Scalar.Geometry.ForwardRates.ForwardFourFrozenOverlap
import QG.Scalar.Geometry.ForwardRates.ForwardFourPrimalBounds
import QG.Scalar.Geometry.MassVariation.MixedGraphRegularity

/-! Readout of the order-three native ADM rows on the actual buffered
flow under the lower free and frozen primal acceptance tests. -/

noncomputable section
open Set Metric MeasureTheory
namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry
open scoped ENNReal BoundedContinuousFunction
open private regularPoint_of_auxiliary_two from QG.Scalar.Geometry.MassVariation.MassRayFrozenPrimalSecant
open private baseRates_continuous from QG.Scalar.Geometry.Dirichlet.PerturbAction
open private phaseFourAuxiliary_zero from QG.Scalar.Geometry.ForwardRates.ForwardFourDeterminant

private abbrev SpatialL2 := Lp ℝ 2 (volume : Measure Space3)

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

private theorem phaseFour_regular_of_close
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) :
    ∃ e > (0 : ℝ), ∀ t (Y : Amp) (z : StrongPhaseFourParameter),
      SmoothEnergy Y → (∀ x, 0 < 1 + (phaseFourAuxiliary (A.a t) z).2.1 x) →
      (∀ x, ‖(baseDensityValues units Y (phaseFourAuxiliary (A.a t) z) x).coords -
        (baseDensityValues units (A.y t) (A.a t) x).coords‖ < e) →
      Energy.RegularPoint units Y (phaseFourAuxiliary (A.a t) z) := by
  obtain ⟨d, hd, hmetric⟩ := small_metric_bounds
  refine ⟨d, hd, fun t Y z hY hLapse hNear => ?_⟩
  obtain ⟨hScalar,_,_,hφ,_,hstat,_⟩ := A.lift t
  let ψ (x : Space3) := conf (A.D t) ‖x‖
  have hψ (x : Space3) : 1 ≤ ψ x :=
    regularSolve_conformal_ge_one (regularSolve_toAmp_of_represents (A.lift t)) x
  obtain ⟨hCentreMetric,_,_,_⟩ := conformal_stationary_geometry hstat hScalar
    (fun x => (hφ x).1) (fun x => Real.sqrt_nonneg _)
  let b := phaseFourAuxiliary (A.a t) z
  have hSmooth : ∀ f ∈ auxFields b, ContDiff ℝ 2 f :=
    fun _ hf => phaseFourAuxiliary_contDiff_two (fun f hf => (hstat.regular f hf).1 2) z hf
  apply regularPoint_of_auxiliary_two hY hSmooth
  intro x
  refine ⟨?_, hLapse x⟩
  let V := (baseDensityValues units Y b x).coords -
    (baseDensityValues units (A.y t) (A.a t) x).coords
  let M := spatialMetric units Y b x
  let N : Mat3 := (ψ x ^ 4)⁻¹ • M
  have hp : 0 < ψ x ^ 4 := pow_pos (zero_lt_one.trans_le (hψ x)) 4
  have hLower : 1 ≤ ψ x ^ 4 := one_le_pow₀ (hψ x)
  have hP : spatialMetric units (A.y t) (A.a t) x = (ψ x ^ 4) • (1 : Mat3) := by
    rw [hCentreMetric]
    rfl
  have hSym : M.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [M, spatialMetric, Matrix.of_apply]
    rw [(Energy.tensor_fields_symm hY i j).1, show kr i j = kr j i by simp [kr, eq_comm]]
  have hn (i j : Axis) : ‖N i j - kr i j‖ < d := by
    have hent : ‖M i j - spatialMetric units (A.y t) (A.a t) x i j‖ < d := by
      change ‖V.1 i j‖ < d
      exact ((norm_le_pi_norm (V.1 i) j).trans
        ((norm_le_pi_norm V.1 i).trans (norm_fst_le V))).trans_lt (hNear x)
    rw [hP, Matrix.smul_apply, Matrix.one_apply, ← kr] at hent
    have heq : N i j - kr i j =
        (ψ x ^ 4)⁻¹ * (M i j - ψ x ^ 4 * kr i j) := by
      change (ψ x ^ 4)⁻¹ * M i j - kr i j = _
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    rw [heq, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), ← div_eq_inv_mul]
    exact (div_lt_iff₀ hp).mpr (hent.trans_le (le_mul_of_one_le_right hd.le hLower))
  have hNm : N.PosDef := by
    have h := (hmetric N (hSym.smul _) hn).1.add
      (Matrix.PosDef.one.smul (by norm_num : 0 < (2 : ℝ)⁻¹))
    simpa only [sub_add_cancel] using h
  simpa only [N, smul_smul, mul_inv_cancel₀ hp.ne', one_smul] using hNm.smul hp

private theorem phaseFour_rates_continuous {Y : Amp} (hY : SmoothEnergy Y)
    {a : Aux} (hReg : Energy.RegularPoint units Y a)
    (hAux : ∀ f ∈ auxFields a, ContDiff ℝ 2 f) :
    Continuous (fun x => (baseDensityRates units Y a x).coords) := by
  obtain ⟨hM,hP,hPi,hPhi,hN,hShift⟩ := baseRates_continuous hReg hY hAux
  exact (continuous_pi fun k => continuous_pi fun i => continuous_pi fun j => hM k i j).prodMk
    ((continuous_pi fun i => continuous_pi fun j => hP i j).prodMk
      (hPi.prodMk ((continuous_pi hPhi).prodMk ((continuous_pi hN).prodMk
        (continuous_pi fun i => continuous_pi fun j => hShift i j)))))

/-- At each date passing the lower free and physical primal tests, the
same completed order-four stationary graph supplies the actual buffered
auxiliary fields and the literal projected ADM rows through three
ordered spatial derivatives. -/
theorem radial_forward_buffered_orderFour_nativeADM_of_primal_test
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (hc : Convex ℝ K) :
    ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∃ q > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∃ Z : K → Phase → AuxiliarySlot → ScalarCompletion 4,
      ∃ F : K → Phase → RadialEnergySlot 3 → SpatialL2,
        UniformFrechetBounds 2 (ball 0 r) Z ∧ (∀ t, Z t 0 = 0) ∧
        UniformFrechetBounds 2 (ball 0 r) F ∧
        ∀ t₀ ∈ K, ∀ Y₀, admissible (A.y t₀) ε Y₀ →
          let Y (t : ℝ) := A.flow t₀ t Y₀
          let b (t : ℝ) := A.solve t (Y t)
          let test (t : ℝ) := forwardPrimalTest (Y t) (A.y t) (b t) (A.a t)
          ContinuousOn test K ∧
          ∀ t : K, test t < q →
            let p := coordinates 4 (Y t - A.y t)
            p ∈ ball (0 : Phase) r →
              phaseFourAuxiliary (A.a t) (p,Z t p) = b t ∧
                PhaseFourNativeADMRows (F t p) (Y t) (b t) ∧
                PhaseFourNativeTensorBound C (Y t) (b t) := by
  classical
  obtain ⟨_,_,r₀,hr₀,ρ,hρ,_,_,G,Z,_,hZ,hZero,hClosed,_,hWeak⟩ :=
    radial_forward_orderFour_stationary_graph_uniform A hK
  obtain ⟨s,hs,V,C,hC,hV,hRead⟩ := continuation_phaseFour_nativeADM_uniform A hK 2
  obtain ⟨ε₁,hε₁,q,hq,hOverlap⟩ := radial_forward_buffered_orderFour_overlap_of_primal_test A hK hc
  obtain ⟨I,_,_,hKI,_,_,_,d,hd,ε₂,hε₂,_,⟨B,hBranch⟩,_,_,hMove⟩ := A.moves K hK
  obtain ⟨l,hl,hLapse⟩ := radial_lapse_floor_on_compact A hK
  obtain ⟨m,hm,hReg⟩ := phaseFour_regular_of_close A
  obtain ⟨Cv,hCv,hVal⟩ := phaseFour_physical_values_difference_le
  obtain ⟨Ck,hCk,hRate⟩ := phaseFour_physical_rates_difference_le
  obtain ⟨S,hS,hBound⟩ := hZ.bounds
  have hLip (t : K) : LipschitzOnWith ⟨S,hS⟩ (Z t) (ball 0 r₀) := by
    apply (convex_ball (0 : Phase) r₀).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · exact fun x hx => ((hZ.smooth t).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by decide)
    · intro x hx
      have h := hBound t x hx 1 (by decide)
      rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx, norm_iteratedFDeriv_one] at h
      exact h
  let R := min s (min (min l (min m q) / (Cv+1)) (q / (Ck+1)))
  have hR : 0 < R := lt_min hs (lt_min (div_pos (lt_min hl (lt_min hm hq)) (by positivity))
    (div_pos hq (by positivity)))
  have hRv : R ≤ min l (min m q) / (Cv+1) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hRk : R ≤ q / (Ck+1) := (min_le_right _ _).trans (min_le_right _ _)
  let r := min r₀ (R / (S+1))
  have hr : 0 < r := lt_min hr₀ (div_pos hR (by positivity))
  have hr₁ : r ≤ r₀ := min_le_left _ _
  have hMap (t : K) (p : Phase) (hp : p ∈ ball (0 : Phase) r) :
      ‖(p, Z t p)‖ < R := by
    have hb := hLip t |>.dist_le_mul p (ball_subset_ball hr₁ hp) 0 (mem_ball_self hr₀)
    rw [hZero, dist_zero_right, dist_zero_right] at hb
    change ‖Z t p‖ ≤ S * ‖p‖ at hb
    have hp' := mem_ball_zero_iff.mp hp
    have hPrice : ‖p‖ * (S+1) < R :=
      (lt_div_iff₀ (by positivity : 0 < S+1)).mp (hp'.trans_le (min_le_right _ _))
    rw [Prod.norm_def, max_lt_iff]
    exact ⟨by nlinarith [norm_nonneg p], by nlinarith [norm_nonneg p]⟩
  have hZr : UniformFrechetBounds 2 (ball 0 r) Z := by
    refine ⟨fun t => (hZ.smooth t).mono (ball_subset_ball hr₁), S,hS,?_⟩
    intro t x hx k hk
    have hx₀ := ball_subset_ball hr₁ hx
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx]
    have h := hBound t x hx₀ k hk
    rwa [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx₀] at h
  let F (t : K) (p : Phase) := V t (p, Z t p)
  have hF : UniformFrechetBounds 2 (ball 0 r) F :=
    hZr.graph.comp_family hV isOpen_ball.uniqueDiffOn isOpen_ball.uniqueDiffOn
      (fun t _ hp => mem_ball_zero_iff.mpr ((hMap t _ hp).trans_le (min_le_left _ _)))
  refine ⟨min ε₁ ε₂,lt_min hε₁ hε₂,r,hr,q,hq,C,hC,Z,F,hZr,hZero,hF,fun t₀ ht₀ Y₀ hY₀ => ?_⟩
  let Y (t : ℝ) := A.flow t₀ t Y₀
  let b (t : ℝ) := A.solve t (Y t)
  let test (t : ℝ) := forwardPrimalTest (Y t) (A.y t) (b t) (A.a t)
  have hY₁ : admissible (A.y t₀) ε₁ Y₀ := ⟨hY₀.1,hY₀.2.trans_le (min_le_left _ _)⟩
  have hY₂ : admissible (A.y t₀) ε₂ Y₀ := ⟨hY₀.1,hY₀.2.trans_le (min_le_right _ _)⟩
  have hSlab := ((hMove t₀ ht₀).2.2.2.1 Y₀ hY₂).2
  obtain ⟨hTest,hCompare⟩ := hOverlap t₀ ht₀ Y₀ hY₁
  refine ⟨hTest,?_⟩
  intro t hsmall p hp
  let y := A.y t
  let a := A.a t
  let z := (p,Z t p)
  let c := phaseFourAuxiliary a z
  have hy := (A.lift t).2.1
  have hY := (hSlab.2 t (hKI t.2)).1.1
  have ha : Energy.Stationary units y 0 a := (A.lift t).2.2.2.2.2.1
  have hb : Energy.Stationary units (Y t) 0 (b t) := (hSlab.2 t (hKI t.2)).2.1
  have hA (g : Function3) (hg : g ∈ auxFields a) : ContDiff ℝ 2 g := (ha.regular g hg).1 2
  have hAux (g : Function3) (hg : g ∈ auxFields c) : ContDiff ℝ 2 g :=
    phaseFourAuxiliary_contDiff_two hA z hg
  have hCoord : coordinates 4 y + p = coordinates 4 (Y t) := by
    change coordinates 4 y + coordinates 4 (Y t - y) = coordinates 4 (Y t)
    rw [coordinates_sub (hY 4) (hy 4)]
    abel
  have hParam : ‖z‖ < R := hMap t p hp
  have hValPrice : Cv * ‖z‖ < min l (min m q) := by
    have hh := (lt_div_iff₀ (by positivity : 0 < Cv+1)).mp (hParam.trans_le hRv)
    nlinarith only [hh,norm_nonneg z]
  have hValNear (x : Space3) :
      ‖(baseDensityValues units (Y t) c x).coords - (baseDensityValues units y a x).coords‖ <
        min l (min m q) :=
    (hVal hy hY (continuation_centre_value_spatialJetMemLp A t) z hCoord x).trans_lt hValPrice
  have hN (x : Space3) : 0 < 1 + c.2.1 x := by
    have h := (hValNear x).trans_le (min_le_left _ _)
    have hN : ‖c.2.1 x - a.2.1 x‖ < l :=
      ((norm_fst_le _).trans (norm_snd_le
        ((baseDensityValues units (Y t) c x).coords - (baseDensityValues units y a x).coords))).trans_lt h
    rw [Real.norm_eq_abs] at hN
    linarith [(abs_lt.mp hN).1, hLapse t t.2 x]
  have hcReg := hReg t (Y t) z hY hN
    (fun x => (hValNear x).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hCZero : ∀ w : TestAux, compactAux w →
      weakVariation units (Y t) c (testAux w) = 0 :=
    (hWeak t p (ball_subset_ball hr₁ hp) (Z t p) (hClosed t p (ball_subset_ball hr₁ hp))
      (Y t) hY hCoord).mp rfl
  have hD₀ : MemLp (fun x => (baseDensityRates units y a x).coords) 3 volume :=
    (continuation_centre_rate_spatialJetMemLp A t).memLp []
  have hCoord₀ : coordinates 4 y + (0 : StrongPhaseFourParameter).1 = coordinates 4 y := by simp
  have hCD := phaseFour_rates_continuous hY hcReg hAux
  have hAD := phaseFour_rates_continuous hy (Energy.regularPoint_of_stationary ha hy) hA
  obtain ⟨hDLp,_,hDPrice⟩ :=
    hRate y (Y t) y a hy hY hy hA hD₀ z 0 hCoord hCoord₀ hCD
      (by simpa only [phaseFourAuxiliary_zero] using hAD)
  rw [phaseFourAuxiliary_zero, sub_zero] at hDPrice
  have hDN :
      lpNorm ((fun x => (baseDensityRates units (Y t) c x).coords) -
        fun x => (baseDensityRates units y a x).coords) 3 volume < q := by
    apply hDPrice.trans_lt
    have hh := (lt_div_iff₀ (by positivity : 0 < Ck+1)).mp (hParam.trans_le hRk)
    nlinarith only [hh,norm_nonneg z]
  choose u _ hu using fun q =>
    radial_chart_auxiliary_representative (s := 2) (j := 6) (by decide)
      (hBranch t (hKI t.2)) hy (by simpa only [sub_self, xNorm_zero] using hd) q
  let f (q : AuxiliarySlot) := u q + Z t p q
  have hf (q : AuxiliarySlot) (x : Space3) : dirichletValue 2 (f q) x = auxiliarySlot c q x := by
    change dirichletValue 2 (u q + Z t p q) x = auxiliarySlot (phaseFourAuxiliary a z) q x
    rw [map_add, BoundedContinuousFunction.add_apply, hu q x, phaseFourAuxiliary_slot,
      fourAuxiliaryIncrement_slot, Pi.add_apply]
    rw [(hBranch t (hKI t.2)).1]
  have hEq : c = b t :=
    hCompare t t.2 c f hcReg hAux hCZero hf
      (fun x => (hValNear x).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      (hDLp.sub hD₀) hDN hsmall
  have hSmooth : PhaseFourSmoothAuxiliary z := by
    intro q k
    rw [show auxiliarySlot (fourAuxiliaryIncrement z.2) q =
      auxiliarySlot (b t) q - auxiliarySlot a q from ?_]
    · exact ((hb.regular _ (auxiliarySlot_mem _ q)).1 k).sub ((ha.regular _ (auxiliarySlot_mem _ q)).1 k)
    · have e := congrArg (fun v => auxiliarySlot v q) hEq
      change auxiliarySlot (phaseFourAuxiliary a z) q = _ at e
      rw [phaseFourAuxiliary_slot] at e
      rw [← e]
      abel
  refine ⟨hEq, ?_⟩
  change PhaseFourNativeADMRows (V t z) (Y t) (b t) ∧ PhaseFourNativeTensorBound C (Y t) (b t)
  rw [← hEq]
  exact hRead t z (mem_ball_zero_iff.mpr (hParam.trans_le (min_le_left _ _))) hSmooth _ hY hCoord

end QG.Scalar.Geometry.Dirichlet
