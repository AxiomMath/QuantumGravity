import QG.Scalar.Fields.Slices.SliceAuxiliaryLoadBase
import QG.Scalar.Geometry.Dirichlet.ResidualLinear
import QG.Scalar.Geometry.Dirichlet.FieldResidual
import QG.Scalar.Geometry.Dirichlet.DirichletRiesz
import QG.Scalar.Geometry.Dirichlet.TranslationLaw

/-! Recover the adjoint auxiliary Hessian solution from the actual strong residual. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ContDiff
namespace QG.Scalar.Fields
open ScalarModel QG.Geometry Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

private local instance auxiliaryNormed : NormedAddCommGroup (Auxiliary 2) := inferInstance
private local instance auxiliarySpace : NormedSpace ℝ (Auxiliary 2) := inferInstance
private local instance sliceLoadNormed : NormedAddCommGroup Load := inferInstance
private local instance sliceLoadSpace : NormedSpace ℝ Load := inferInstance

private theorem continuous_ellipticAux : Continuous ellipticAux := by
  have hc : Continuous (fun b : Test => ellipticTest b) := by
    unfold ellipticTest
    fun_prop
  unfold ellipticAux
  exact ((hc.comp (continuous_fst.comp continuous_fst)).prodMk
    (continuous_pi fun i => hc.comp ((continuous_apply i).comp (continuous_snd.comp continuous_fst)))).prodMk
    ((hc.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_pi fun i => hc.comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd))))

private theorem dense_ellipticCompactAux : DenseRange
    (fun b : {b : TestAux // compactAux b} => includeAux 2 (ellipticAux b.val)) :=
  (dense_aux 2).comp
    (ellipticAux_surjective.denseRange.comp dense_compactAux continuous_ellipticAux) (includeAux 2).continuous

private theorem sliceStrongResidual_rightInverse_near {c : Constants}
    {F : FieldInput → Load} (hF : AnalyticAt ℝ F 0)
    (hflat : ∀ a b : TestAux, fderiv ℝ F 0 (0,includeAux 2 a) (includeAux 2 b) =
      ∑ i : Orders 2, hilbertForm c (differentiate (List.ofFn i.2) a)
        (differentiate (List.ofFn i.2) b)) :
    ∃ A : FieldInput → (Auxiliary 2 →L[ℝ] Auxiliary 2),
      ∀ᶠ p in 𝓝 (0 : FieldInput), ContDiffAt ℝ ∞ A p ∧
        (∀ S : Load, fderiv ℝ F p (0,A p (flatInverse c 2 S)) = S) ∧
        ∀ u : Auxiliary 2, A p (flatInverse c 2 (fderiv ℝ F p (0,u))) = u := by
  let R := ContinuousLinearMap.inr ℝ Phase (Auxiliary 2)
  let N (p : FieldInput) := (flatInverse c 2).comp ((fderiv ℝ F p).comp R)
  have hN {p : FieldInput} (hp : AnalyticAt ℝ F p) : ContinuousAt N p := by
    have hR : ContinuousAt (fun _ : FieldInput => R) p := continuousAt_const
    have hC : ContinuousAt (fun _ : FieldInput => flatInverse c 2) p := continuousAt_const
    exact hC.clm_comp (hp.fderiv.continuousAt.clm_comp hR)
  have hN0 : N 0 = 1 := by
    apply ContinuousLinearMap.ext
    intro a
    exact (dense_aux 2).induction_on a (isClosed_eq (N 0).continuous continuous_id) fun b =>
      (flatInverse_iff c _ _).mpr fun d => (hflat b d).trans (flatOperator_test c 2 b d).symm
  have hI : (N 0).IsInvertible := by
    rw [hN0]
    exact ⟨ContinuousLinearEquiv.refl ℝ (Auxiliary 2), rfl⟩
  let A (p : FieldInput) : Auxiliary 2 →L[ℝ] Auxiliary 2 := (N p).inverse
  have hInv : ∀ᶠ p in 𝓝 0, (N p).IsInvertible :=
    (hN hF).eventually hI.eventually_nhds
  refine ⟨A, ?_⟩
  filter_upwards [hInv, hF.eventually_analyticAt] with p hp hFp
  have hNc : ContDiffAt ℝ ∞ N p := by
    have hR : ContDiffAt ℝ ∞ (fun _ : FieldInput => R) p := contDiffAt_const
    have hC : ContDiffAt ℝ ∞ (fun _ : FieldInput => flatInverse c 2) p := contDiffAt_const
    exact hC.clm_comp (hFp.fderiv.contDiffAt.clm_comp hR)
  have hAc : ContDiffAt ℝ ∞ A p :=
    (hp.contDiffAt_map_inverse (n := ∞)).comp p hNc
  refine ⟨hAc, ?_, ?_⟩
  · intro S
    have h : flatInverse c 2 (fderiv ℝ F p (0,A p (flatInverse c 2 S))) = flatInverse c 2 S := by
      change N p ((N p).inverse (flatInverse c 2 S)) = _
      obtain ⟨U, hU⟩ := hp
      rw [← hU, ContinuousLinearMap.inverse_equiv]
      exact U.apply_symm_apply _
    apply sub_eq_zero.mp
    apply (flatInverse_zero_iff c _).mp
    rw [map_sub, h, sub_self]
  · intro u
    change (N p).inverse (N p u) = u
    obtain ⟨U, hU⟩ := hp
    rw [← hU, ContinuousLinearMap.inverse_equiv]
    exact U.symm_apply_apply _

private theorem ellipticAux_shift (x : Space3) (b : TestAux) :
    ellipticAux (shiftTestAux x b) = shiftTestAux x (ellipticAux b) := by
  have hd (i : Axis) (f : Test) : testD i (shiftTest x f) = shiftTest x (testD i f) := by
    ext r
    simp only [testD_apply, shiftTest_apply]
    unfold partialD
    rw [show ⇑(shiftTest x f) = (fun z => f (z+x)) from funext (shiftTest_apply x f),
      fderiv_comp_add_right]
  have hl (f : Test) : testLap (shiftTest x f) = shiftTest x (testLap f) := by
    simp only [testLap, sum_apply, ContinuousLinearMap.comp_apply, hd, map_sum]
  have he (f : Test) : ellipticTest (shiftTest x f) = shiftTest x (ellipticTest f) := by
    simp only [ellipticTest, hl, map_add, map_sub]
  obtain ⟨⟨u,v⟩,w,z⟩ := b
  simp only [ellipticAux, shiftTestAux, he]

private theorem sliceResidual_auxiliary_translate {c : Constants} {F : FieldInput → Load} {R : ℝ}
    (hrep : ∀ y p, SmoothEnergy y → xNorm 2 y + ‖p‖ < R → ∀ b : TestAux,
      F (coordinates 2 y,p) (includeAux 2 b) =
        weakVariation c y (realizeAux p) (testAux (ellipticAux b)))
    {y : Amp} (hy : SmoothEnergy y) {p : Auxiliary 2} (hp : xNorm 2 y + ‖p‖ < R)
    (x : Space3) {S S' : Load}
    (hS : ∀ u : Auxiliary 2, S' u = S (auxShift (-x) u))
    (hF : AnalyticAt ℝ F (coordinates 2 y,p))
    (hF' : AnalyticAt ℝ F (coordinates 2 (DS.translate (-x) y),auxShift x p))
    (a : Auxiliary 2) (ha : fderiv ℝ F (coordinates 2 y,p) (0,a) = S) :
    fderiv ℝ F (coordinates 2 (DS.translate (-x) y),auxShift x p) (0,auxShift x a) = S' := by
  let Y := coordinates 2 y
  let X := coordinates 2 (DS.translate (-x) y)
  let l (s : ℝ) : FieldInput := (Y,p + s • a)
  let m (s : ℝ) : FieldInput := (X,auxShift x p + s • auxShift x a)
  have hl : HasDerivAt l ((0,a) : FieldInput) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) Y).prodMk
      (((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add p)
    simpa only [one_smul] using h
  have hm : HasDerivAt m ((0,auxShift x a) : FieldInput) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) X).prodMk
      (((hasDerivAt_id' (0 : ℝ)).smul_const (auxShift x a)).const_add (auxShift x p))
    simpa only [one_smul] using h
  have hl₀ : l 0 = (Y,p) := by simp [l]
  have hm₀ : m 0 = (X,auxShift x p) := by simp [m]
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, xNorm 2 y + ‖p + s • a‖ < R := by
    have hc : Continuous (fun s : ℝ => xNorm 2 y + ‖p + s • a‖) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hp))
  apply ContinuousLinearMap.ext
  intro u
  apply (congrFun ((dense_aux 2).equalizer
    (fderiv ℝ F (X,auxShift x p) (0,auxShift x a)).continuous S'.continuous ?_) u)
  funext b
  let b' := shiftTestAux (-x) b
  have he : (fun s => F (l s) (includeAux 2 b')) =ᶠ[𝓝 (0 : ℝ)]
      fun s => F (m s) (includeAux 2 b) := by
    filter_upwards [hnear] with s hs
    have hs' : xNorm 2 (DS.translate (-x) y) + ‖auxShift x (p + s • a)‖ < R := by
      rwa [xNorm_translate, (auxShift x).norm_map]
    have eq₁ : shiftAuxFields x (testAux (ellipticAux b')) = testAux (ellipticAux b) := by
      rw [← testAux_shiftTestAux, show b' = shiftTestAux (-x) b from rfl, ellipticAux_shift,
        shiftTestAux_cancel_neg]
    have eq₂ : m s = (X,auxShift x (p + s • a)) := by simp [m]
    rw [show l s = (coordinates 2 y,p+s • a) from rfl, eq₂,
      hrep _ _ hy hs, hrep _ _ (smoothEnergy_translate hy (-x)) hs', realizeAux_shift, ← eq₁]
    exact (weakVariation_shift c y _ _ x).symm
  have hd₁ := (hF.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hl hl₀.symm).clm_apply (hasDerivAt_const (0 : ℝ) (includeAux 2 b'))
  have hd₂ := (hF'.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hm hm₀.symm).clm_apply (hasDerivAt_const (0 : ℝ) (includeAux 2 b))
  rw [map_zero, add_zero] at hd₁ hd₂
  rw [ha] at hd₁
  change fderiv ℝ F (X,auxShift x p) (0,auxShift x a) (includeAux 2 b) =
    S' (includeAux 2 b)
  rw [hS, auxShift_test]
  exact (hd₂.congr_of_eventuallyEq he).unique hd₁


private theorem sliceAuxAction_fderiv_eq_weak {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hys : SmoothEnergy y) {p : Auxiliary 2}
    (hp : xNorm 2 y + ‖p‖ < 2 * B.radius)
    (hps : ∀ f ∈ auxFields (realizeAux p), ∀ n : ℕ, ContDiff ℝ n f)
    (hr : Canonical.Energy.RegularPoint c y (realizeAux p))
    (hf : Canonical.Energy.finite c y 0 (realizeAux p))
    {b : TestAux} (hb : compactAux b) :
    fderiv ℝ B.A (coordinates 2 y,p) (0,includeAux 2 b) =
      weakVariation c y (realizeAux p) (testAux b) := by
  let q := coordinates 2 y
  let u := includeAux 2 b
  let U : FieldInput := (0,u)
  let P : FieldInput := (q,p)
  let line := fun s : ℝ => P + s • U
  have hP : P ∈ Metric.ball 0 (2 * B.radius) := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact (max_le ((coordinates_norm_le_xNorm (hys 2)).trans
      (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_left (xNorm_nonneg 2 y))).trans_lt hp
  have hA := (B.action_analytic P hP).differentiableAt.hasFDerivAt
  have hline : HasDerivAt line U 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const U).const_add P
    rwa [one_smul] at h
  have h0 : line 0 = P := by simp [line]
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, xNorm 2 y + ‖p + s • u‖ < 2 * B.radius := by
    have hc : Continuous (fun s : ℝ => xNorm 2 y + ‖p + s • u‖) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hp))
  have he : (fun s => Canonical.Energy.action c y 0 (realizeAux p + s • testAux b)) =ᶠ[𝓝 0]
      (B.A ∘ line) := by
    filter_upwards [hsmall] with s hs
    have hcoords : line s = (q,p + s • u) := by
      apply Prod.ext
      · change q + s • (0 : Phase) = q
        simp
      · rfl
    have hreal : realizeAux (p + s • u) = realizeAux p + s • testAux b := by
      rw [realizeAux_line, show realizeAux u = testAux b from realizeAux_test b]
    have hsm : ∀ f ∈ auxFields (realizeAux (p + s • u)), ∀ n : ℕ, ContDiff ℝ n f := by
      rw [hreal]
      exact auxFields_line_smooth hps hb s
    change _ = B.A (line s)
    rw [hcoords, B.action_recovery y _ hys hs hsm, hreal]
  exact ((hA.comp_hasDerivAt_of_eq (0 : ℝ) hline h0.symm).congr_of_eventuallyEq he).unique
    (zeroSource_action_hasDerivAt_weakVariation hr hys hps hf hb)

/-- The compact-test adjoint is supplied by one smooth family of bounded
operators on the strong auxiliary dual, on a source-independent ball. -/
theorem stationarySlice_aux_adjoint_smooth_family {c : Constants} (B : StationaryEnergy c) :
    ∃ r > 0, r ≤ B.radius ∧ ∃ A : Phase → (Auxiliary 2 →L[ℝ] Auxiliary 2),
      ContDiffOn ℝ ∞ A (Metric.ball 0 r) ∧
      (∀ {y : Amp}, inBall r y → SmoothEnergy y →
      ∀ x : Space3, ∀ S S' : Load, (∀ u : Auxiliary 2, S' u = S (auxShift (-x) u)) →
        A (coordinates 2 (DS.translate (-x) y)) (flatInverse c 2 S') =
          auxShift x (A (coordinates 2 y) (flatInverse c 2 S))) ∧
      ∀ {y : Amp}, inBall r y → SmoothEnergy y →
      ∀ (L : FieldInput →L[ℝ] ℝ) (S : Load),
      (∀ b : TestAux, S (includeAux 2 b) = L (0,includeAux 2 (ellipticAux b))) →
      ∀ u : Auxiliary 2, fderiv ℝ (fderiv ℝ B.A) (coordinates 2 y,B.w (coordinates 2 y))
          (0,u) (0,A (coordinates 2 y) (flatInverse c 2 S)) = L (0,u) := by
  obtain ⟨F,hF,_,hF0,ε,hε,hFrep⟩ := representedResidual c
  obtain ⟨η,hη,hregular⟩ := realizeAux_regularPoint c
  obtain ⟨β,hβ,hfinite⟩ := realizeAux_finite c
  let σ := min (min ε η) (min β (2 * B.radius))
  have hσ : 0 < σ := lt_min (lt_min hε hη) (lt_min hβ (by positivity [B.positive]))
  have hσe : σ ≤ ε := (min_le_left ..).trans (min_le_left ..)
  have hσn : σ ≤ η := (min_le_left ..).trans (min_le_right ..)
  have hσb : σ ≤ β := (min_le_right ..).trans (min_le_left ..)
  have hσA : σ ≤ 2 * B.radius := (min_le_right ..).trans (min_le_right ..)
  have hD0 := residualLinearization c F hF0 0
  obtain ⟨A, hInv⟩ := sliceStrongResidual_rightInverse_near hF hD0
  let graph (p : Phase) : FieldInput := (p,B.w p)
  have hw := B.graph_analytic 0 (Metric.mem_ball_self B.positive)
  have hg : Tendsto graph (𝓝 0) (𝓝 0) := by
    have h := (analyticAt_id.prod hw).continuousAt.tendsto
    simpa only [graph, id_eq, B.graph_zero, Prod.mk_zero_zero] using h
  obtain ⟨d,hd,hN⟩ := Metric.eventually_nhds_iff.mp
    (((hg.eventually (hF.eventually_analyticAt.and hInv))).and
      (hw.continuousAt.norm.tendsto.eventually_lt_const
        (show ‖B.w 0‖ < σ / 2 by simpa only [B.graph_zero,norm_zero] using half_pos hσ)))
  let r := min B.radius (min d (σ / 2))
  have hr : 0 < r := lt_min B.positive (lt_min hd (half_pos hσ))
  refine ⟨r, hr, min_le_left .., A ∘ graph, ?_, ?_, ?_⟩
  · intro q hq
    have hqR : dist q 0 < r := hq
    have hqd := hqR.trans_le ((min_le_right ..).trans (min_le_left ..))
    have hqB : q ∈ Metric.ball 0 B.radius := hqR.trans_le (min_le_left ..)
    have hgc : ContDiffAt ℝ ∞ graph q :=
      contDiffAt_id.prodMk (B.graph_analytic q hqB).contDiffAt
    exact (((hN hqd).1.2.1).comp q hgc).contDiffWithinAt
  · intro y hy hys x S S' hS
    let z := DS.translate (-x) y
    let q := coordinates 2 y
    let q' := coordinates 2 z
    let p := B.w q
    let a := A (graph q) (flatInverse c 2 S)
    have hz : inBall r z := ⟨X_translate hy.1 _, by rw [xNorm_translate]; exact hy.2⟩
    have hball {v : Amp} (hv : inBall r v) : dist (coordinates 2 v) 0 < d := by
      rw [dist_zero_right]
      exact (coordinates_norm_le_xNorm hv.1).trans_lt
        (hv.2.trans_le ((min_le_right ..).trans (min_le_left ..)))
    obtain ⟨⟨hFq,_,hSolve,_⟩,hp⟩ := hN (hball hy)
    obtain ⟨⟨hFq',_,_,hUnique⟩,_⟩ := hN (hball hz)
    have htranslate : B.w q' = auxShift x p :=
      B.graph_translate ⟨hy.1,hy.2.trans_le (min_le_left ..)⟩ x
    have hsmall : xNorm 2 y + ‖p‖ < ε :=
      ((add_lt_add (hy.2.trans_le ((min_le_right ..).trans (min_le_right ..))) hp).trans_eq
        (add_halves σ)).trans_le hσe
    have hF' : AnalyticAt ℝ F (q',auxShift x p) := by
      rw [← htranslate]
      exact hFq'
    have he := sliceResidual_auxiliary_translate hFrep hys hsmall x hS hFq hF' a (hSolve S)
    rw [← htranslate] at he
    change A (graph q') (flatInverse c 2 S') = auxShift x a
    rw [← he]
    exact hUnique _
  intro y hy hys L S hS u
  let q := coordinates 2 y
  let p := B.w q
  let P := graph q
  let H := fderiv ℝ (fderiv ℝ B.A) P
  have hq : dist q 0 < d := by
    rw [dist_zero_right]
    exact (coordinates_norm_le_xNorm hy.1).trans_lt
      (hy.2.trans_le ((min_le_right ..).trans (min_le_left ..)))
  obtain ⟨⟨hFP,_,hSolve,_⟩,hp⟩ := hN hq
  have hsmall : xNorm 2 y + ‖p‖ < σ := (add_lt_add
    (hy.2.trans_le ((min_le_right ..).trans (min_le_right ..))) hp).trans_eq (add_halves σ)
  have hstat := (B.constrained y ⟨hy.1,hy.2.trans_le (min_le_left ..)⟩ hys).1
  have hps (f : Function3) (hf : f ∈ auxFields (realizeAux p)) : ∀ n : ℕ, ContDiff ℝ n f :=
    (hstat.regular f hf).1
  have hP : P ∈ Metric.ball 0 (2 * B.radius) := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact (max_le ((coordinates_norm_le_xNorm hy.1).trans
      (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_left (xNorm_nonneg 2 y))).trans_lt (hsmall.trans_le hσA)
  have hA₂ : ContDiffAt ℝ 2 B.A P := (B.action_analytic P hP).contDiffAt
  have hA₁ : ContDiffAt ℝ 1 (fderiv ℝ B.A) P := hA₂.fderiv_right le_rfl
  have hDA := (hA₁.differentiableAt one_ne_zero).hasFDerivAt
  have hres (v b : TestAux) (hv : compactAux v) (hb : compactAux b) :
      H (0,includeAux 2 v) (0,includeAux 2 (ellipticAux b)) =
        fderiv ℝ F P (0,includeAux 2 v) (includeAux 2 b) := by
    let V : FieldInput := (0,includeAux 2 v)
    let W : FieldInput := (0,includeAux 2 (ellipticAux b))
    let line := fun s : ℝ => P + s • V
    have h0 : line 0 = P := by simp [line]
    have hline : HasDerivAt line V 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).smul_const V).const_add P
      rwa [one_smul] at h
    have hDA' := HasFDerivAt.comp_hasDerivAt_of_eq (l := fderiv ℝ B.A) (l' := H)
      (0 : ℝ) hDA hline h0.symm
    have hDF' := HasFDerivAt.comp_hasDerivAt_of_eq (l := F) (l' := fderiv ℝ F P)
      (0 : ℝ) hFP.differentiableAt.hasFDerivAt hline h0.symm
    have hAE : HasDerivAt (fun s => fderiv ℝ B.A (line s) W) (H V W) 0 := by
      have h := hDA'.clm_apply (hasDerivAt_const (0 : ℝ) W)
      rwa [map_zero, add_zero] at h
    have hFE : HasDerivAt (fun s => F (line s) (includeAux 2 b))
        (fderiv ℝ F P V (includeAux 2 b)) 0 := by
      have h := hDF'.clm_apply (hasDerivAt_const (0 : ℝ) (includeAux 2 b))
      rwa [map_zero, add_zero] at h
    have hnear : ∀ᶠ s : ℝ in 𝓝 0, xNorm 2 y + ‖p + s • includeAux 2 v‖ < σ := by
      have hc : Continuous (fun s : ℝ => xNorm 2 y + ‖p + s • includeAux 2 v‖) := by fun_prop
      exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hsmall))
    have he : (fun s => F (line s) (includeAux 2 b)) =ᶠ[𝓝 0]
        (fun s => fderiv ℝ B.A (line s) W) := by
      filter_upwards [hnear] with s hs
      let ps := p + s • includeAux 2 v
      have hwcoords : line s = (q,ps) := by
        apply Prod.ext
        · change q + s • (0 : Phase) = q
          simp
        · rfl
      have hvreal : realizeAux ps = realizeAux p + s • testAux v := by
        simp only [ps, realizeAux_line, realizeAux_test]
      have hsm : ∀ f ∈ auxFields (realizeAux ps), ∀ n : ℕ, ContDiff ℝ n f := by
        rw [hvreal]
        exact auxFields_line_smooth hps hv s
      rw [hwcoords]
      exact (hFrep y ps hys (hs.trans_le hσe) b).trans
        (sliceAuxAction_fderiv_eq_weak B hys (hs.trans_le hσA) hsm
          (hregular y ps hys (hs.trans_le hσn) hsm)
          (hfinite y ps hys (hs.trans_le hσb)) (ellipticAux_compact hb)).symm
    exact (hAE.congr_of_eventuallyEq he).unique hFE
  let a := A P (flatInverse c 2 S)
  have ha : fderiv ℝ F P (0,a) = S := hSolve S
  have hres' (v : Auxiliary 2) (b : TestAux) (hb : compactAux b) :
      H (0,v) (0,includeAux 2 (ellipticAux b)) =
        fderiv ℝ F P (0,v) (includeAux 2 b) := by
    let E := ContinuousLinearMap.apply ℝ ℝ ((0,includeAux 2 (ellipticAux b)) : FieldInput)
    let F' := ContinuousLinearMap.apply ℝ ℝ (includeAux 2 b)
    let R := ContinuousLinearMap.inr ℝ Phase (Auxiliary 2)
    let H₁ := E.comp (H.comp R)
    let H₂ := F'.comp ((fderiv ℝ F P).comp R)
    exact (congrFun ((dense_includeCompactAux 2).equalizer H₁.continuous H₂.continuous
      (funext fun v => hres v.val b v.property hb)) v)
  let R := ContinuousLinearMap.inr ℝ Phase (Auxiliary 2)
  let H₁ := (H (0,a)).comp R
  let L₁ := L.comp R
  have he (b : {b : TestAux // compactAux b}) :
      H₁ (includeAux 2 (ellipticAux b.val)) = L₁ (includeAux 2 (ellipticAux b.val)) := by
    change H (0,a) (0,includeAux 2 (ellipticAux b.val)) =
      L (0,includeAux 2 (ellipticAux b.val))
    rw [hres' a b.val b.property, ha]
    exact hS b.val
  have hu := congrFun (dense_ellipticCompactAux.equalizer H₁.continuous L₁.continuous (funext he)) u
  change H (0,u) (0,a) = _
  rw [(hA₂.isSymmSndFDerivAt (by simp)).eq (0,u) (0,a)]
  exact hu

/-- The continuous form of the same strong inverse. -/
theorem stationarySlice_aux_adjoint_family {c : Constants} (B : StationaryEnergy c) :
    ∃ r > 0, r ≤ B.radius ∧ ∃ A : Phase → (Auxiliary 2 →L[ℝ] Auxiliary 2),
      ContinuousOn A (Metric.ball 0 r) ∧
      ∀ {y : Amp}, inBall r y → SmoothEnergy y →
      ∀ (L : FieldInput →L[ℝ] ℝ) (S : Load),
      (∀ b : TestAux, S (includeAux 2 b) = L (0,includeAux 2 (ellipticAux b))) →
      ∀ u : Auxiliary 2, fderiv ℝ (fderiv ℝ B.A) (coordinates 2 y,B.w (coordinates 2 y))
          (0,u) (0,A (coordinates 2 y) (flatInverse c 2 S)) = L (0,u) := by
  obtain ⟨r, hr, hrB, A, hc, _, h⟩ := stationarySlice_aux_adjoint_smooth_family B
  exact ⟨r, hr, hrB, A, hc.continuousOn, h⟩

/-- On a source-independent positive subball, the actual strong residual
inverse solves the transposed stationary-action equation for every load
whose elliptic test pullback is bounded on the strong auxiliary space. -/
theorem stationarySlice_aux_adjoint_near_vacuum {c : Constants} (B : StationaryEnergy c) :
    ∃ r > 0, r ≤ B.radius ∧ ∀ {y : Amp}, inBall r y → SmoothEnergy y →
      ∀ L : FieldInput →L[ℝ] ℝ, SliceEllipticLoad L →
      ∃ a : Auxiliary 2, ∀ u : Auxiliary 2,
        fderiv ℝ (fderiv ℝ B.A) (coordinates 2 y,B.w (coordinates 2 y))
          (0,u) (0,a) = L (0,u) := by
  obtain ⟨r, hr, hrB, A, _, hA⟩ := stationarySlice_aux_adjoint_family B
  refine ⟨r, hr, hrB, ?_⟩
  intro y hy hys L hL
  obtain ⟨S, hS⟩ := hL
  exact ⟨A (coordinates 2 y) (flatInverse c 2 S), hA hy hys L S hS⟩

end QG.Scalar.Fields
