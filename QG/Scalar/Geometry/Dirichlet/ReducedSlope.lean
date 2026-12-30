import QG.Scalar.Geometry.Dirichlet.StationaryEnergy
import QG.Scalar.Geometry.Dirichlet.SpectralLoad

/-! The free derivative of the reduced energy on the order-two energy ball. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000

private theorem coordinates_mem_ball {y : Amp} {r : ℝ} (hy : inBall r y) :
    coordinates 2 y ∈ Metric.ball (0 : Phase) r := by
  rw [Metric.mem_ball, dist_zero_right]
  exact (coordinates_norm_le_xNorm hy.1).trans_lt hy.2

private theorem graph_action_analyticAt {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hy : inBall B.radius y) :
    AnalyticAt ℝ B.A (coordinates 2 y, B.w (coordinates 2 y)) := by
  apply B.action_analytic
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
  have hx := xNorm_nonneg 2 y
  exact (max_le ((coordinates_norm_le_xNorm hy.1).trans
    (le_add_of_nonneg_right (norm_nonneg _))) (le_add_of_nonneg_left hx)).trans_lt
      (B.graph_in_action y hy)

private theorem line_fderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : V → ℝ} {z : V} (hA : DifferentiableAt ℝ A z) (v : V) :
    HasDerivAt (fun t : ℝ => A (z + t • v)) (fderiv ℝ A z v) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  rw [one_smul] at h
  exact hA.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)

private theorem realizeAux_line (p u : Auxiliary 2) (t : ℝ) :
    realizeAux (p + t • u) = realizeAux p + t • realizeAux u := by
  let S (i : AuxiliarySlot) := scalarDerivativeBCF [] (by simp) ∘L slot i
  have hr (i : AuxiliarySlot) : (⇑(S i (p + t • u)) : Function3) =
      ⇑(S i p) + t • ⇑(S i u) := by
    rw [map_add, map_smul]
    rfl
  exact Prod.ext (Prod.ext (hr (false, none)) (funext fun i => hr (false, some i)))
    (Prod.ext (hr (true, none)) (funext fun i => hr (true, some i)))

private theorem auxFields_line_smooth {a v : Aux}
    (ha : ∀ f ∈ auxFields a, ∀ n : ℕ, ContDiff ℝ n f) (hv : QG.ScalarModel.variation v) (t : ℝ) :
    ∀ f ∈ auxFields (a + t • v), ∀ n : ℕ, ContDiff ℝ n f := by
  intro f hf n
  obtain ⟨i, rfl⟩ := mem_auxFields_iff.mp hf
  have he : auxiliarySlot (a + t • v) i = auxiliarySlot a i + t • auxiliarySlot v i := by
    simpa only [zero_smul, add_zero] using auxiliarySlot_plane a v (0 : Aux) t 0 i
  rw [he]
  exact (ha _ (auxiliarySlot_mem a i) n).add ((hv _ (auxiliarySlot_mem v i)).2 n |>.const_smul t)

private theorem stationary_action_aux_fderiv {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hy : inBall B.radius y) (hyS : SmoothEnergy y) (u : Auxiliary 2) :
    fderiv ℝ B.A (coordinates 2 y, B.w (coordinates 2 y)) (0, u) = 0 := by
  let q := coordinates 2 y
  let p := B.w q
  have hAa := (graph_action_analyticAt B hy).differentiableAt
  have hstat := (B.constrained y hy hyS).1
  have hcompact (b : TestAux) (hb : compactAux b) :
      fderiv ℝ B.A (q, p) (0, includeAux 2 b) = 0 := by
    let j := includeAux 2 b
    have hline (t : ℝ) : ((q, p) : FieldInput) + t • ((0, j) : FieldInput) =
        (q, p + t • j) := Prod.ext (by simp) rfl
    have hreal (t : ℝ) : realizeAux (p + t • j) = B.lift y + t • testAux b := by
      rw [realizeAux_line, show realizeAux j = testAux b from realizeAux_test b]
      rfl
    have hc : Continuous (fun t : ℝ => xNorm 2 y + ‖p + t • j‖) := by fun_prop
    have hsmall₀ : xNorm 2 y + ‖p + (0 : ℝ) • j‖ < 2 * B.radius := by
      simpa only [zero_smul, add_zero] using B.graph_in_action y hy
    have hsmall := hc.continuousAt.eventually (gt_mem_nhds hsmall₀)
    have heq : (fun t : ℝ => Energy.action c y 0 (B.lift y + t • testAux b)) =ᶠ[𝓝 0]
        (fun t : ℝ => B.A (q, p + t • j)) := by
      filter_upwards [hsmall] with t ht
      have hs : ∀ f ∈ auxFields (realizeAux (p + t • j)), ∀ n : ℕ, ContDiff ℝ n f := by
        rw [hreal t]
        exact auxFields_line_smooth (fun f hf => (hstat.regular f hf).1) hb t
      rw [B.action_recovery y _ hyS ht hs, hreal t]
    have hder := line_fderiv (z := (q, p)) hAa ((0, j) : FieldInput)
    simp only [hline] at hder
    exact (hder.congr_of_eventuallyEq heq).unique (hstat.critical (testAux b) hb)
  let D := (fderiv ℝ B.A (q, p)).comp (ContinuousLinearMap.inr ℝ Phase (Auxiliary 2))
  have he : (fun a => D a) = (fun _ : Auxiliary 2 => 0) :=
    (dense_includeCompactAux 2).equalizer D.continuous continuous_const
      (funext fun b => hcompact b.val b.property)
  exact congrFun he u

private theorem energy_fderiv_of_stationary {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hy : inBall B.radius y) (hyS : SmoothEnergy y) (v : Phase) :
    fderiv ℝ B.e (coordinates 2 y) v =
      fderiv ℝ B.A (coordinates 2 y, B.w (coordinates 2 y)) (v, 0) := by
  let q := coordinates 2 y
  have hw := (B.graph_analytic q (coordinates_mem_ball hy)).differentiableAt.hasFDerivAt
  have hg := (ContinuousLinearMap.id ℝ Phase).hasFDerivAt.prodMk hw
  have hd : HasFDerivAt (B.A ∘ fun z : Phase => (z, B.w z)) _ q :=
    (graph_action_analyticAt B hy).differentiableAt.hasFDerivAt.comp q hg
  have he : B.e = B.A ∘ fun z : Phase => (z, B.w z) := funext B.energy_reduced
  rw [he, hd.fderiv]
  change fderiv ℝ B.A (q, B.w q) (v, fderiv ℝ B.w q v) = _
  rw [show (v, fderiv ℝ B.w q v) = ((v, 0) : FieldInput) + (0, fderiv ℝ B.w q v) by simp,
    map_add, stationary_action_aux_fderiv B hy hyS, add_zero]

private theorem free_action_fderiv_agrees {a A : FieldInput → ℝ} {ε : ℝ}
    (hEq : ∀ y p, SmoothEnergy y → xNorm 2 y + ‖p‖ < ε → a (coordinates 2 y, p) = A (coordinates 2 y, p))
    {y v : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v) (p : Auxiliary 2)
    (hsmall : xNorm 2 y + ‖p‖ < ε)
    (ha : DifferentiableAt ℝ a (coordinates 2 y, p)) (hA : DifferentiableAt ℝ A (coordinates 2 y, p)) :
    fderiv ℝ A (coordinates 2 y, p) (coordinates 2 v, 0) =
      fderiv ℝ a (coordinates 2 y, p) (coordinates 2 v, 0) := by
  let z : FieldInput := (coordinates 2 y, p)
  let u : FieldInput := (coordinates 2 v, 0)
  have hy' : inBall (ε - ‖p‖) y := ⟨hy 2, lt_sub_iff_add_lt.mpr hsmall⟩
  have he : (fun t : ℝ => a (z + t • u)) =ᶠ[𝓝 0] (fun t : ℝ => A (z + t • u)) := by
    filter_upwards [energy_ray_ball hy' (hv 2)] with t ht
    have hcoord : z + t • u = (coordinates 2 (y + t • v), p) := by
      apply Prod.ext
      · change coordinates 2 y + t • coordinates 2 v = coordinates 2 (y + t • v)
        rw [coordinates_add (hy 2) (x_smul t (hv 2)), coordinates_smul t (hv 2)]
      · change p + t • (0 : Auxiliary 2) = p
        simp
    rw [hcoord]
    exact hEq _ p (fun m => x_add (hy m) (x_smul t (hv m))) (lt_sub_iff_add_lt.mp ht.2)
  exact ((line_fderiv (z := z) hA u).congr_of_eventuallyEq he).unique (line_fderiv (z := z) ha u)

/-- At every order-two input in one small ball, the derivative along the
stationary graph is the analytic free load applied to the smoothed direction. -/
theorem reducedSlope {c : Constants} (B : StationaryEnergy c)
    (a : FieldInput → ℝ) (L : FieldInput → (Phase →L[ℝ] ℝ))
    (haa : AnalyticAt ℝ a 0) (hLa : AnalyticAt ℝ L 0)
    (ha : ∃ ε > 0, ∀ y p, SmoothEnergy y → xNorm 2 y + ‖p‖ < ε →
      a (coordinates 2 y, p) = B.A (coordinates 2 y, p))
    (hd : ∀ᶠ z in 𝓝 0, ∀ v, X 2 v →
      fderiv ℝ a z (coordinates 2 v, 0) = L z (coordinates 2 (smoothAmp v))) :
    ∃ r > 0, r ≤ B.radius ∧ ∀ y, inBall r y → ∀ v, X 2 v →
      fderiv ℝ B.e (coordinates 2 y) (coordinates 2 v) =
        L (coordinates 2 y, B.w (coordinates 2 y)) (coordinates 2 (smoothAmp v)) := by
  obtain ⟨ε, hε, hEq⟩ := ha
  let g := fun q : Phase => ((q, B.w q) : FieldInput)
  have hw₀ := B.graph_analytic 0 (Metric.mem_ball_self B.positive)
  have hg₀ : AnalyticAt ℝ g 0 := analyticAt_id.prod hw₀
  have hzero : g 0 = 0 := Prod.ext rfl B.graph_zero
  have ht : Tendsto g (𝓝 0) (𝓝 0) := hzero ▸ hg₀.continuousAt.tendsto
  have hwsmall : ∀ᶠ q in 𝓝 (0 : Phase), ‖B.w q‖ < ε / 2 :=
    hw₀.continuousAt.norm.tendsto.eventually_lt_const
      (by simpa only [B.graph_zero, norm_zero] using half_pos hε)
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff.mp
    ((ht.eventually (haa.eventually_analyticAt.and (hLa.eventually_analyticAt.and hd))).and hwsmall)
  let R := min B.radius (min δ (ε / 2))
  have hR : 0 < R := lt_min B.positive (lt_min hδ (half_pos hε))
  have hRB : R ≤ B.radius := min_le_left _ _
  have hRδ : R ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hRε : R ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hSmooth (y : Amp) (hy : inBall R y) (hyS : SmoothEnergy y) (v : Amp) (hv : X 2 v) :
      fderiv ℝ B.e (coordinates 2 y) (coordinates 2 v) =
        L (g (coordinates 2 y)) (coordinates 2 (smoothAmp v)) := by
    let q := coordinates 2 y
    have hyB : inBall B.radius y := ⟨hy.1, hy.2.trans_le hRB⟩
    have hq : dist q 0 < δ := by
      rw [dist_zero_right]
      exact (coordinates_norm_le_xNorm hy.1).trans_lt (hy.2.trans_le hRδ)
    obtain ⟨⟨haq, _, hdq⟩, hwq⟩ := hlocal hq
    have hsmall : xNorm 2 y + ‖B.w q‖ < ε :=
      (add_lt_add (hy.2.trans_le hRε) hwq).trans_eq (add_halves ε)
    let U := fderiv ℝ B.e q - (L (g q)).comp smoothAmpCoordinates
    have hU (v : Amp) (hvS : SmoothEnergy v) : U (coordinates 2 v) = 0 := by
      have hh := free_action_fderiv_agrees hEq hyS hvS (B.w q) hsmall haq.differentiableAt
        (graph_action_analyticAt B hyB).differentiableAt
      change fderiv ℝ B.e q (coordinates 2 v) - L (g q) (smoothAmpCoordinates (coordinates 2 v)) = 0
      rw [energy_fderiv_of_stationary B hyB hyS, hh, smoothAmpCoordinates_apply (hvS 2), hdq v (hvS 2), sub_self]
    have h := freeProjection_induction U hU (coordinates 2 v)
    rw [freeProjection_eq hv] at h
    change fderiv ℝ B.e q (coordinates 2 v) - L (g q) (smoothAmpCoordinates (coordinates 2 v)) = 0 at h
    rw [smoothAmpCoordinates_apply hv] at h
    exact sub_eq_zero.mp h
  let K := Real.sqrt (Fintype.card Component) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hK₁ : 1 ≤ K := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  let r := R / K
  have hr : 0 < r := div_pos hR hK
  have hrR : r ≤ R := div_le_self hR.le hK₁
  refine ⟨r, hr, hrR.trans hRB, ?_⟩
  intro y hy v hv
  let q := coordinates 2 y
  have hyB : inBall B.radius y := ⟨hy.1, hy.2.trans_le (hrR.trans hRB)⟩
  have hqB := coordinates_mem_ball hyB
  have hqδ : dist q 0 < δ := by
    rw [dist_zero_right]
    exact (coordinates_norm_le_xNorm hy.1).trans_lt (hy.2.trans_le (hrR.trans hRδ))
  have hqK : K * ‖q‖ < R := by
    rw [mul_comm]
    exact (lt_div_iff₀ hK).mp ((coordinates_norm_le_xNorm hy.1).trans_lt hy.2)
  have hgq : AnalyticAt ℝ g q := analyticAt_id.prod (B.graph_analytic q hqB)
  have hLq : ContinuousAt (L ∘ g) q := (hlocal hqδ).1.2.1.continuousAt.comp hgq.continuousAt
  let S := fun p : Phase => fderiv ℝ B.e p (coordinates 2 v)
  let T := fun p : Phase => L (g p) (coordinates 2 (smoothAmp v))
  have hS : ContinuousAt S q :=
    ((ContinuousLinearMap.apply ℝ ℝ (coordinates 2 v)).continuous.continuousAt).comp
      (B.energy_analytic q hqB).fderiv.continuousAt
  have hT : ContinuousAt T q :=
    ((ContinuousLinearMap.apply ℝ ℝ (coordinates 2 (smoothAmp v))).continuous.continuousAt).comp hLq
  let z := fun n : ℕ => coordinates 2 (energyCutoff n y)
  have hz : Tendsto z atTop (𝓝 q) := coordinates_cutoff_tendsto hy.1
  have hcost : Continuous (fun p : Phase => K * ‖p‖) := continuous_const.mul continuous_norm
  have hKcut := (hcost.continuousAt.tendsto.comp hz).eventually_lt_const hqK
  have he : S ∘ z =ᶠ[atTop] T ∘ z := by
    filter_upwards [hKcut] with n hn
    have hyS := energyCutoff_smooth hy.1 n
    have hbound := (xNorm_le_coordinates (hyS 2)).trans
      (mul_le_mul_of_nonneg_right (show Real.sqrt (Fintype.card Component) ≤ K by dsimp [K]; linarith)
        (norm_nonneg (z n)))
    exact hSmooth _ ⟨hyS 2, hbound.trans_lt hn⟩ hyS v hv
  exact tendsto_nhds_unique (hS.tendsto.comp hz) ((hT.tendsto.comp hz).congr' he.symm)


/-- The reduced directional derivative is obtained by varying only the
free data in the actual first-order action, keeping the solved auxiliary
fields at the base point fixed. -/
theorem StationaryEnergy.free_deriv {c : Constants} (B : StationaryEnergy c)
    {y v : Amp} (hy : inBall B.radius y) (hs : SmoothEnergy y) (hv : SmoothEnergy v) :
    HasDerivAt (fun t : ℝ => Energy.action c (y + t • v) 0 (B.lift y))
      (fderiv ℝ B.e (coordinates 2 y) (coordinates 2 v)) 0 := by
  let p := B.w (coordinates 2 y)
  let D : FieldInput := (coordinates 2 v, 0)
  have h := line_fderiv (graph_action_analyticAt B hy).differentiableAt D
  rw [energy_fderiv_of_stationary B hy hs]
  apply h.congr_of_eventuallyEq
  have hball : inBall (2 * B.radius - ‖p‖) y :=
    ⟨hy.1, lt_sub_iff_add_lt.mpr (B.graph_in_action y hy)⟩
  filter_upwards [energy_ray_ball hball (hv 2)] with t ht
  have he : ((coordinates 2 y, B.w (coordinates 2 y)) : FieldInput) + t • D =
      (coordinates 2 (y + t • v), p) := by
    apply Prod.ext
    · exact (coordinates_add hy.1 (x_smul _ (hv 2)) |>.trans
        (congrArg (coordinates 2 y + ·) (coordinates_smul t (hv 2)))).symm
    · change p + t • (0 : Auxiliary 2) = p
      simp
  rw [he]
  have hreg := (B.constrained y hy hs).1.regular
  exact (B.action_recovery _ p (fun m => x_add (hs m) (x_smul t (hv m)))
    (lt_sub_iff_add_lt.mp ht.2) (fun f hf => (hreg f hf).1)).symm

end QG.Scalar.Geometry.Dirichlet
