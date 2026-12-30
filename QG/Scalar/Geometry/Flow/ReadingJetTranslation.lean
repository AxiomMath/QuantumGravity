import QG.Scalar.Geometry.Flow.ScaleLinearization
import QG.Scalar.Geometry.Flow.WordDynamics
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Translation covariance of every physical gradient jet on the real free
directions, and its spatial Leibniz rule. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private def translationFactor (x k : Space3) : ℂ := cis (-⟪k, x⟫_ℝ)

private theorem translationFactor_measurable (x : Space3) :
    Measurable (translationFactor x) := by
  unfold translationFactor cis
  fun_prop

private theorem translationFactor_bound (x k : Space3) : ‖translationFactor x k‖ ≤ 1 := by
  exact (Complex.norm_exp_I_mul_ofReal (-⟪k, x⟫_ℝ)).le

private def translationPhase (x : Space3) : Phase →L[ℝ] Phase :=
  mulPhase (translationFactor_measurable x) (translationFactor_bound x)

private theorem phase_coordinates_ae {m : ℕ} {y : Amp} (hy : X m y) (i : Component) :
    ⇑(coordinates m y i) =ᵐ[volume] fun k => xWeight m y k i := by
  simpa only [coordinates, dite_eq_left (hy.1 i)] using (hy.1 i).coeFn_toLp

private theorem translationPhase_coordinates (x : Space3) {m : ℕ} {y : Amp} (hy : X m y) :
    translationPhase x (coordinates m y) = coordinates m (DS.translate x y) := by
  funext i
  apply Lp.ext
  filter_upwards [mulPhase_ae (translationFactor_measurable x) (translationFactor_bound x)
    (coordinates m y) i, phase_coordinates_ae hy i, phase_coordinates_ae (X_translate hy x) i]
      with k h₁ h₂ h₃
  change mulPhase (translationFactor_measurable x) (translationFactor_bound x)
    (coordinates m y) i k = _
  rw [h₁, h₂, h₃]
  simp only [translationFactor, xWeight, weightedAmp, DS.translate, Pi.smul_apply, Complex.real_smul,
    smul_eq_mul]
  ring

private theorem vector_derivative_along {f : Phase → Phase} {p : Phase}
    (hf : AnalyticAt ℝ f p) {n : ℕ} (u : Fin (n+1) → Phase) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ n f (p + t • u 0) (Fin.tail u))
      (iteratedFDeriv ℝ (n+1) f p u) 0 := by
  have hd := hf.contDiffAt.differentiableAt_iteratedFDeriv
    (Nat.cast_lt.mpr n.lt_succ_self)
  have hline : HasDerivAt (fun t : ℝ => p + t • u 0) (u 0) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (u 0)).const_add p
  rw [hd.iteratedFDeriv_succ_apply_left']
  exact (hd.continuousMultilinear_apply_const (Fin.tail u)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by simp)

private theorem vector_iterated_eq_on_free {r : ℝ} {f g : Phase → Phase}
    (he : ∀ y, inBall r y → AnalyticAt ℝ f (coordinates 2 y) ∧
      AnalyticAt ℝ g (coordinates 2 y) ∧ f (coordinates 2 y) = g (coordinates 2 y))
    {y : Amp} (hy : inBall r y) {n : ℕ} {u : Fin n → Amp} (hu : ∀ i, X 2 (u i)) :
    iteratedFDeriv ℝ n f (coordinates 2 y) (coordinates 2 ∘ u) =
      iteratedFDeriv ℝ n g (coordinates 2 y) (coordinates 2 ∘ u) := by
  induction n generalizing y with
  | zero => simpa only [iteratedFDeriv_zero_apply] using (he y hy).2.2
  | succ n ih =>
    obtain ⟨hf, hg, _⟩ := he y hy
    apply (vector_derivative_along hf (coordinates 2 ∘ u)).unique
    apply (vector_derivative_along hg (coordinates 2 ∘ u)).congr_of_eventuallyEq
    filter_upwards [energy_ray_ball hy (hu 0)] with t ht
    have h := ih ht (u := Fin.tail u) (fun i => hu i.succ)
    rw [coordinates_add hy.1 (x_smul _ (hu 0)), coordinates_smul t (hu 0)] at h
    exact h

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

theorem jet_translate {n : ℕ} {y : Amp} (hy : inBall G.radius y)
    {u : Fin n → Amp} (hu : ∀ i, X 2 (u i)) (x : Space3) :
    G.jet (DS.translate x y) (fun i => DS.translate x (u i)) =ᵐ[volume]
      DS.translate x (G.jet y u) := by
  let M := translationPhase x
  let P := physicalRiesz ∘ G.load
  let U := Metric.ball (0 : Phase) G.radius
  have ho : IsOpen U := Metric.isOpen_ball
  have ha : AnalyticOnNhd ℝ P U :=
    fun p hp => (physicalRiesz.analyticAt _).comp (G.analytic p hp)
  have hball {z : Amp} (hz : inBall G.radius z) : inBall G.radius (DS.translate x z) :=
    ⟨X_translate hz.1 _, by rw [xNorm_translate]; exact hz.2⟩
  have hM {z : Amp} (hz : X 2 z) : M (coordinates 2 z) = coordinates 2 (DS.translate x z) :=
    translationPhase_coordinates x hz
  have hright {z : Amp} (hz : inBall G.radius z) : M (coordinates 2 z) ∈ U :=
    (hM hz.1).symm ▸ G.coordinates_mem (hball hz)
  have hjet := vector_iterated_eq_on_free (f := P ∘ M) (g := M ∘ P)
    (fun z hz => by
      have hP : AnalyticAt ℝ P (coordinates 2 z) := ha _ (G.coordinates_mem hz)
      refine ⟨(ha _ (hright hz)).comp (M.analyticAt _), (M.analyticAt _).comp hP, ?_⟩
      change P (M (coordinates 2 z)) = M (P (coordinates 2 z))
      have hcoord (v : Amp) : P (coordinates 2 v) = coordinates 2 (G.grad v) :=
        (coordinates_loadAmplitude _).symm
      rw [hM hz.1, hcoord, hcoord, hM (G.grad_X z)]
      exact SmallBranch.coordinates_congr (G.grad_X _) (X_translate (G.grad_X _) _)
        (by simpa only [neg_neg] using G.grad_translate hz (-x))) hy hu
  have hPre : IsOpen (M ⁻¹' U) := ho.preimage M.continuous
  have hcd : ContDiffOn ℝ n P U := ha.contDiffOn_of_completeSpace
  have hcl : ContDiffAt ℝ n (P ∘ M) (coordinates 2 y) :=
    ((ha _ (hright hy)).comp (M.analyticAt _)).contDiffAt
  have hcr : ContDiffAt ℝ n P (M (coordinates 2 y)) := (ha _ (hright hy)).contDiffAt
  have hR := M.iteratedFDerivWithin_comp_right hcd ho.uniqueDiffOn hPre.uniqueDiffOn
    (hright hy) (show (n : ℕ∞ω) ≤ n from le_rfl)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hPre.uniqueDiffOn hcl (hright hy),
    iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn hcr (hright hy)] at hR
  rw [hR, M.iteratedFDeriv_comp_left ((ha _ (G.coordinates_mem hy)).contDiffAt
    (n := n)) le_rfl] at hjet
  apply SmallBranch.ae_eq_of_coordinates_eq (G.jet_X _ _) (X_translate (G.jet_X _ _) _)
  rw [G.coordinates_jet (hball hy), ← hM (G.jet_X _ _), G.coordinates_jet hy]
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_def, P, hM hy.1,
    fun i => hM (hu i)] using hjet

/-- The jets evaluated on smooth inputs are smooth energy amplitudes. -/
theorem jet_smoothEnergy {n : ℕ} {y : Amp} (hy : inBall G.radius y)
    (hys : SmoothEnergy y) {u : Fin n → Amp} (hu : ∀ i, SmoothEnergy (u i)) :
    SmoothEnergy (G.jet y u) := by
  let P := physicalRiesz ∘ G.load
  let Y (x : Space3) := coordinates 2 (DS.translate x y)
  let V (x : Space3) (i : Fin n) := coordinates 2 (DS.translate x (u i))
  let C := ContinuousMultilinearMap ℝ (fun _ : Fin n => Phase) Phase
  let E (p : C × (Fin n → Phase)) : Phase := p.1 p.2
  let D (x : Space3) : C := iteratedFDeriv ℝ n P (Y x)
  have hE (p : C × (Fin n → Phase)) : AnalyticAt ℝ E p :=
    (ContinuousLinearMap.id ℝ C).analyticAt_uncurry_of_multilinear
  have he (x : Space3) : E (D x, V x) = coordinates 2 (DS.translate x (G.jet y u)) := by
    have hb : inBall G.radius (DS.translate x y) :=
      ⟨X_translate hy.1 _, by rw [xNorm_translate]; exact hy.2⟩
    change iteratedFDeriv ℝ n P (Y x) (V x) = _
    refine (G.coordinates_jet hb (fun i => DS.translate x (u i))).symm.trans ?_
    exact SmallBranch.coordinates_congr (G.jet_X _ _) (X_translate (G.jet_X _ _) _)
      (G.jet_translate hy (fun i => hu i 2) x)
  apply smoothEnergy_of_spatialWord
  intro m a
  apply (spatialWord_of_contDiff (G.jet_X y u) ?_ a).1
  intro l
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hb : inBall G.radius (DS.translate x y) :=
    ⟨X_translate hy.1 _, by rw [xNorm_translate]; exact hy.2⟩
  have hp : AnalyticAt ℝ P (Y x) :=
    (physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem hb))
  have hd : ContDiffAt ℝ l D x := by
    have hP : ContDiffAt ℝ ((l : ℕ∞ω) + n) P (Y x) := hp.contDiffAt
    exact (hP.iteratedFDeriv_right le_rfl).comp x
      ((contDiff_coordinates_translate hys 2 l).contDiffAt)
  have hv : ContDiffAt ℝ l V x :=
    contDiffAt_pi.mpr fun i => (contDiff_coordinates_translate (hu i) 2 l).contDiffAt
  have h := (hE (D x, V x)).contDiffAt.comp x (hd.prodMk hv)
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun z => (he z).symm)

private theorem translate_origin (j : Axis) (y : Amp) : DS.translate ((0 : ℝ) • axis j) y = y := by
  funext k
  simp [DS.translate, cis]

/-- Spatial differentiation of a gradient jet differentiates the base point
and each direction once. -/
theorem jet_spatialAxis {n : ℕ} {y : Amp} (hy : inBall G.radius y)
    (hys : SmoothEnergy y) {u : Fin n → Amp} (hu : ∀ i, SmoothEnergy (u i)) (j : Axis) :
    spatialAxis j (G.jet y u) =ᵐ[volume]
      G.jet y (Fin.cons (spatialAxis j y) u) +
        ∑ i : Fin n, G.jet y (Function.update u i (spatialAxis j (u i))) := by
  classical
  let P := physicalRiesz ∘ G.load
  let Y (t : ℝ) := coordinates 2 (DS.translate (t • axis j) y)
  let V (i : Fin n) (t : ℝ) := coordinates 2 (DS.translate (t • axis j) (u i))
  let v := coordinates 2 ∘ u
  let w (i : Fin n) := coordinates 2 (spatialAxis j (u i))
  have hY : Y 0 = coordinates 2 y := congrArg (coordinates 2) (translate_origin j y)
  have hV (i : Fin n) : V i 0 = v i := congrArg (coordinates 2) (translate_origin j (u i))
  have ha : AnalyticAt ℝ P (coordinates 2 y) :=
    (physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem hy))
  have hDiff := ha.contDiffAt.differentiableAt_iteratedFDeriv
    (Nat.cast_lt.mpr n.lt_succ_self)
  have hD : HasDerivAt (iteratedFDeriv ℝ n P ∘ Y)
      (fderiv ℝ (iteratedFDeriv ℝ n P) (coordinates 2 y) (coordinates 2 (spatialAxis j y))) 0 :=
    hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (spatialAxis_smooth 2 j hys).2 hY.symm
  have hU (i : Fin n) : HasDerivAt (V i) (w i) 0 := (spatialAxis_smooth 2 j (hu i)).2
  have h := (hD.hasFDerivAt.continuousMultilinearMap_apply fun i => (hU i).hasFDerivAt).hasDerivAt
  have hsimp : HasDerivAt (fun t => iteratedFDeriv ℝ n P (Y t) (fun i => V i t))
      (iteratedFDeriv ℝ (n+1) P (coordinates 2 y) (Fin.cons (coordinates 2 (spatialAxis j y)) v) +
        ∑ i : Fin n, iteratedFDeriv ℝ n P (coordinates 2 y) (Function.update v i (w i))) 0 := by
    rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
    simpa only [Function.comp_apply, hY, hV, add_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one,
      ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply] using h
  have he (t : ℝ) : iteratedFDeriv ℝ n P (Y t) (fun i => V i t) =
      coordinates 2 (DS.translate (t • axis j) (G.jet y u)) := by
    have hb : inBall G.radius (DS.translate (t • axis j) y) :=
      ⟨X_translate hy.1 _, by rw [xNorm_translate]; exact hy.2⟩
    refine (G.coordinates_jet hb (fun i => DS.translate (t • axis j) (u i))).symm.trans ?_
    exact SmallBranch.coordinates_congr (G.jet_X _ _) (X_translate (G.jet_X _ _) _)
      (G.jet_translate hy (fun i => hu i 2) _)
  obtain ⟨hx, hc⟩ := spatialAxis_of_hasDerivAt 2 j (G.jet_X y u)
    (hsimp.congr_of_eventuallyEq (Eventually.of_forall fun t => (he t).symm))
  have hsum := coordinates_sum (m := 2) Finset.univ
    (fun i : Fin n => G.jet_X y (Function.update u i (spatialAxis j (u i))))
  apply SmallBranch.ae_eq_of_coordinates_eq hx (x_add (G.jet_X _ _) hsum.1)
  rw [coordinates_add (G.jet_X _ _) hsum.1, G.coordinates_jet hy, hsum.2.1, ← hc]
  have hcons : coordinates 2 ∘ Fin.cons (spatialAxis j y) u =
      Fin.cons (coordinates 2 (spatialAxis j y)) v := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [hcons]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [G.coordinates_jet hy]
  congr 1
  funext l
  by_cases hl : l = i
  · subst l
    simp only [Function.comp_apply, Function.update_self, w]
  · simp only [Function.comp_apply, Function.update_of_ne hl, v]

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
