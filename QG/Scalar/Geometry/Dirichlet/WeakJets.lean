import QG.Scalar.Geometry.Normalization.WeakSlope
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! The higher derivatives of the Einstein gradient have one unweighted
input and an unweighted output. The corresponding energy derivatives
have two unweighted slots. All estimates are taken on free amplitudes. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open ScalarModel Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

private theorem derivative_along_free {f : Phase → ℝ} {p : Phase}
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

/-- Only tangential derivatives of the two extensions need coincide. -/
theorem iterated_eq_on_free {r : ℝ} {f g : Phase → ℝ}
    (he : ∀ y, inBall r y → AnalyticAt ℝ f (coordinates 2 y) ∧
      AnalyticAt ℝ g (coordinates 2 y) ∧ f (coordinates 2 y) = g (coordinates 2 y))
    {y : Amp} (hy : inBall r y) {n : ℕ} {u : Fin n → Amp} (hu : ∀ i, X 2 (u i)) :
    iteratedFDeriv ℝ n f (coordinates 2 y) (coordinates 2 ∘ u) =
      iteratedFDeriv ℝ n g (coordinates 2 y) (coordinates 2 ∘ u) := by
  induction n generalizing y with
  | zero => simpa only [iteratedFDeriv_zero_apply] using (he y hy).2.2
  | succ n ih =>
    obtain ⟨hf, hg, _⟩ := he y hy
    apply (derivative_along_free hf (coordinates 2 ∘ u)).unique
    apply (derivative_along_free hg (coordinates 2 ∘ u)).congr_of_eventuallyEq
    filter_upwards [energy_ray_ball hy (hu 0)] with t ht
    have h := ih ht (u := Fin.tail u) (fun i => hu i.succ)
    rw [coordinates_add hy.1 (x_smul _ (hu 0)), coordinates_smul t (hu 0)] at h
    exact h

namespace PhaseGradient

variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)
  {y v w : Amp} {n : ℕ}

/-- A physical representative of the n-th derivative on the real free plane. -/
def jet (y : Amp) (u : Fin n → Amp) : Amp :=
  loadAmplitude (iteratedFDeriv ℝ n G.load (coordinates 2 y) (coordinates 2 ∘ u))

theorem jet_X (y : Amp) (u : Fin n → Amp) : X 2 (G.jet y u) :=
  loadAmplitude_X _

theorem coordinates_jet (hy : inBall G.radius y) (u : Fin n → Amp) :
    coordinates 2 (G.jet y u) =
      iteratedFDeriv ℝ n (physicalRiesz ∘ G.load) (coordinates 2 y) (coordinates 2 ∘ u) := by
  rw [jet, coordinates_loadAmplitude,
    physicalRiesz.iteratedFDeriv_comp_left (G.analytic _ (G.coordinates_mem hy)).contDiffAt le_rfl]
  rfl

/-- Differentiate the gradient identity on free directions only, keeping
the test direction fixed. -/
theorem jet_pair (hy : inBall G.radius y) {u : Fin n → Amp} (hu : ∀ i, X 2 (u i))
    (hw : X 2 w) :
    iteratedFDeriv ℝ (n+1) B.e (coordinates 2 y)
      (Fin.snoc (coordinates 2 ∘ u) (coordinates 2 w)) =
        2 * (pairAmp (G.jet y u) w).re := by
  let L := ContinuousLinearMap.apply ℝ ℝ (coordinates 2 w)
  let H := ContinuousLinearMap.apply ℝ ℝ (coordinates 2 (smoothAmp w))
  have h := iterated_eq_on_free (f := L ∘ fderiv ℝ B.e) (g := H ∘ G.load)
    (fun z hz => ⟨(L.analyticAt _).comp (G.energy_analytic hz).fderiv,
      (H.analyticAt _).comp (G.analytic _ (G.coordinates_mem hz)), G.represents z hz w hw⟩)
    hy hu
  rw [L.iteratedFDeriv_comp_left (G.energy_analytic hy).fderiv.contDiffAt le_rfl,
    H.iteratedFDeriv_comp_left (G.analytic _ (G.coordinates_mem hy)).contDiffAt le_rfl] at h
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last, jet,
    ← loadAmplitude_pair _ hw]
  exact h

private theorem swap_last_two {α : Type} (u : Fin n → α) (v w : α) :
    Fin.snoc (Fin.snoc u v) w ∘ Equiv.swap (Fin.last n).castSucc (Fin.last (n+1)) =
      Fin.snoc (Fin.snoc u w) v := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp
  simp [Equiv.swap_apply_def]

theorem jet_symmetric (hy : inBall G.radius y) {u : Fin n → Amp} (hu : ∀ i, X 2 (u i))
    (hv : X 2 v) (hw : X 2 w) :
    (pairAmp (G.jet y (Fin.snoc u v)) w).re = (pairAmp (G.jet y (Fin.snoc u w)) v).re := by
  have hx {a : Amp} (ha : X 2 a) : ∀ i, X 2 ((Fin.snoc u a : Fin (n+1) → Amp) i) := by
    intro i
    exact Fin.lastCases (by simpa using ha) (fun j => by simpa using hu j) i
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [← G.jet_pair hy (hx hv) hw, ← G.jet_pair hy (hx hw) hv, Fin.comp_snoc, Fin.comp_snoc,
    ← swap_last_two _ (coordinates 2 v) (coordinates 2 w),
    (G.energy_analytic hy).contDiffAt.iteratedFDeriv_comp_perm]

theorem jet_weak_last (hy : inBall G.radius y) {u : Fin n → Amp} (hu : ∀ i, X 2 (u i))
    (hv : X 2 v) :
    normAmp (G.jet y (Fin.snoc u v)) ≤
      ‖iteratedFDeriv ℝ (n+1) (physicalRiesz ∘ G.load) (coordinates 2 y)‖ *
        (∏ i, ‖coordinates 2 (u i)‖) * normAmp v := by
  apply symmetric_X2_bound (fun a => G.jet y (Fin.snoc u a)) (by positivity) _
    (fun _ _ h₁ h₂ => G.jet_symmetric hy hu h₁ h₂) v hv
  intro a _
  refine ⟨G.jet_X _ _, ?_⟩
  rw [G.coordinates_jet hy, Fin.comp_snoc]
  apply ((iteratedFDeriv ℝ (n+1) (physicalRiesz ∘ G.load) (coordinates 2 y)).le_opNorm _).trans
  rw [Fin.prod_univ_castSucc, mul_assoc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply, le_refl]

/-- The large direction may occur in any slot, with no combinatorial
loss from reordering it. -/
theorem jet_weak (hy : inBall G.radius y) {u : Fin n → Amp}
    (hu : ∀ i, X 2 (u i)) (j : Fin n) {M : ℝ}
    (hM : ∀ i, i ≠ j → ‖coordinates 2 (u i)‖ ≤ M) :
    normAmp (G.jet y u) ≤
      ‖iteratedFDeriv ℝ n (physicalRiesz ∘ G.load) (coordinates 2 y)‖ *
        M ^ (n - 1) * normAmp (u j) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    let σ := Equiv.swap (Fin.last n) j
    let v := u ∘ σ
    have hv (i) : X 2 (v i) := hu _
    have hj : σ (Fin.last n) = j := Equiv.swap_apply_left _ _
    have hvj : v (Fin.last n) = u j := congrArg u hj
    have he : G.jet y v = G.jet y u := by
      unfold jet
      congr 1
      exact (G.analytic _ (G.coordinates_mem hy)).contDiffAt.iteratedFDeriv_comp_perm
        (coordinates 2 ∘ u) σ
    have h := G.jet_weak_last hy (u := Fin.init v) (fun i => hv i.castSucc) (hv (Fin.last n))
    rw [Fin.snoc_init_self, he, hvj] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hpi (i : Fin n) : ‖coordinates 2 (Fin.init v i)‖ ≤ M := by
      apply hM (σ i.castSucc)
      intro hi
      exact Fin.castSucc_ne_last i (σ.injective (hi.trans hj.symm))
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg _) (fun i _ => hpi i)

/-- A single ball and constant suffice for every derivative up to any
prescribed finite order. -/
theorem jet_bounds (N : ℕ) :
    ∃ r > 0, r ≤ G.radius ∧ ∃ C > 0, ∀ y, inBall r y → ∀ n ≤ N,
      ‖iteratedFDeriv ℝ n (physicalRiesz ∘ G.load) (coordinates 2 y)‖ ≤ C := by
  have ha : AnalyticAt ℝ (physicalRiesz ∘ G.load) 0 :=
    (physicalRiesz.analyticAt _).comp (G.analytic 0 (by simpa using G.positive))
  let F (n : ℕ) := iteratedFDeriv ℝ n (physicalRiesz ∘ G.load)
  let C := 1 + ∑ i ∈ Finset.range (N+1), ‖F i 0‖
  have hclose : ∀ᶠ z in 𝓝 (0 : Phase), ∀ n ∈ Finset.range (N+1), ‖F n z‖ < C := by
    refine (eventually_all_finset _).mpr ?_
    intro n hn
    have hD : DifferentiableAt ℝ (F n) 0 :=
      ha.contDiffAt.differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr n.lt_succ_self)
    have hC : ‖F n 0‖ < C := (Finset.single_le_sum (f := fun i => ‖F i 0‖)
      (fun _ _ => norm_nonneg _) hn).trans_lt (lt_add_of_pos_left _ zero_lt_one)
    exact hD.continuousAt.norm.eventually (gt_mem_nhds hC)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hclose
  refine ⟨min r G.radius, lt_min hr G.positive, min_le_right _ _, C, by dsimp [C]; positivity, ?_⟩
  intro y hy n hn
  have hm := (coordinates_norm_le_xNorm hy.1).trans_lt (hy.2.trans_le (min_le_left _ _))
  exact (h (by rwa [dist_zero_right]) n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).le

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
