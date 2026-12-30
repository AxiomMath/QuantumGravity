import QG.Scalar.Geometry.Flow.CutFlowMultiplier
import QG.Scalar.Geometry.Dirichlet.TranslationLaw
import Mathlib.Analysis.ODE.ExistUnique

/-! Local Galerkin trajectories for the reduced Hamiltonian and their
realization as smooth, spectrally supported amplitudes. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000

variable {c : Constants} {B : StationaryEnergy c}

/-- The analytic truncated vector field on the completed phase space. -/
def PhaseGradient.cutVector (G : PhaseGradient B) (n : ℕ) (p : Phase) : Phase :=
  cutJ n (physicalRiesz (G.load p))

theorem PhaseGradient.cutVector_analytic (G : PhaseGradient B) (n : ℕ) :
    AnalyticOnNhd ℝ (G.cutVector n) (Metric.ball 0 G.radius) := by
  intro p hp
  exact ((cutJ n).analyticAt _).comp (f := fun q => physicalRiesz (G.load q))
    ((physicalRiesz.analyticAt _).comp (G.analytic p hp))

theorem PhaseGradient.cutVector_apply (G : PhaseGradient B) (n : ℕ) (y : Amp) :
    G.cutVector n (coordinates 2 y) = coordinates 2 (vectorField (energyCutoff n (G.grad y))) := by
  rw [PhaseGradient.cutVector, ← coordinates_loadAmplitude (G.load (coordinates 2 y))]
  exact cutJ_apply n (G.grad_X y)

/-- Picard–Lindelöf in the phase coordinates at any point in the analytic ball. -/
theorem PhaseGradient.cutFlow_phase_exists (G : PhaseGradient B) (n : ℕ) {p : Phase}
    (hp : p ∈ Metric.ball 0 G.radius) :
    ∃ q : ℝ → Phase, q 0 = p ∧ ∃ T > 0,
      ∀ t ∈ Ioo (-T) T, HasDerivAt q (G.cutVector n (q t)) t := by
  simpa only [zero_sub, zero_add] using
    (G.cutVector_analytic n p hp).contDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0

/-- Any two solutions of the same truncated equation agree near their
common starting time. -/
theorem PhaseGradient.cutFlow_phase_unique (G : PhaseGradient B) (n : ℕ)
    {t₀ : ℝ} {q₁ q₂ : ℝ → Phase}
    (hp : q₁ t₀ ∈ Metric.ball 0 G.radius) (h₀ : q₁ t₀ = q₂ t₀)
    (h₁ : ∀ᶠ t in 𝓝 t₀, HasDerivAt q₁ (G.cutVector n (q₁ t)) t)
    (h₂ : ∀ᶠ t in 𝓝 t₀, HasDerivAt q₂ (G.cutVector n (q₂ t)) t) :
    q₁ =ᶠ[𝓝 t₀] q₂ := by
  obtain ⟨K, S, hS, hLip⟩ := (G.cutVector_analytic n (q₁ t₀) hp).contDiffAt.exists_lipschitzOnWith
  have hc₁ := h₁.self_of_nhds.continuousAt
  have hc₂ := h₂.self_of_nhds.continuousAt
  have hS₂ : S ∈ 𝓝 (q₂ t₀) := h₀ ▸ hS
  exact ODE_solution_unique_of_eventually (v := fun _ => G.cutVector n) (s := fun _ => S)
    (Eventually.of_forall fun _ => hLip) (h₁.and (hc₁.tendsto.eventually hS))
    (h₂.and (hc₂.tendsto.eventually hS₂)) h₀

private def cutFree (n : ℕ) : Phase →L[ℝ] Phase := cutP n ∘L freeProjection

private theorem cutFree_coordinates (n : ℕ) {y : Amp} (hy : X 2 y) :
    cutFree n (coordinates 2 (energyCutoff n y)) = coordinates 2 (energyCutoff n y) := by
  let g := energyCutoff n y
  have hg := energyCutoff_smooth hy n 2
  change cutP n (freeProjection (coordinates 2 g)) = coordinates 2 g
  rw [freeProjection_eq hg, cutP_apply n hg, energyCutoff_idem]

private theorem cutFree_vector (G : PhaseGradient B) (n : ℕ) (p : Phase) :
    cutFree n (G.cutVector n p) = G.cutVector n p := by
  obtain ⟨y, hy, hrep, _⟩ := physicalRiesz_spec (G.load p)
  change cutFree n (cutJ n (physicalRiesz (G.load p))) = cutJ n (physicalRiesz (G.load p))
  rw [← hrep, cutJ_apply n hy]
  have hc := cutJ_X n hy
  change cutP n (freeProjection (coordinates 2 (vectorField (energyCutoff n y)))) = _
  rw [freeProjection_eq hc, cutP_apply n hc, energyCutoff_vectorField, energyCutoff_idem]

private theorem const_of_zero_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, HasDerivAt f 0 t) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    f b = f a := by
  have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (f' := fun _ => 0) (fun t ht => (hf t ht).hasDerivWithinAt) (fun _ _ => by simp) ha hb
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa only [zero_mul] using h) (norm_nonneg _)))

private theorem cutFlow_stays_cut (G : PhaseGradient B) (n : ℕ) {y : Amp} (hy : X 2 y)
    {q : ℝ → Phase} (h₀ : q 0 = coordinates 2 (energyCutoff n y))
    {σ : Phase → Phase} {T : ℝ} (hT : 0 < T)
    (hODE : ∀ t ∈ Ioo (-T) T, HasDerivAt q (G.cutVector n (σ (q t))) t)
    {t : ℝ} (ht : t ∈ Ioo (-T) T) : cutFree n (q t) = q t := by
  let d := fun s : ℝ => cutFree n (q s) - q s
  have hzero (s : ℝ) (hs : s ∈ Ioo (-T) T) : HasDerivAt d 0 s := by
    have hq := hODE s hs
    have hc := (cutFree n).hasFDerivAt.comp_hasDerivAt s hq
    exact (hc.sub hq).congr_deriv (sub_eq_zero.mpr (cutFree_vector G n (σ (q s))))
  have hd := const_of_zero_deriv (convex_Ioo (-T) T) hzero ⟨neg_lt_zero.mpr hT, hT⟩ ht
  change cutFree n (q t) - q t = cutFree n (q 0) - q 0 at hd
  rw [h₀, cutFree_coordinates n hy, sub_self] at hd
  exact sub_eq_zero.mp hd

/-- A phase trajectory generated by cutoff vectors from a cutoff initial
condition has a smooth supported representative throughout its interval. -/
theorem PhaseGradient.cutFlow_phase_realize (G : PhaseGradient B) (n : ℕ) {y : Amp} (hy : X 2 y)
    {q : ℝ → Phase} (h₀ : q 0 = coordinates 2 (energyCutoff n y))
    {σ : Phase → Phase} {T : ℝ} (hT : 0 < T)
    (hODE : ∀ t ∈ Ioo (-T) T, HasDerivAt q (G.cutVector n (σ (q t))) t) :
    ∃ f : ℝ → Amp, f 0 =ᵐ[volume] energyCutoff n y ∧
      (∀ t, SmoothEnergy (f t) ∧ energyCutoff n (f t) = f t) ∧
      ∀ t ∈ Ioo (-T) T, coordinates 2 (f t) = q t := by
  have hreal (t : ℝ) := freeSpace_realize (freeProjection_mem (q t))
  choose a ha hca using hreal
  let f := fun s => energyCutoff n (a s)
  have hfS (s : ℝ) : SmoothEnergy (f s) := energyCutoff_smooth (ha s) n
  have hfcut (s : ℝ) : energyCutoff n (f s) = f s := energyCutoff_idem n (a s)
  have hcoord (s : ℝ) (hs : s ∈ Ioo (-T) T) : coordinates 2 (f s) = q s := by
    calc
      _ = cutP n (coordinates 2 (a s)) := (cutP_apply n (ha s)).symm
      _ = cutFree n (q s) := congrArg (cutP n) (hca s)
      _ = q s := cutFlow_stays_cut G n hy h₀ hT hODE hs
  exact ⟨f, SmallBranch.ae_eq_of_coordinates_eq (hfS 0 2) (energyCutoff_smooth hy n 2)
    ((hcoord 0 ⟨neg_lt_zero.mpr hT, hT⟩).trans h₀), fun s => ⟨hfS s, hfcut s⟩, hcoord⟩

/-- The physical order-two norm on completed phase coordinates. -/
def phaseXTwo (p : Phase) : ℝ := Real.sqrt (∑ i, ‖p i‖ ^ 2)

theorem phaseXTwo_continuous : Continuous phaseXTwo := by
  unfold phaseXTwo
  fun_prop

theorem phaseXTwo_coordinates {y : Amp} (hy : X 2 y) :
    phaseXTwo (coordinates 2 y) = xNorm 2 y := by
  unfold phaseXTwo
  rw [← xNorm_sq hy, Real.sqrt_sq (xNorm_nonneg _ _)]

private theorem PhaseGradient.cutFlow_coordinates_exists (G : PhaseGradient B) (n : ℕ)
    {r : ℝ} (hr : r ≤ G.radius) {y : Amp} (hy : inBall r y) :
    ∃ T > 0, ∃ f : ℝ → Amp, f 0 =ᵐ[volume] energyCutoff n y ∧
      (∀ t, SmoothEnergy (f t) ∧ energyCutoff n (f t) = f t) ∧
      ∀ t ∈ Icc (-T) T, inBall r (f t) ∧
        HasDerivAt (fun s => coordinates 2 (f s))
          (coordinates 2 (vectorField (energyCutoff n (G.grad (f t))))) t ∧
        B.E (f t) = B.E (energyCutoff n y) := by
  let y₀ := energyCutoff n y
  have hy₀ : inBall r y₀ := cutoff_inBall hy n
  obtain ⟨q, hq₀, T₀, hT₀, hq⟩ := G.cutFlow_phase_exists n
    (G.coordinates_mem ⟨hy₀.1, hy₀.2.trans_le hr⟩)
  have hc₀ := (hq 0 ⟨neg_lt_zero.mpr hT₀, hT₀⟩).continuousAt
  have hn₀ : phaseXTwo (q 0) < r := by
    rw [hq₀, phaseXTwo_coordinates hy₀.1]
    exact hy₀.2
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp
    ((phaseXTwo_continuous.continuousAt.comp' hc₀).eventually (gt_mem_nhds hn₀))
  let T := min T₀ ε / 2
  have hT : 0 < T := half_pos (lt_min hT₀ hε)
  have hTε : T < ε := (half_lt_self (lt_min hT₀ hε)).trans_le (min_le_right _ _)
  have hTT₀ : T < T₀ := (half_lt_self (lt_min hT₀ hε)).trans_le (min_le_left _ _)
  have hsub : Icc (-T) T ⊆ Ioo (-T₀) T₀ := fun _ ht =>
    ⟨(neg_lt_neg hTT₀).trans_le ht.1, ht.2.trans_lt hTT₀⟩
  obtain ⟨f, hf₀, hsupp, hcoord⟩ := G.cutFlow_phase_realize n hy.1 hq₀
    (σ := id) hT₀ hq
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT.le, hT.le⟩
  have hcoord₀ := (hcoord 0 (hsub h0)).trans hq₀
  have hball (s : ℝ) (hs : s ∈ Icc (-T) T) : inBall r (f s) := by
    refine ⟨(hsupp s).1 2, ?_⟩
    rw [← phaseXTwo_coordinates ((hsupp s).1 2), hcoord s (hsub hs)]
    exact hsmall (by rw [Real.dist_eq, sub_zero]; exact (abs_le.mpr hs).trans_lt hTε)
  have hdiff (s : ℝ) (hs : s ∈ Icc (-T) T) :
      HasDerivAt (fun t => coordinates 2 (f t))
        (coordinates 2 (vectorField (energyCutoff n (G.grad (f s))))) s := by
    have hder := hq s (hsub hs)
    rw [← hcoord s (hsub hs), G.cutVector_apply] at hder
    exact hder.congr_of_eventuallyEq (Filter.Eventually.mono (Ioo_mem_nhds (hsub hs).1 (hsub hs).2)
      fun t ht => hcoord t ht)
  have hE (s : ℝ) (hs : s ∈ Icc (-T) T) : HasDerivAt (B.E ∘ f) 0 s := by
    have hb : inBall G.radius (f s) := ⟨(hball s hs).1, (hball s hs).2.trans_le hr⟩
    have he := (G.energy_analytic hb).differentiableAt.hasFDerivAt.comp_hasDerivAt s (hdiff s hs)
    rw [G.slope_eq hb (cutJ_X n (G.grad_X (f s))), pairAmp_cutJ_self, mul_zero] at he
    exact he
  refine ⟨T, hT, f, hf₀, hsupp, ?_⟩
  intro t ht
  refine ⟨hball t ht, hdiff t ht, ?_⟩
  exact (const_of_zero_deriv (convex_Icc (-T) T) hE h0 ht).trans (congrArg B.e hcoord₀)

/-- The cutoff ODE has a locally unique phase trajectory with a smooth
physical representative. The representative stays in the cutoff subspace and
conserves the reduced energy on a closed time interval around the initial time. -/
theorem PhaseGradient.cutFlow_exists (G : PhaseGradient B) (n : ℕ)
    {y : Amp} (hy : inBall G.radius y) :
    ∃ T > 0, ∃ f : ℝ → Amp, f 0 =ᵐ[volume] energyCutoff n y ∧
      ∀ t ∈ Icc (-T) T, inBall G.radius (f t) ∧ SmoothEnergy (f t) ∧
        energyCutoff n (f t) =ᵐ[volume] f t ∧
        HasDerivAt (fun s => coordinates 2 (f s))
          (coordinates 2 (vectorField (energyCutoff n (G.grad (f t))))) t ∧
        B.E (f t) = B.E (energyCutoff n y) := by
  obtain ⟨T, hT, f, h₀, hsupp, hf⟩ := G.cutFlow_coordinates_exists n le_rfl hy
  exact ⟨T, hT, f, h₀, fun t ht =>
    ⟨(hf t ht).1, (hsupp t).1, EventuallyEq.of_eq (hsupp t).2, (hf t ht).2⟩⟩

/-- Differentiation in order-two coordinates lifts to every order while the
path and its velocity are supported by the same cutoff. -/
theorem cutCoordinates_hasDerivAt (n m : ℕ) {f : ℝ → Amp} {t : ℝ} {v : Amp}
    (hf : ∀ᶠ s in 𝓝 t, X 2 (f s) ∧ energyCutoff n (f s) =ᵐ[volume] f s)
    (hv : X 2 v) (hvc : energyCutoff n v =ᵐ[volume] v)
    (hd : HasDerivAt (fun s => coordinates 2 (f s)) (coordinates 2 v) t) :
    HasDerivAt (fun s => coordinates m (f s)) (coordinates m v) t := by
  have h := (cutWeightCoordinates n m).hasFDerivAt.comp_hasDerivAt t hd
  rw [cutWeightCoordinates_supported n m hv hvc] at h
  exact h.congr_of_eventuallyEq (hf.mono fun s hs => (cutWeightCoordinates_supported n m hs.1 hs.2).symm)

private theorem weightedL2Limit_of_coordinates {m : ℕ} {ι : Type} {l : Filter ι}
    {f : ι → Amp} {v : Amp} (hv : X m v) (hf : ∀ᶠ s in l, X m (f s))
    (h : Tendsto (fun s => coordinates m (f s)) l (𝓝 (coordinates m v))) :
    L2Limit l (fun s => xWeight m (f s)) (xWeight m v) := by
  let C := Real.sqrt (Fintype.card Component)
  have hbound : Tendsto (fun s => C * ‖coordinates m (f s) - coordinates m v‖) l (𝓝 0) := by
    simpa only [dist_eq_norm, mul_zero] using (tendsto_iff_dist_tendsto_zero.mp h).const_mul C
  refine ⟨hv, hf, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_⟩
  filter_upwards [hf] with s hs
  have hsub : xWeight m (f s - v) = xWeight m (f s) - xWeight m v := by
    funext k
    simp only [xWeight, weightedAmp, Pi.sub_apply, smul_sub]
  simpa only [xNorm, hsub, coordinates_sub hs hv] using xNorm_le_coordinates (x_sub hs hv)

/-- A physical order-two trajectory of the cutoff vector field satisfies the
canonical derivative limits at every order, including at the endpoints if
its local support and derivatives there are given on full neighborhoods. -/
theorem PhaseGradient.cutFlow_solves_of_coordinates (G : PhaseGradient B) (n : ℕ)
    {r T : ℝ} {z : Amp} {f : ℝ → Amp}
    (h₀ : f 0 =ᵐ[volume] z)
    (hball : ∀ t ∈ Icc (-T) T, inBall r (f t))
    (hcut : ∀ t ∈ Icc (-T) T, ∀ᶠ s in 𝓝 t,
      X 2 (f s) ∧ energyCutoff n (f s) =ᵐ[volume] f s)
    (hder : ∀ t ∈ Icc (-T) T, HasDerivAt (fun s => coordinates 2 (f s))
      (coordinates 2 (vectorField (energyCutoff n (G.grad (f t))))) t) :
    solves r (fun y => energyCutoff n (G.grad y)) z f T := by
  refine ⟨h₀, fun t ht => ⟨hball t ht,
    smoothEnergy_of_cutoff n (hball t ht).1 (hcut t ht).self_of_nhds.2, ?_⟩⟩
  intro m
  let v := vectorField (energyCutoff n (G.grad (f t)))
  have hv : SmoothEnergy v := cutJ_smooth n (G.grad_X (f t))
  have hvc : energyCutoff n v =ᵐ[volume] v := EventuallyEq.of_eq (by
    rw [show v = vectorField (energyCutoff n (G.grad (f t))) from rfl, energyCutoff_vectorField,
      energyCutoff_idem])
  have hd := cutCoordinates_hasDerivAt n m (hcut t ht) (hv 2) hvc (hder t ht)
  have hft : X m (f t) := smoothEnergy_of_cutoff n (hball t ht).1 (hcut t ht).self_of_nhds.2 m
  have hshift : Tendsto (fun h : ℝ => t + h) (𝓝[≠] 0) (𝓝 t) := by
    simpa only [add_zero] using
      (show ContinuousAt (fun h : ℝ => t + h) 0 from (continuous_const.add continuous_id).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
  have hnear := (hshift.eventually (hcut t ht)).mono fun h hh =>
    smoothEnergy_of_cutoff n hh.1 hh.2 m
  apply weightedL2Limit_of_coordinates (hv m)
    (hnear.mono fun h hh => x_smul h⁻¹ (x_sub hh hft))
  refine hd.tendsto_slope_zero.congr' (hnear.mono fun h hh => ?_)
  change h⁻¹ • (coordinates m (f (t + h)) - coordinates m (f t)) =
    coordinates m (h⁻¹ • (f (t + h) - f t))
  rw [coordinates_smul _ (x_sub hh hft), coordinates_sub hh hft]

/-- Every order-two starting amplitude inside a smaller physical ball has a
canonically solved truncated path in that ball on a positive time interval. -/
theorem PhaseGradient.cutFlow_solves_exists (G : PhaseGradient B) (n : ℕ)
    {r : ℝ} (hr : r ≤ G.radius) {y : Amp} (hy : inBall r y) :
    ∃ T > 0, ∃ f : ℝ → Amp,
      solves r (fun a => energyCutoff n (G.grad a)) (energyCutoff n y) f T ∧
      ∀ t ∈ Icc (-T) T, energyCutoff n (f t) =ᵐ[volume] f t ∧ B.E (f t) = B.E (energyCutoff n y) := by
  obtain ⟨T, hT, f, h₀, hsupp, hf⟩ := G.cutFlow_coordinates_exists n hr hy
  refine ⟨T, hT, f, G.cutFlow_solves_of_coordinates n h₀ (fun t ht => (hf t ht).1)
    (fun _ _ => Eventually.of_forall fun s => ⟨(hsupp s).1 2, EventuallyEq.of_eq (hsupp s).2⟩)
    (fun t ht => (hf t ht).2.1), ?_⟩
  exact fun t ht => ⟨EventuallyEq.of_eq (hsupp t).2, (hf t ht).2.2⟩

end QG.Scalar.Geometry.Dirichlet
