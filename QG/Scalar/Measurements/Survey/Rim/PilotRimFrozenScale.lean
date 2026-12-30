import QG.Scalar.Measurements.Stations.StationPriorBoundedJets
import QG.Scalar.Measurements.Survey.Rim.PilotRimJetCostCalculus

/-! Compact bounds for the time derivatives of the frozen Hessian on the weighted scale. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open Filter Set
open scoped ContDiff Topology

open private rimCost_iteratedLinear from QG.Scalar.Measurements.Survey.Rim.PilotRimJetCostCalculus

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

private theorem rimFrozen_timeBound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Param} (hU : IsCompact U) {T : ℝ} {A : Param × ℝ → E}
    (hA : ∀ p ∈ U ×ˢ Icc (0:ℝ) T, ContDiffAt ℝ ∞ A p) (r : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ θ ∈ U, ∀ t ∈ Ioo (0:ℝ) T,
      ‖iteratedDeriv r (fun s => A (θ,s)) t‖ ≤ K := by
  let direction : Param × ℝ := (0, 1)
  let jets (n : ℕ) : Param × ℝ → E :=
    Nat.rec A (fun _ B p => fderiv ℝ B p direction) n
  have hSmooth (n : ℕ) (p : Param × ℝ) (hp : p ∈ U ×ˢ Icc (0:ℝ) T) :
      ContDiffAt ℝ ∞ (jets n) p := by
    induction n with
    | zero => exact hA p hp
    | succ n ih =>
      change ContDiffAt ℝ ∞ (fun p => fderiv ℝ (jets n) p direction) p
      exact (ContinuousLinearMap.apply ℝ E direction).contDiff.contDiffAt.comp p
        (ih.fderiv_right le_rfl)
  have hIter (n : ℕ) (θ : Param) (hθ : θ ∈ U) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      iteratedDeriv n (fun s => A (θ,s)) t = jets n (θ,t) := by
    induction n generalizing t with
    | zero => rw [iteratedDeriv_zero]; rfl
    | succ n ih =>
      have hLine : HasDerivAt (fun s => (θ,s)) direction t :=
        (hasDerivAt_const t θ).prodMk (hasDerivAt_id' t)
      have hDiff := (hSmooth n (θ,t) ⟨hθ,Ioo_subset_Icc_self ht⟩).differentiableAt (by simp)
      have hDerive : HasDerivAt (fun s => jets n (θ,s)) (jets (n+1) (θ,t)) t :=
        hDiff.hasFDerivAt.comp_hasDerivAt t hLine
      have hEq : iteratedDeriv n (fun s => A (θ,s)) =ᶠ[𝓝 t] fun s => jets n (θ,s) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact ih s hs
      rw [iteratedDeriv_succ]
      exact (hDerive.congr_of_eventuallyEq hEq).deriv
  have hCont : ContinuousOn (jets r) (U ×ˢ Icc (0:ℝ) T) :=
    fun p hp => (hSmooth r p hp).continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ := (hU.prod isCompact_Icc).exists_bound_of_continuousOn hCont
  exact ⟨max 0 K, le_max_left _ _, fun θ hθ t ht => by
    rw [hIter r θ hθ t ht]
    exact (hK (θ,t) ⟨hθ,Ioo_subset_Icc_self ht⟩).trans (le_max_right _ _)⟩

private def rimFrozen_lower : ℕ → Phase →L[ℝ] Phase
  | 0 => ContinuousLinearMap.id ℝ Phase
  | r+1 => rimFrozen_lower r ∘L scaleBase

private theorem rimFrozen_lower_coordinates (m r : ℕ) {q : Amp} (hq : SmoothEnergy q) :
    rimFrozen_lower r (coordinates (m+r) q) = coordinates m q := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change rimFrozen_lower r (scaleBase (coordinates (m+r+1) q)) = _
    rw [← coordinates_lower (hq (m+r+1)), ih]

private theorem rimFrozen_scaleBound {c : Constants} {F : EinsteinFlow c}
    {U : Set Param} (hU : IsCompact U) {T : ℝ} (y : Param → ℝ → Amp)
    (hy : ∀ θ ∈ U, ∀ t ∈ Icc (0:ℝ) T, inBall F.gradient.radius (y θ t) ∧ SmoothEnergy (y θ t))
    (m r : ℕ) (hmr : 2 ≤ m+r) (Y : Param × ℝ → Phase)
    (hY : ∀ θ ∈ U, ∀ t ∈ Icc (0:ℝ) T, ContDiffAt ℝ ∞ Y (θ,t))
    (hYeq : ∀ θ ∈ U, ∀ t ∈ Icc (0:ℝ) T, Y (θ,t) = coordinates (m+r) (y θ t)) :
    ∃ K ≥ (0:ℝ), ∀ θ ∈ U, ∀ t ∈ Ioo (0:ℝ) T, ∀ q, SmoothEnergy q →
      ‖iteratedDeriv r (fun s => coordinates m (F.gradient.linearization (y θ s) q)) t‖ ≤
        K * xNorm (m+r) q := by
  let k := m+r-2
  have hk : 2+k = m+r := by dsimp only [k]; omega
  let A (p : Param × ℝ) := (rimFrozen_lower r).comp (fderiv ℝ (F.gradient.gradScale k) (Y p))
  have hReg : ∀ p ∈ U ×ˢ Icc (0:ℝ) T, ContDiffAt ℝ ∞ A p := by
    rintro ⟨θ,t⟩ ⟨hθ,ht⟩
    have hMem : scaleDrop k (Y (θ,t)) ∈ Metric.ball (0 : Phase) F.gradient.radius := by
      rw [hYeq θ hθ t ht, ← hk, scaleDrop_coordinates k (hy θ hθ t ht).2]
      exact F.gradient.coordinates_mem (hy θ hθ t ht).1
    have hAnalytic := (F.gradient.gradScale_analyticAt k hMem).fderiv
    exact (ContinuousLinearMap.compL ℝ Phase Phase Phase (rimFrozen_lower r)).contDiff.contDiffAt.comp
      (θ,t) (hAnalytic.contDiffAt.comp (θ,t) (hY θ hθ t ht))
  obtain ⟨K, hK, hBound⟩ := rimFrozen_timeBound hU hReg r
  refine ⟨K, hK, ?_⟩
  intro θ hθ t ht q hq
  let Aθ (s : ℝ) := A (θ,s)
  have hθReg : ContDiffAt ℝ ∞ Aθ t :=
    (hReg (θ,t) ⟨hθ,Ioo_subset_Icc_self ht⟩).comp t (contDiffAt_const.prodMk contDiffAt_id)
  have hEq : (fun s => coordinates m (F.gradient.linearization (y θ s) q)) =ᶠ[𝓝 t]
      (fun s => Aθ s (coordinates (m+r) q)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hyₛ := hy θ hθ s (Ioo_subset_Icc_self hs)
    have hL := F.gradient.linearization_smoothEnergy hyₛ.1 hyₛ.2 hq
    have hCoords := F.gradient.linearization_coordinates_succ k hyₛ.1 hyₛ.2 hq
    rw [hk] at hCoords
    change coordinates m (F.gradient.linearization (y θ s) q) =
      rimFrozen_lower r (fderiv ℝ (F.gradient.gradScale k) (Y (θ,s)) (coordinates (m+r) q))
    rw [hYeq θ hθ s (Ioo_subset_Icc_self hs), ← hCoords, rimFrozen_lower_coordinates m r hL]
  rw [hEq.iteratedDeriv_eq r]
  have hEval := rimCost_iteratedLinear (ContinuousLinearMap.apply ℝ Phase (coordinates (m+r) q))
    (n := r) (hθReg.of_le (by simp))
  change iteratedDeriv r (fun s => Aθ s (coordinates (m+r) q)) t =
    iteratedDeriv r Aθ t (coordinates (m+r) q) at hEval
  rw [hEval]
  exact ((iteratedDeriv r Aθ t).le_opNorm _).trans
    (mul_le_mul (hBound θ hθ t ht) (coordinates_norm_le_xNorm (hq (m+r))) (norm_nonneg _) hK)

end QG.Scalar.Measurements.Stations
