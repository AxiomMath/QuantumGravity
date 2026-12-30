import QG.Scalar.Fields.Flight.Ward.FlightFrameWardFamily
import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow

noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace QG.Scalar.Fields
open QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem flight_frame_ward_tests {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) {T h : ℝ} {ψ : ℝ × ℝ → ℝ}
    (cut : StationWaveWindow 0 T h ψ) {r : E → ℝ}
    (hr : ∀ x ∈ K, ContDiffAt ℝ ∞ r x) {f : E × ℝ → ℂ}
    (hf : ∀ p ∈ K ×ˢ Icc 0 T, ContDiffAt ℝ ∞ f p) :
    FlightFrameWardFamily T (fun (x : K) t => (ψ (t,r x) : ℂ) * f (x,t)) := by
  let S : Set ℝ := Prod.fst '' tsupport ψ
  have hS : IsClosed S := (cut.compact.image continuous_fst).isClosed
  have hST : S ⊆ Ioo 0 T := by
    rintro t ⟨p, hp, rfl⟩
    exact ⟨(cut.support p hp).1, (cut.support p hp).2.1⟩
  let g (p : E × ℝ) : ℂ := (ψ (p.2, r p.1) : ℂ) * f p
  have hMap (x : E) (hx : x ∈ K) (t : ℝ) :
      ContDiffAt ℝ ∞ (fun p : E × ℝ => (p.2, r p.1)) (x, t) :=
    contDiffAt_snd.prodMk ((hr x hx).comp (x, t) contDiffAt_fst)
  have hZero (x : E) (hx : x ∈ K) (t : ℝ) (ht : t ∉ S) :
      g =ᶠ[𝓝 (x, t)] (fun _ => 0) := by
    have hOff : (t, r x) ∉ tsupport ψ := fun hp => ht ⟨(t, r x), hp, rfl⟩
    have hCut := notMem_tsupport_iff_eventuallyEq.mp hOff
    filter_upwards [(hMap x hx t).continuousAt.tendsto.eventually hCut] with p hp
    change ψ (p.2, r p.1) = 0 at hp
    simp [g, hp]
  have hSmooth (x : E) (hx : x ∈ K) (t : ℝ) : ContDiffAt ℝ ∞ g (x, t) := by
    by_cases ht : t ∈ Icc 0 T
    · have hCut := cut.smooth.contDiffAt.comp (x, t) (hMap x hx t)
      have hReal := Complex.ofRealCLM.contDiff.contDiffAt.comp (x, t) hCut
      exact hReal.mul (hf (x, t) ⟨hx, ht⟩)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (hZero x hx t (fun hs => ht (Ioo_subset_Icc_self (hST hs))))
  have hLine (x : E) : ContDiff ℝ ∞ (fun t : ℝ => (x, t)) :=
    contDiff_const.prodMk contDiff_id
  refine ⟨fun x => contDiff_iff_contDiffAt.mpr (fun t =>
      (hSmooth x x.property t).comp t (hLine x).contDiffAt),
    ⟨S, hS, hST, fun x t ht => (hZero x x.property t ht).eq_of_nhds⟩, ?_⟩
  let D : ℕ → (E × ℝ → ℂ) :=
    Nat.rec g (fun _ prev p => fderiv ℝ prev p (0, 1))
  have hD (n : ℕ) (x : E) (hx : x ∈ K) (t : ℝ) :
      ContDiffAt ℝ ∞ (D n) (x, t) := by
    induction n with
    | zero => exact hSmooth x hx t
    | succ n ih =>
      change ContDiffAt ℝ ∞ (fun p => fderiv ℝ (D n) p (0, 1)) (x, t)
      exact (ih.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffAt_const
  have hDeriv (n : ℕ) (x : E) (hx : x ∈ K) (t : ℝ) :
      iteratedDeriv n (fun u => g (x, u)) t = D n (x, t) := by
    induction n generalizing t with
    | zero => simp [D]
    | succ n ih =>
      rw [iteratedDeriv_succ, funext ih]
      have hF := (hD n x hx t).differentiableAt (by simp)
      exact (hF.hasFDerivAt.comp t (hasFDerivAt_prodMk_right (𝕜 := ℝ) x t)).hasDerivAt.deriv
  intro n
  have hCont : ContinuousOn (fun p => ‖D n p‖) (K ×ˢ Icc 0 T) := by
    rintro ⟨x, t⟩ ⟨hx, _⟩
    exact (hD n x hx t).continuousAt.continuousWithinAt.norm
  obtain ⟨A, hA⟩ := (hK.prod isCompact_Icc).bddAbove_image hCont
  refine ⟨max A 0, le_max_right _ _, fun x t => ?_⟩
  change ‖iteratedDeriv n (fun u => g (x, u)) t‖ ≤ max A 0
  by_cases ht : t ∈ Icc 0 T
  · rw [hDeriv n x x.property t]
    exact (hA ⟨(x, t), ⟨x.property, ht⟩, rfl⟩).trans (le_max_left _ _)
  · have hz : (fun u => g (x, u)) =ᶠ[𝓝 t] (fun _ => 0) :=
      (hZero x x.property t (fun hs => ht (Ioo_subset_Icc_self (hST hs)))).comp_tendsto
        (hLine x).continuous.continuousAt.tendsto
    rw [hz.iteratedDeriv_eq n, iteratedDeriv_const]
    simp

end QG.Scalar.Fields
