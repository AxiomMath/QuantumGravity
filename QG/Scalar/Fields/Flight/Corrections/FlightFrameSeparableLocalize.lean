import QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparableBounds

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000


open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

private theorem frame_cutoff_germ {V : Type*} [TopologicalSpace V] {χ : Space3 → ℂ}
    {k : V → Space3} {z : V} (hk : ContinuousAt k z) (hz : k z ∉ tsupport χ) (g : V → ℂ) :
    (fun q => χ (k q) * g q) =ᶠ[𝓝 z] (fun _ => 0) := by
  filter_upwards [hk.tendsto.eventually (notMem_tsupport_iff_eventuallyEq.mp hz)] with q hq
  change χ (k q) = 0 at hq
  rw [hq, zero_mul]

theorem FlightFrameSeparable.localize {F : E → Space3 → Space3 → ℂ} {G : Space3 → ℂ}
    (h : FlightFrameSeparable I F G) (hI : IsOpen I)
    {K : Set E} (hK : IsCompact K) (hKI : K ⊆ I)
    {χ : Space3 → ℂ} (hχ : ContDiff ℝ ∞ χ) (hcomp : HasCompactSupport χ)
    (hzero : (0:Space3) ∉ tsupport χ) :
    let H := fun t (z : Space3 × Space3) => χ z.2 * F t z.1 z.2
    ContDiffOn ℝ ∞ (fun p : E × Space3 × Space3 => H p.1 p.2) (I ×ˢ univ) ∧
    ∃ T : ℕ → ℝ, (∀ n, 0 ≤ T n) ∧ ∀ t ∈ K, ∀ n z,
      ‖iteratedFDeriv ℝ n (H t) z‖ ≤ T n := by
  dsimp only
  have hLoc : FlightFrameSeparable I (fun t x k => χ k * F t x k) (fun k => χ k * G k) :=
    (FlightFrameSeparable.momentum hχ.contDiffOn).mul h
  have hOpen : IsOpen (I ×ˢ (univ : Set Space3) ×ˢ ({0}ᶜ : Set Space3)) :=
    hI.prod (isOpen_univ.prod isClosed_singleton.isOpen_compl)
  refine ⟨?_, ?_⟩
  · intro p hp
    by_cases hSupp : p.2.2 ∈ tsupport χ
    · have hk : p.2.2 ≠ 0 := fun he => hzero (he ▸ hSupp)
      exact (hLoc.smooth.1.contDiffAt
        (hOpen.mem_nhds ⟨hp.1, mem_univ p.2.1, hk⟩)).contDiffWithinAt
    · exact ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (frame_cutoff_germ (z := p) continuous_snd.snd.continuousAt hSupp (fun q => F q.1 q.2.1 q.2.2))).contDiffWithinAt
  · obtain ⟨T, hT₀, hT⟩ := hLoc.bounds hI hK hKI hcomp hzero
    refine ⟨T, hT₀, fun t ht n z => ?_⟩
    by_cases hSupp : z.2 ∈ tsupport χ
    · exact hT t ht n z.1 z.2 hSupp
    · have he := frame_cutoff_germ (z := z) continuous_snd.continuousAt hSupp (fun q => F t q.1 q.2)
      rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact hT₀ n

end QG.Scalar.Fields
