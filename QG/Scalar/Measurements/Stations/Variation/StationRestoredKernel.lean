import QG.Scalar.Measurements.NullFaces.Flux.SeedKillingTime
import QG.Scalar.Measurements.NullFaces.Flux.SeedKillingVacuum
import QG.Scalar.Measurements.Stations.Variation.StationRestoredGauge
import QG.Scalar.Measurements.NullFaces.Curvature.SeedStokesSupport

/-! Detect a pure gauge with vanishing rim germ on the two physical families. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open Fields QG.Scalar.Laboratory QG.Boson QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.BH.RegularFlow

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {z : Label}

open Bornology ScalarModel.Null Canonical.Null
variable {χ : Test} {θ : Param} {C : ℝ}

/-- Compactness gives a single smaller sphere outside which both components
of the causal difference have vanishing spacetime germs at date zero. -/
private theorem station_exterior_germ (hb : 0 < b) {h : Source}
    (h0 : ∀ y ∉ Metric.ball (0 : Space3) b, ZeroPerturbationGerm h (0,y)) :
    ∃ a ∈ Ioo 0 b, ∀ y : Space3, a < ‖y‖ → ZeroPerturbationGerm h (0,y) := by
  let U := _root_.interior {p | h.1 p = 0 ∧ h.2 p = 0}
  let K := (fun y : Space3 => ((0,y) : Four)) ⁻¹' Uᶜ
  have hclosed : IsClosed K :=
    isOpen_interior.isClosed_compl.preimage (continuous_const.prodMk continuous_id)
  have hsub (y : Space3) (hy : y ∈ K) : ‖y‖ < b := by
    by_contra! hge
    obtain ⟨hm,hf⟩ := h0 y (by simpa [Metric.mem_ball] using hge)
    exact hy (mem_interior_iff_mem_nhds.mpr (hm.and hf))
  have hc : IsCompact K := (isCompact_closedBall (0 : Space3) b).of_isClosed_subset hclosed
    (fun y hy => by simpa [Metric.mem_closedBall] using (hsub y hy).le)
  have hm : ∃ a ∈ Ioo 0 b, ∀ y ∈ K, ‖y‖ ≤ a := by
    rcases K.eq_empty_or_nonempty with he|hne
    · exact ⟨b/2,⟨half_pos hb,half_lt_self hb⟩,by simp [he]⟩
    obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn hne continuous_norm.continuousOn
    exact ⟨max (b/2) ‖y‖,⟨(half_pos hb).trans_le (le_max_left _ _),
      max_lt (half_lt_self hb) (hsub y hy)⟩,fun _ hz => (hmax hz).trans (le_max_right _ _)⟩
  obtain ⟨a,ha,hmax⟩ := hm
  refine ⟨a,ha,fun y hy => ?_⟩
  have hmem : (0,y) ∈ U := by
    by_contra hn
    exact hy.not_ge (hmax y hn)
  have hnear := mem_interior_iff_mem_nhds.mp hmem
  exact ⟨mem_of_superset hnear (fun _ hp => hp.1),mem_of_superset hnear (fun _ hp => hp.2)⟩

/-- For the actual causal difference, restoration on the signed wait and
equatorial decay supply the open collar required by the canonical gauge. -/
theorem stationRestored_pureGauge (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    (z = 0 ∨ Strict D C true) → StationConeControl D →
    ∀ {J R A : Source}, completeIn D J →
      Green c D.g D.field D.slab J R true → Green c D.g D.field D.slab J A false →
      StationRestoredGauge D (A-R) → pureGauge D.g D.field D.domain b (A-R) := by
  intro D hcase hCone J R A hJ hR hA hg
  obtain ⟨a,ha,h0⟩ := station_exterior_germ P.radius_pos
    (P.signedGreen_equator_zero_germ hχ hz hCone hJ hR hA)
  obtain ⟨X,hX,hdecay,heq⟩ := hg
  have ht : (0 : ℝ) ∈ D.slab := D.regular.2.1 ⟨D.regular.2.2.1.le,D.regular.2.2.2.1.le⟩
  have hl (y : Space3) (hy : a < ‖y‖) : lie D.g X =ᶠ[𝓝 (0,y)] 0 := by
    have hnear : ∀ᶠ p in 𝓝 ((0,y) : Four), p.1 ∈ D.slab :=
      continuous_fst.continuousAt.preimage_mem_nhds (D.regular.1.mem_nhds ht)
    filter_upwards [hnear,(h0 y hy).1] with p hp hm
    exact (heq p hp).1.symm.trans hm
  have hf (y : Space3) (hy : a < ‖y‖) : fderiv ℝ D.field (0,y) (X (0,y)) = 0 :=
    (heq (0,y) ht).2.symm.trans (h0 y hy).2.eq_of_nhds
  have hgerm (y : Space3) (hy : ‖y‖ = b) : X =ᶠ[𝓝 (0,y)] 0 := by
    rcases hcase with hv|hs
    · subst z
      exact station_seed_vacuum_killing_germ P hχ hz ha.1 hX hdecay hl y (ha.2.trans_eq hy.symm)
    · exact station_seed_positive_killing_germ D hχ hz hs ha.1 ha.2 hX hdecay hl hf hy
  have hsub : D.domain ⊆ Prod.fst ⁻¹' D.slab :=
    fun _ hp => D.regular.2.1 (stationPrior_domain_dates D (subset_closure hp))
  refine ⟨X,fun m => (hX.mono hsub).of_le (by simp),
    ⟨_root_.interior {p | X p = 0},isOpen_interior,?_,fun q hp => show q ∈ {p | X p = 0} from interior_subset hp.2⟩,
    fun p hp => heq p (hsub hp)⟩
  rintro ⟨t,y⟩ ⟨ht₀,hy⟩
  change t = 0 at ht₀
  subst t
  exact mem_interior_iff_mem_nhds.mpr (hgerm y hy)

end QG.Scalar.Measurements.Stations
