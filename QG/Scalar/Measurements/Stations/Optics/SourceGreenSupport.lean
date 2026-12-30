import QG.Scalar.Measurements.Stations.Optics.SourceConeClock
import QG.Scalar.Measurements.NullFaces.Charts.FaceWardCurvedRim

/-! The advanced Green variation has zero germ on the closed upper
frontier of the diamond. The retarded one has zero germ on the closed
lower frontier. These assertions also cover both tips. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.Null QG.Scalar.Geometry Fields QG.Scalar.Laboratory
open private ward_reflect_interior from QG.Scalar.Measurements.NullFaces.Charts.FaceWardCurvedRim

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {b τ : ℝ} {D : Diamond e b z} {χ : Test} {θ : Param}
  {p q : Four}

theorem stationCone_open (D : Diamond e b z) : IsOpen D.domain := by
  rw [D.diamond]
  exact isOpen_interior

theorem stationCone_reflect (hz : Seed c χ θ z) (hI : D.slab = Ioo (-τ) τ)
    (hT : D.past = -D.future) :
    MapsTo reflectADML D.domain D.domain ∧
    MapsTo reflectADML (frontier D.domain) (frontier D.domain) ∧
    ∀ {p q}, Reaches D.g D.slab p q → Reaches D.g D.slab (reflectADML q) (reflectADML p) := by
  have hs : ∀ t ∈ D.slab, -t ∈ D.slab := by
    rw [hI]
    exact fun t ht => ⟨neg_lt_neg ht.2,neg_lt.mp (by simpa using ht.1)⟩
  have hm (p : Four) (hp : p.1 ∈ D.slab) (v : Four) :
      metricPair (D.g (reflectADML p)) (-reflectADML v) (-reflectADML v) =
        metricPair (D.g p) v v :=
    seedArrival_waitMetric_reflection hz (D.regular.2.2.2.2.2.2.2 _ hp) p.2 v
  have hd : MapsTo reflectADML D.domain D.domain := by
    rw [D.diamond,hT]
    exact ward_reflect_interior hs hm
  refine ⟨hd,?_,fun {_ _} => seedArrival_reaches_reflection hs hm⟩
  rw [(stationCone_open D).frontier_eq]
  intro p hp
  refine ⟨hd.closure reflectADML.continuous hp.1,fun h => hp.2 ?_⟩
  simpa using hd h

/-- In the upper half, a margin to the upper tip also gives a margin
from the lower tip. At the equator use reflection directly. -/
theorem StationConeControl.upper (h : StationConeControl D)
    (hz : Seed c χ θ z) (hI : D.slab = Ioo (-τ) τ) (hT : D.past = -D.future)
    (ht : p.1 ∈ D.slab) (hp : 0 ≤ p.1)
    (hu : p ∈ interior {r | Reaches D.g D.slab r (D.future,0)}) :
    p ∈ D.domain := by
  have hr : -p.1 ∈ D.slab := by
    rw [hI] at ht ⊢
    exact ⟨neg_lt_neg ht.2,by simpa using neg_lt_neg ht.1⟩
  have hv : reflectADML p ∈ interior {r | Reaches D.g D.slab r (D.future,0)} := by
    rcases hp.eq_or_lt with he | hl
    · have he' : reflectADML p = p := Prod.ext (by simp [← he]) rfl
      exact he'.symm ▸ hu
    · exact h.earlier ht (interior_subset (s := {r | Reaches D.g D.slab r (D.future,0)}) hu) hr (neg_lt_zero.mpr hl |>.trans hl)
  have hf {r s : Four} (he : Reaches D.g D.slab r s) := (stationCone_reflect hz hI hT).2.2 he
  have he : ∀ᶠ r in 𝓝 p, Reaches D.g D.slab (reflectADML r) (D.future,0) :=
    reflectADML.continuous.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hv)
  rw [D.diamond]
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [he,mem_interior_iff_mem_nhds.mp hu] with r hr₁ hr₂
  refine ⟨?_,hr₂⟩
  rw [hT]
  simpa [Canonical.Null.Diamond.g] using hf hr₁

/-- One open neighbourhood of each upper frontier point excludes
the entire compact source from its future. -/
theorem StationConeControl.upper_exclusion (h : StationConeControl D)
    (hz : Seed c χ θ z) (hI : D.slab = Ioo (-τ) τ) (hT : D.past = -D.future)
    {K : Set Four} (hK : IsCompact K) (hKD : K ⊆ D.domain)
    (hp : p ∈ frontier D.domain) (ht : 0 ≤ p.1) :
    ∀ᶠ r in 𝓝 p, ∀ q ∈ K, ¬Reaches D.g D.slab r q := by
  rw [(stationCone_open D).frontier_eq] at hp
  have hd := D.regular.2.1 (stationPrior_domain_dates D hp.1)
  apply hK.eventually_forall_of_forall_eventually
  intro q hq
  have hn : (p,q) ∉ closure (futureReachGraph (stationConeWait D)) :=
    fun he => hp.2 (h.upper hz hI hT hd ht (h.predecessor hd (hKD hq) he))
  exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hn)
    fun _ he hh => he (subset_closure hh)

/-- The two signed Green carriers stay off the corresponding closed
half of the frontier, even for sources meeting the equator. -/
theorem station_green_frontier (h : StationConeControl D)
    (hz : Seed c χ θ z) (hI : D.slab = Ioo (-τ) τ) (hT : D.past = -D.future)
    {J R A : Source} (hJ : completeIn D J) (hR : Green c D.g D.field D.slab J R true)
    (hA : Green c D.g D.field D.slab J A false) (hp : p ∈ frontier D.domain) :
    (p.1 ≤ 0 → ZeroPerturbationGerm R p) ∧ (0 ≤ p.1 → ZeroPerturbationGerm A p) := by
  have hK : IsCompact (locus J) := hJ.1.1.1.union hJ.1.2.1
  have hd : ∀ᶠ r : Four in 𝓝 p, r.1 ∈ D.slab :=
    continuous_fst.continuousAt.preimage_mem_nhds
      (D.regular.1.mem_nhds (D.regular.2.1 (stationPrior_domain_dates D (frontier_subset_closure hp))))
  constructor
  · intro ht
    obtain ⟨hD,hF,hFlip⟩ := stationCone_reflect hz hI hT
    have hsep := h.upper_exclusion hz hI hT (hK.image reflectADML.continuous)
      ((hD.mono_left hJ.2).image_subset) (hF hp) (neg_nonneg.mpr ht)
    have hzero : ∀ᶠ r in 𝓝 p, (R.1 r,R.2 r) = (0 : Tensor × ℝ) := by
      filter_upwards [hd,reflectADML.continuous.continuousAt.preimage_mem_nhds hsep] with r hr hmiss
      by_contra hn
      obtain ⟨q,hq,he⟩ := (hR.2 r hr).2.2 hn
      exact hmiss _ (mem_image_of_mem reflectADML hq) (hFlip he)
    exact ⟨hzero.mono fun _ he => congrArg Prod.fst he,hzero.mono fun _ he => congrArg Prod.snd he⟩
  · intro ht
    have hzero : ∀ᶠ r in 𝓝 p, (A.1 r,A.2 r) = (0 : Tensor × ℝ) := by
      filter_upwards [hd,h.upper_exclusion hz hI hT hK hJ.2 hp ht] with r hr hmiss
      by_contra hn
      obtain ⟨q,hq,he⟩ := (hA.2 r hr).2.2 hn
      exact hmiss q hq he
    exact ⟨hzero.mono fun _ he => congrArg Prod.fst he,hzero.mono fun _ he => congrArg Prod.snd he⟩

end QG.Scalar.Measurements.Stations
