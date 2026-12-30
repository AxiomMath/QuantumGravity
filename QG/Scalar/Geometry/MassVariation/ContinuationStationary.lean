import QG.Canonical.BlackHoles.Composite
import QG.Scalar.Geometry.Dirichlet.StationaryEnergy
import Mathlib.Topology.Connected.Clopen

/-! Identification of stationary solves along a connected path and along
the covariance rays of a canonical continuation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open ScalarModel ScalarModel.BH Canonical Canonical.SmallBranch Canonical.BH.RegularFlow Canonical.BH.Calibration

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1300000

/-- A continuous stationary path from the chosen class stays on the same
lift as long as its free data remain in the strong ball. The path needs
continuity of the scalar auxiliary norm and finite derivative norms. -/
theorem StationaryEnergy.lift_eq_of_connected_stationary_path {c : Constants}
    (B : StationaryEnergy c) {E : Type*} [TopologicalSpace E] {S : Set E}
    (hS : IsPreconnected S) {y : E → Amp} {u : E → Aux}
    (hy : ∀ t ∈ S, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    (hu : ∀ t ∈ S, Energy.Stationary c (y t) 0 (u t) ∧
      ∀ p, MemLp (derivative (u t) p) 2 volume)
    (hcoord : ContinuousOn (coordinates 2 ∘ y) S)
    (hnorm : ContinuousOn (fun t => auxNorm (u t)) S)
    {t₀ : E} (ht₀ : t₀ ∈ S) (hsmall : auxNorm (u t₀) < B.stationaryBranch.auxRadius) :
    ∀ t ∈ S, u t = B.lift (y t) := by
  classical
  let _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  obtain ⟨L, hL, hLe⟩ := B.stationaryBranch.continuous
  have hmap : MapsTo (coordinates 2 ∘ y) S
      (coordinates 2 '' {z | inBall B.radius z ∧ SmoothEnergy z}) :=
    fun t ht => ⟨y t, hy t ht, rfl⟩
  have hnormL : Continuous (fun z : AuxPhase => ∑ p, ‖z p‖) :=
    continuous_finsetSum _ fun p _ => (continuous_apply p).norm
  let f (t : S) := auxNorm (u t)
  let g (t : S) := auxNorm (B.lift (y t))
  have hf : Continuous f := hnorm.domRestrict
  have hg : Continuous g := by
    have hc := (hnormL.comp_continuousOn (hL.comp hcoord hmap)).domRestrict
    convert hc using 1
    funext t
    change auxNorm (B.lift (y t)) = ∑ p, ‖L (coordinates 2 (y t)) p‖
    rw [hLe _ (hy t t.property).1 (hy t t.property).2]
    rfl
  have hgsmall (t : S) : g t < B.stationaryBranch.auxRadius :=
    (B.stationaryBranch.chosen _ (hy t t.property).1 (hy t t.property).2).2
  have hidentify (t : S) (ht : f t < B.stationaryBranch.auxRadius) : u t = B.lift (y t) :=
    B.stationaryBranch.unique _ (hy t t.property).1 (hy t t.property).2 _
      (hu t t.property).1 ⟨(hu t t.property).2, ht⟩
  have he : {t : S | f t < B.stationaryBranch.auxRadius} = {t : S | f t = g t} := by
    ext t
    exact ⟨fun ht => congrArg auxNorm (hidentify t ht), fun ht => by
      change f t = g t at ht
      change f t < B.stationaryBranch.auxRadius
      rw [ht]
      exact hgsmall t⟩
  have hc : IsClopen {t : S | f t < B.stationaryBranch.auxRadius} :=
    ⟨he ▸ isClosed_eq hf hg, isOpen_lt hf continuous_const⟩
  have hfull := hc.eq_univ ⟨⟨t₀, ht₀⟩, hsmall⟩
  intro t ht
  apply hidentify ⟨t, ht⟩
  have hmem : (⟨t, ht⟩ : S) ∈ {t : S | f t < B.stationaryBranch.auxRadius} :=
    hfull.symm ▸ mem_univ _
  exact hmem

/-- Once an entrance belongs to the stationary class, continuity of its
auxiliary norm on a covariance ray is enough for eventual class membership.
Finiteness of the ray derivative norms is a separate premise. -/
theorem StationaryEnergy.packet_eventually_smallAux (B : StationaryEnergy units)
    {y v : Amp} {solve : Amp → Aux} (hbase : smallAux B.stationaryBranch.auxRadius (solve y))
    (hfinite : ∀ᶠ t : ℝ in 𝓝 0, ∀ p, MemLp (derivative (solve (packet y v t)) p) 2 volume)
    (hc : ContinuousAt (fun t : ℝ => auxNorm (solve (packet y v t))) 0) :
    ∀ᶠ t : ℝ in 𝓝 0, smallAux B.stationaryBranch.auxRadius (solve (packet y v t)) := by
  have h0 : auxNorm (solve (packet y v 0)) < B.stationaryBranch.auxRadius := by
    simpa only [packet, zero_smul, add_zero] using hbase.2
  exact hfinite.and (hc.eventually (gt_mem_nhds h0))

end QG.Scalar.Geometry.Dirichlet
