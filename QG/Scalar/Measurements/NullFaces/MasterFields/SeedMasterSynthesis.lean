import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAmplitudeFamily
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackHarmonicRead
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackHarmonicSmooth
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardCompact

/-! Cartesian synthesis on the actual open graph, using a single cutoff
for the entire physical family. -/

noncomputable section

open Filter Set QG.ScalarModel QG.Scalar.Laboratory
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex radialMap)
open QG.Canonical.Null (Bondi Diamond tangentBlock tangentMix)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private seedBondi_pair_add from QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiMove

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b s : ℝ} {χ : Test} {θ : Param} {positive : Bool}
  {P : SeedDiamondRawInputs e z τ b} {hχ : Completion χ} {hz : Seed c χ θ z}
  {O : Set QuotientPoint} {Y : ModeIndex → QuotientPoint → ℝ}

/-- Pass a whole quotient neighborhood, uniform in direction, to
Cartesian neighborhoods of every ray. -/
theorem seedMaster_ray_eventually (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {a : QuotientPoint}
    (ha : a ∈ (P.realize hχ hz).patch) {Q : Four → Prop}
    (hQ : ∀ᶠ p in 𝓝 a, p ∈ (P.realize hχ hz).patch →
      ∀ n : Space3, ‖n‖ = 1 → Q (radialMap P.q p n))
    {n : Space3} (hn : ‖n‖ = 1) :
    ∀ᶠ y in 𝓝 (radialMap P.q a n), Q y := by
  obtain ⟨U,hU,hOpen,haU⟩ := mem_nhds_iff.mp (hQ.and
    ((P.realize hχ hz).chart.1.eventually_mem ha))
  have hIm := seedMasterRayImage_open P hχ hz hOpen (fun p hp => (hU hp).2)
  filter_upwards [hIm.mem_nhds (show radialMap P.q a n ∈ seedMasterRayImage P U from
    ⟨a,haU,n,hn,rfl⟩)] with y hy
  obtain ⟨p,hp,m,hm,rfl⟩ := hy
  exact (hU hp).1 (hU hp).2 m hm

private theorem metricPair_sum (I : Finset ModeIndex) (M : ModeIndex → Metric4)
    (p v w : Four) :
    metricPair ((∑ j ∈ I, M j) p) v w = ∑ j ∈ I, metricPair (M j p) v w := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [metricPair]
  | @insert j I hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Pi.add_apply, seedBondi_pair_add, ih]

private theorem tangentBlock_sum (D : Diamond e b z) (I : Finset ModeIndex)
    (M : ModeIndex → Metric4) (a : QuotientPoint) (n : Space3) :
    tangentBlock D (∑ j ∈ I, M j) a n = ∑ j ∈ I, tangentBlock D (M j) a n := by
  ext i k
  simp only [tangentBlock, Matrix.of_apply, metricPair_sum, Matrix.sum_apply]

namespace SeedMasterAmplitudeFamily

/-- One Cartesian variation. Each high even pair appears once. -/
def physical (U : SeedMasterAmplitudeFamily P hχ hz positive s Y) (H : Harmonics) :
    Source := ∑ j ∈ U.modes, (U.amplitude j).metric P H j

theorem bondi (U : SeedMasterAmplitudeFamily P hχ hz positive s Y) (H : Harmonics) :
    Bondi (P.realize hχ hz) (U.physical H).1 := by
  intro a ha n hn
  have hj (j : ModeIndex) := (U.amplitude j).metric_bondi P hχ hz H j a ha n hn
  simp only [physical, Prod.fst_sum, tangentMix, metricPair_sum, tangentBlock_sum,
    Matrix.trace_sum]
  exact ⟨Finset.sum_eq_zero fun j _ => (hj j).1,
    fun i => Finset.sum_eq_zero fun j _ => (hj j).2.1 i,
    Finset.sum_eq_zero fun j _ => (hj j).2.2⟩

theorem smoothAt (U : SeedMasterAmplitudeFamily P hχ hz positive s Y)
    {r : ℝ} (hr : r ∈ Ioo 0 P.rim) :
    ∀ᶠ p in 𝓝 (s*(P.rim-r),r), ∀ j ∈ U.modes, (U.amplitude j).SmoothAt p :=
  (eventually_all_finset U.modes).mpr fun j hj => (U.realizes j hj r hr).1.mono fun _ h => h.1

theorem regular (U : SeedMasterAmplitudeFamily P hχ hz positive s Y) (H : Harmonics)
    (A : SeedMasterAnnularChart P hχ hz positive s O) {r : ℝ} (hr : r ∈ Ioo 0 P.rim)
    {n : Space3} (hn : ‖n‖ = 1) :
    let W := U.physical H
    ∀ᶠ q in 𝓝 (radialMap P.q (s*(P.rim-r),r) n),
      ContDiffAt ℝ ∞ W.1 q ∧ ContDiffAt ℝ ∞ W.2 q ∧ (W.1 q).IsSymm := by
  intro W
  refine seedMaster_ray_eventually P hχ hz (A.patch (A.graph r hr).1) ?_ hn
  filter_upwards [U.smoothAt hr] with p hp hpatch m hm
  have h (j : ModeIndex) (hj : j ∈ U.modes) :=
    (U.amplitude j).metric_smoothAt P hχ hz H j hpatch hm (hp j hj)
  simp only [W, physical, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
  refine ⟨?_,?_,?_⟩
  · have hs := ContDiffAt.sum (fun j hj => (h j hj).1)
    simp only [← Finset.sum_apply] at hs
    exact hs
  · have hs := ContDiffAt.sum (fun j hj => (h j hj).2)
    simp only [← Finset.sum_apply] at hs
    exact hs
  unfold Matrix.IsSymm
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun j _ => (U.amplitude j).metric_symmetric P hχ hz H j hpatch hm

theorem vanishes (U : SeedMasterAmplitudeFamily P hχ hz positive s Y) (H : Harmonics)
    (A : SeedMasterAnnularChart P hχ hz positive s O) {r : ℝ} (hr : r ∈ Ioo 0 P.rim)
    {n : Space3} (hn : ‖n‖ = 1) (hout : r ∉ U.annulus) :
    let q := radialMap P.q (s*(P.rim-r),r) n
    (U.physical H).1 =ᶠ[𝓝 q] 0 ∧ (U.physical H).2 =ᶠ[𝓝 q] 0 := by
  intro q
  have hZero : ∀ᶠ y in 𝓝 q, (U.physical H).1 y = 0 ∧ (U.physical H).2 y = 0 := by
    refine seedMaster_ray_eventually P hχ hz (A.patch (A.graph r hr).1) ?_ hn
    have h (j : ModeIndex) (hj : j ∈ U.modes) :=
      U.empty r hr hout j hj
    have he (j : ModeIndex) (hj : j ∈ U.modes) :
        ∀ᶠ p in 𝓝 (s*(P.rim-r),r), let v := U.amplitude j
          v.shear p = 0 ∧ v.scalar p = 0 ∧ v.shift p = 0 ∧ v.lapse p = 0 ∧ v.clock p = 0 := by
      obtain ⟨hx,hy,hu,hl,hw⟩ := h j hj
      filter_upwards [hx,hy,hu,hl,hw] with p hx' hy' hu' hl' hw'
      exact ⟨hx',hy',hu',hl',hw'⟩
    filter_upwards [(eventually_all_finset U.modes).mpr he] with p hp hpatch m hm
    have hz' (j : ModeIndex) (hj : j ∈ U.modes) :=
      (U.amplitude j).metric_zero P hχ hz H j hpatch hm (hp j hj).1 (hp j hj).2.1
        (hp j hj).2.2.1 (hp j hj).2.2.2.1 (hp j hj).2.2.2.2
    simp only [physical, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
    exact ⟨Finset.sum_eq_zero fun j hj => (hz' j hj).1,
      Finset.sum_eq_zero fun j hj => (hz' j hj).2⟩
  exact ⟨hZero.mono fun _ h => h.1,hZero.mono fun _ h => h.2⟩

/-- The cutoff is taken inside the given ray image and preserves every
spacetime germ needed for the graph data and equations. -/
theorem compactVariation (U : SeedMasterAmplitudeFamily P hχ hz positive s Y)
    (H : Harmonics) (A : SeedMasterAnnularChart P hχ hz positive s O) :
    ∃ v : Source, MetricSource v.1 ∧ HasCompactSupport v.2 ∧
      (∀ n : ℕ, ContDiff ℝ n v.2) ∧ locus v ⊆ seedMasterRayImage P O ∧
      ∀ r ∈ Ioo 0 P.rim, ∀ n : Space3, ‖n‖ = 1 →
        let y := radialMap P.q (s*(P.rim-r),r) n
        v.1 =ᶠ[𝓝 y] (U.physical H).1 ∧ v.2 =ᶠ[𝓝 y] (U.physical H).2 :=
  seedMaster_wardCompact P hχ hz A.slope A.isOpen A.patch (fun r hr => (A.graph r hr).1)
    U.compact U.interior (U.physical H) fun _ hr _ hn =>
      ⟨U.regular H A hr hn,U.vanishes H A hr hn⟩

end SeedMasterAmplitudeFamily

end QG.Scalar.Measurements.Stations
