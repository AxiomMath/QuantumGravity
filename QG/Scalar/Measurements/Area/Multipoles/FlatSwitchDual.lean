import QG.Scalar.Measurements.Area.Multipoles.FlatMarkWard
import QG.Scalar.Measurements.Area.Multipoles.FlatWaveLocality
import QG.Scalar.Fields.Peierls.WaitPhaseDensity

/-! The compact interior strip and the inverse-label uniqueness for the
canonical fixed-mark Ward switch. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Null Boson QG.Boson.Labels
open QG.Canonical QG.Canonical.Null QG.Scalar.Fields QG.Scalar.Geometry.Dirichlet

/-- One inner radius works for every component of both slots of the
actual scalar and TT Cauchy pair. -/
theorem flat_pairSupport_shrink {b : ℝ} (hb : 0 < b) {u : Label}
    (hu : pairSupport (Metric.ball 0 b) u) :
    ∃ r, 0 < r ∧ r < b ∧ pairSupport (Metric.ball 0 r) u := by
  let K (s : Slice) := ⋃ i : Component, tsupport (sliceComponent i s)
  have hK (s : Slice) (hs : SliceSupport s (Metric.ball 0 b)) : K s ⊆ Metric.ball 0 b := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    rcases i with ⟨i,j⟩ | i
    · exact hs.2 i j hi
    · exact hs.1 hi
  have hC (s : Slice) (hs : SliceSupport s (Metric.ball 0 b)) : IsCompact (K s) := by
    refine isCompact_iUnion fun i => ?_
    apply (isCompact_closedBall (0 : Space3) b).of_isClosed_subset (isClosed_tsupport _)
    intro y hy
    exact Metric.ball_subset_closedBall (hK s hs (mem_iUnion.mpr ⟨i, hy⟩))
  let U := insert (0 : Space3) (K u.1 ∪ K u.2)
  have hU : IsCompact U := ((hC u.1 hu.1).union (hC u.2 hu.2)).insert 0
  obtain ⟨y, hy, hMax⟩ := hU.exists_isMaxOn (insert_nonempty _ _) continuous_norm.continuousOn
  have hUy : U ⊆ Metric.ball 0 b := by
    rintro z hz
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact Metric.mem_ball_self hb
    · exact hz.elim (fun h => hK u.1 hu.1 h) (fun h => hK u.2 hu.2 h)
  have hyb : ‖y‖ < b := by simpa only [Metric.mem_ball, dist_zero_right] using hUy hy
  let r := (‖y‖ + b) / 2
  refine ⟨r, by dsimp [r]; linarith [norm_nonneg y], by dsimp [r]; linarith, ?_⟩
  have hR : U ⊆ Metric.ball 0 r := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [r]
    have hzNorm : ‖z‖ ≤ ‖y‖ := hMax hz
    linarith
  have hSlice {s : Slice} (hs : K s ⊆ U) : SliceSupport s (Metric.ball 0 r) :=
    ⟨fun z hz => hR (hs (mem_iUnion.mpr ⟨sc, hz⟩)),
      fun i j z hz => hR (hs (mem_iUnion.mpr ⟨tt i j, hz⟩))⟩
  exact ⟨hSlice (fun _ hz => mem_insert_of_mem _ (Or.inl hz)),
    hSlice (fun _ hz => mem_insert_of_mem _ (Or.inr hz))⟩

/-- A single compact spatial margin and signed time interval contain the
propagating support inside the original diamond. -/
theorem flatMark_compactSwitchStrip {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} (D : Diamond e b 0)
    {u : Label} (hu : pairSupport (Metric.ball 0 b) u) :
    ∃ δ > (0 : ℝ), ∃ r > (0 : ℝ),
      IsCompact (Icc (-δ) δ ×ˢ Metric.closedBall (0 : Space3) r) ∧
      Icc (-δ) δ ×ˢ Metric.closedBall (0 : Space3) r ⊆ D.domain ∧
      ∀ t, |t| ≤ δ → ∀ z, r < ‖z‖ → ∀ i,
        position (freeFlight t (energyData c u)) i z = 0 := by
  obtain ⟨r₀, hr₀, hrb, h₀⟩ := flat_pairSupport_shrink D.regular.2.2.2.2.1 hu
  let δ := (b - r₀) / 3
  let r := r₀ + δ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨δ, hδ, r, add_pos hr₀ hδ, isCompact_Icc.prod (isCompact_closedBall _ _), ?_, ?_⟩
  · rintro ⟨t,z⟩ ⟨ht,hz⟩
    rw [flatDiamond_domain]
    change ‖z‖ + |t| < b
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have ht' : |t| ≤ δ := abs_le.mpr ht
    dsimp [r, δ] at hz ht'
    linarith
  · intro t ht z hz i
    exact flat_position_eq_zero_of_interior h₀ i
      ((add_le_add_right ht r₀).trans_lt hz)

/-- Initial duality on the actual Schwartz tests fixes the inverse
amplitude in physical Lebesgue L². -/
theorem flatMark_inverse_eq_of_initialDual {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b C : ℝ} {H : Harmonics} {D : Diamond e b 0}
    (V : Inverse H D false C) {J : Source} (hJ : completeIn D J) (u : Label)
    (h : initialDual D J (amplitude c.hbar u)) :
    V.f (V.read J) =ᵐ[volume] amplitude c.hbar u := by
  let f := V.f (V.read J)
  let g := amplitude c.hbar u
  have htrace := V.trace J hJ
  have hf : Amplitude f := (V.norm (V.read J) htrace.1.1).1
  have hg : Amplitude g := amplitude_valid c.quantum u
  have hp : ampLp f = -ampLp (-g) := by
    refine sourceSymplectic_eq_neg_of_dense c (screenSpace_subset_closure_labels c)
      (ampLp_mem_screenSpace hf) (ampLp_mem_screenSpace (amplitude_neg hg)) ?_
    rintro _ ⟨v, rfl⟩
    have hEq := (htrace.2.2 v).symm.trans (h v)
    rw [ampLp_neg hg, map_neg, neg_neg, sourceSymplectic_apply, sourceSymplectic_apply,
      ampLp_inner (amplitude_valid c.quantum v) hf, ampLp_inner (amplitude_valid c.quantum v) hg]
    exact hEq
  rw [ampLp_neg hg, neg_neg] at hp
  exact (frameRep_ampLp hf).symm.trans
    ((EventuallyEq.of_eq (congrArg frameRep hp)).trans (frameRep_ampLp hg))

/-- On the matched stationary flow, a complete switch source satisfying all-label initial
duality supplies the flat Ward data. -/
theorem flatWardData_of_switchDual {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b B C : ℝ} {H : Harmonics} {D : Diamond e b 0}
    (V : Inverse H D false C) {S : History → Tangent} (hS : QG.Canonical.Linearizes e S)
    (hB : 0 < B) (E : StationaryEnergy c) (hE : e.lift = E.lift)
    (switch : ∀ u, pairSupport (Metric.ball 0 b) u →
      ∃ J : Source, completeIn D J ∧ initialDual D J (amplitude c.hbar u)) :
    FlatWardData V S B := by
  refine flatWardData_of_local_wave V hS hB (fun u hu => ?_) ?_
  · obtain ⟨J,hJ,hdual⟩ := switch u hu
    exact ⟨J,hJ,flatMark_inverse_eq_of_initialDual V hJ u hdual⟩
  · exact flatMark_outsideWard E hE

end QG.Scalar.Laboratory
