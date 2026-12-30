import QG.Scalar.Integration.Operations.DisabledLimits
import QG.Canonical.BlackHoles.NativeBare

/-! Registered bare and blank launch columns. The fixed design uses the
actual finite ground at each eligible level before removing either count. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Integration
open ScalarModel Cutoffs Canonical

variable {c : Constants} {x : Realized c}

/-- A moving entrance may be passed through the native waits if its
physical vectors converge at fixed design. One bound covers every date
in the compact set, with the original count and degree choices. -/
theorem nativeWaitMoving_uniform (fit : FullFit x.Q.cutoff x.C x.Q.embed)
    (bg bs : ℕ) {T : Set ℝ} (hT : IsCompact T)
    {u : LevelSetting bg bs x.Q.cutoff.series.threshold → x.H.E} {v : x.H.E}
    (hu : Tendsto u (levelGrid bg bs x.Q.cutoff.series.threshold).tail (𝓝 v)) :
    TendstoUniformlyOn (fun i t => (Native.Index.wait ⟨bg, bs, i⟩ t) (u i))
      (fun t => x.wait t v) (levelGrid bg bs x.Q.cutoff.series.threshold).tail T := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  filter_upwards [Metric.tendsto_nhds.mp hu (ε / 2) hhalf,
    Metric.tendstoUniformlyOn_iff.mp (nativeWait_uniform fit bg bs hT v) (ε / 2) hhalf]
    with i hui hwi t ht
  let U := Native.Index.wait (x := x) ⟨bg, bs, i⟩ t
  calc
    dist (x.wait t v) (U (u i)) ≤ dist (x.wait t v) (U v) + dist (U v) (U (u i)) :=
      dist_triangle _ _ _
    _ = dist (x.wait t v) (U v) + dist (u i) v := by rw [U.isometry.dist_eq, dist_comm v]
    _ < ε / 2 + ε / 2 := add_lt_add (hwi t ht) hui
    _ = ε := add_halves ε

variable {w : Field x} {f : Factors x} {J : ℝ} {F : ScalarModel.BH.Barrier}

/-- Both physical reference pulses use their original load at fixed R.
The loaded and blank columns are compared jointly on the same count
rectangle, uniformly on each compact set of physical dates. -/
theorem nativeBare_uniform (fit : FullFit x.Q.cutoff x.C x.Q.embed)
    (B : Canonical.BH.System w f J F) (bg bs : ℕ) (pulse : Bool) (R : ℝ)
    {T : Set ℝ} (hT : IsCompact T) :
    TendstoUniformlyOn (fun (i : LevelSetting bg bs x.Q.cutoff.series.threshold) t =>
      (NativeBare.actual B pulse R t ⟨bg, bs, i⟩, NativeBare.blank t ⟨bg, bs, i⟩))
      (fun t => (Canonical.BH.actual B.pair w pulse R t, ScalarModel.BH.elapsed x t x.o))
      (levelGrid bg bs x.Q.cutoff.series.threshold).tail T := by
  let U := Canonical.BH.load (B.pair.ref pulse) w R 8
  let a := fun (i : LevelSetting bg bs x.Q.cutoff.series.threshold) => NativeBare.vacuum ⟨bg, bs, i⟩
  let time := fun t : ℝ => c.length * t
  have htime : IsCompact (time '' T) := hT.image (continuous_const.mul continuous_id)
  have ha : Tendsto a (levelGrid bg bs x.Q.cutoff.series.threshold).tail (𝓝 x.o) :=
    (allLevelsOfFit fit bg bs).simultaneous.2.2.1.grounds
  have hload := nativeWaitMoving_uniform fit bg bs htime (U.continuous.tendsto _ |>.comp ha)
  have hblank := nativeWaitMoving_uniform fit bg bs htime ha
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hload ε hε,
    Metric.tendstoUniformlyOn_iff.mp hblank ε hε] with i hi hj t ht
  change dist (x.wait (time t) (U x.o), x.wait (time t) x.o)
    ((Native.Index.wait ⟨bg, bs, i⟩ (time t)) (U (a i)),
      (Native.Index.wait ⟨bg, bs, i⟩ (time t)) (a i)) < ε
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨hi _ ⟨t, ht, rfl⟩, hj _ ⟨t, ht, rfl⟩⟩

/-- The extra native-bare field of the certified assembly follows from
its full fit on the installed system. -/
theorem nativeBareOfFit (fit : FullFit x.Q.cutoff x.C x.Q.embed)
    (B : Canonical.BH.System w f J F) : NativeBare.OnSystem B := by
  constructor
  intro pulse R _ t ε hε bg bs
  obtain ⟨N, hN⟩ := (levelGrid bg bs x.Q.cutoff.series.threshold).rectangle.mp
    (Metric.tendstoUniformlyOn_iff.mp
      (nativeBare_uniform fit B bg bs pulse R (isCompact_singleton (x := t))) ε hε)
  refine ⟨N, N, fun i hg hs => ?_⟩
  exact (dist_comm _ _).trans_lt (hN i hg hs t (Set.mem_singleton _))

end QG.Scalar.Integration
