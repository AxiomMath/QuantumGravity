import QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
import QG.Scalar.Fields.Reconstruction.CausalStripRestriction
import QG.Scalar.Fields.Slices.ADMTimeReflection
import QG.Scalar.Geometry.Spacetime.BoundaryVerticalAccess

/-! Equality of the two signed tip dates from the original marked null boundaries. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private diamond_metric_continuous from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label} {D : QG.Canonical.Null.Diamond e b z}

private theorem strict_axis_piece {a d : ℝ} (had : a < d)
    (hDates : Icc a d ⊆ Icc D.past D.future) :
    ∀ᶠ z : Four × Four in 𝓝 (((a,0) : Four),((d,0) : Four)),
      causalPiece D.g D.slab z.1 z.2 := by
  let path : (Four × Four) × ℝ → Four := fun z => z.1.1 + z.2 • (z.1.2-z.1.1)
  let v : (Four × Four) × ℝ → Four := fun z => z.1.2-z.1.1
  have hp : Continuous path := continuous_fst.fst.add
    (continuous_snd.smul (continuous_fst.snd.sub continuous_fst.fst))
  have hv : Continuous v := continuous_fst.snd.sub continuous_fst.fst
  have hEq (u : ℝ) : path (((a,0),(d,0)),u) = (a + u * (d-a),0) := by
    simp [path,smul_eq_mul]
  have hvEq (u : ℝ) : v (((a,0),(d,0)),u) = (d-a) • ((1,0) : Four) := by
    simp [v,smul_eq_mul]
  have hAll : ∀ᶠ z : Four × Four in 𝓝 (((a,0) : Four),((d,0) : Four)),
      ∀ t ∈ Icc (0 : ℝ) 1, (path (z,t)).1 ∈ D.slab ∧
        metricPair (D.g (path (z,t))) (v (z,t)) (v (z,t)) < 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    have hDate := hDates (show a+u*(d-a) ∈ Icc a d from
      ⟨by nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr had.le)],
       by nlinarith [mul_le_mul_of_nonneg_right hu.2 (sub_nonneg.mpr had.le)]⟩)
    have hSlab := D.regular.2.1 hDate
    have hCentre := D.upper.centre _ hDate
    have hPair : metricPair (D.g (path (((a,0),(d,0)),u))) (v (((a,0),(d,0)),u))
        (v (((a,0),(d,0)),u)) < 0 := by
      rw [hEq,hvEq]
      have hScale : metricPair (D.g (a+u*(d-a),0)) ((d-a) • (1,0)) ((d-a) • (1,0)) =
          (d-a)^2 * metricPair (D.g (a+u*(d-a),0)) (1,0) (1,0) := by
        simp only [metricPair, ← QG.Scalar.Geometry.Gauge.coordinate_apply, map_smul,smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hScale]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos (sub_pos.mpr had)) hCentre
    have hMetric : ContinuousAt (fun z => metricPair (D.g (path z)) (v z) (v z))
        (((a,0),(d,0)),u) := by
      apply ContinuousAt.comp_of_eq (f := fun z : (Four × Four) × ℝ => (path z,v z))
        (QG.Scalar.Geometry.metricPair_continuousAt_with_tangent
          (fun i j => by rw [hEq]; exact diamond_metric_continuous hSlab 0 i j) _)
        (hp.prodMk hv).continuousAt rfl
    have ht : ∀ᶠ w in 𝓝 ((((a,0),(d,0)) : Four × Four),u), (path w).1 ∈ D.slab :=
      hp.fst.continuousAt.preimage_mem_nhds (D.regular.1.mem_nhds (by rw [hEq]; exact hSlab))
    exact ht.and (hMetric.preimage_mem_nhds (Iio_mem_nhds hPair))
  have hTime : ∀ᶠ z : Four × Four in 𝓝 (((a,0) : Four),((d,0) : Four)),
      z.1.1 < z.2.1 := (isOpen_lt continuous_fst.fst continuous_snd.fst).mem_nhds had
  filter_upwards [hAll,hTime] with z hz htime
  refine ⟨fun t => path (z,t),by simp [path],by simp [path],?_,?_⟩
  · change ContDiff ℝ 1 (fun t : ℝ => z.1 + t • (z.2-z.1))
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  · intro t ht
    have hD : HasDerivAt (fun u => path (z,u)) (v (z,t)) t := by
      simpa only [path,v,one_smul] using (((hasDerivAt_id' t).smul_const
        (z.2-z.1)).const_add z.1)
    rw [hD.deriv]
    exact ⟨(hz t ht).1,sub_nonneg.mpr htime.le,(hz t ht).2.le⟩

private theorem reflected_reaches {I : Set ℝ}
    (hI : I ⊆ D.slab) (hNeg : MapsTo (fun t : ℝ => -t) I D.slab)
    (hReflect : ∀ p : Four, p.1 ∈ D.slab → -p.1 ∈ D.slab → ∀ v : Four,
      metricPair (D.g (reflectADML p)) (-reflectADML v) (-reflectADML v) =
        metricPair (D.g p) v v)
    {p q : Four} (h : Reaches D.g I p q) :
    Reaches D.g D.slab (reflectADML q) (reflectADML p) := by
  have hPiece {p q : Four} (hpq : causalPiece D.g I p q) :
      causalPiece D.g D.slab (reflectADML q) (reflectADML p) := by
    obtain ⟨f,hf0,hf1,hf,hc⟩ := hpq
    let a (t : ℝ) := 1-t
    let F (t : ℝ) := reflectADML (f (a t))
    have ha : ContDiff ℝ 1 a := contDiff_const.sub contDiff_id
    refine ⟨F,by simp [F,a,hf1],by simp [F,a,hf0],reflectADML.contDiff.comp (hf.comp ha),?_⟩
    intro t ht
    have ht' : a t ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [a]; linarith [ht.2],by dsimp [a]; linarith [ht.1]⟩
    have hda : HasDerivAt a (-1) t := by
      simpa only [neg_one_mul] using (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hdf := (hf.differentiable one_ne_zero (a t)).hasDerivAt.scomp t hda
    have hF : HasDerivAt F (-reflectADML (deriv f (a t))) t := by
      simpa only [neg_one_smul,map_neg,Function.comp_def,F] using
        reflectADML.hasFDerivAt.comp_hasDerivAt t hdf
    have hDate := (hc (a t) ht').1
    have hFlip := hNeg hDate
    refine ⟨hFlip,?_,?_⟩
    · rw [hF.deriv]
      simpa using (hc _ ht').2.1
    · rw [hF.deriv, hReflect _ (hI hDate) hFlip]
      exact (hc _ ht').2.2
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hStep ih => exact (Relation.ReflTransGen.single (hPiece hStep)).trans ih

/-- Time reversal on the common date strip forces the literal past and future
tips to be opposite dates. Only the shorter of the two certified arrival
chains is reflected. The longer side supplies the strict axis segment. -/
theorem facePast_tip_eq_neg_future
    (hReflect : ∀ p : Four, p.1 ∈ D.slab → -p.1 ∈ D.slab → ∀ v : Four,
      metricPair (D.g (reflectADML p)) (-reflectADML v) (-reflectADML v) =
        metricPair (D.g p) v v) : D.past = -D.future := by
  let n := axis (0 : Axis)
  let rim : Four := (0,b • n)
  have hn : ‖n‖ = 1 := by simp [n,axis]
  have hRim : rim ∈ QG.Canonical.Null.rimSphere b := by
    refine ⟨rfl,?_⟩
    simp [rim,norm_smul,hn,abs_of_pos D.regular.2.2.2.2.1]
  obtain ⟨hPast,hFuture⟩ := D.upper.arrivals rim hRim
  rcases lt_trichotomy D.past (-D.future) with h | h | h
  · have ha : Icc (0 : ℝ) D.future ⊆ D.slab :=
      fun _ ht => D.regular.2.1 ⟨D.regular.2.2.1.le.trans ht.1,ht.2⟩
    have hb : MapsTo (fun t : ℝ => -t) (Icc 0 D.future) D.slab := by
      intro t ht
      exact D.regular.2.1 ⟨by linarith [ht.2],by linarith [ht.1,D.regular.2.2.2.1]⟩
    have hF := reaches_Icc_of_endpoints hFuture.1
      (show rim.1 ∈ Icc 0 D.future from ⟨le_rfl,D.regular.2.2.2.1.le⟩)
      (show D.future ∈ Icc 0 D.future from ⟨D.regular.2.2.2.1.le,le_rfl⟩)
    have hReach : Reaches D.g D.slab (-D.future,0) rim := by
      simpa [rim] using reflected_reaches ha hb hReflect hF
    have hStrict := strict_axis_piece h (D := D)
      (fun _ ht => ⟨ht.1,ht.2.trans (by linarith [D.regular.2.2.2.1])⟩)
    have hNear : ∀ᶠ p : Four in 𝓝 (D.past,0), Reaches D.g D.slab p rim := by
      have hMap : Tendsto (fun p : Four => (p,((-D.future,0) : Four))) (𝓝 (D.past,0))
          (𝓝 (((D.past,0) : Four),((-D.future,0) : Four))) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      exact (hMap.eventually hStrict).mono fun p hp => (Relation.ReflTransGen.single hp).trans hReach
    exact False.elim (hPast.2.2.2 (mem_interior_iff_mem_nhds.mpr hNear))
  · exact h
  · have ha : Icc D.past 0 ⊆ D.slab :=
      fun _ ht => D.regular.2.1 ⟨ht.1,ht.2.trans D.regular.2.2.2.1.le⟩
    have hb : MapsTo (fun t : ℝ => -t) (Icc D.past 0) D.slab := by
      intro t ht
      exact D.regular.2.1 ⟨by linarith [ht.2,D.regular.2.2.1],by linarith [ht.1]⟩
    have hF := reaches_Icc_of_endpoints hPast.1
      (show D.past ∈ Icc D.past 0 from ⟨le_rfl,D.regular.2.2.1.le⟩)
      (show rim.1 ∈ Icc D.past 0 from ⟨D.regular.2.2.1.le,le_rfl⟩)
    have hReach : Reaches D.g D.slab rim (-D.past,0) := by
      simpa [rim] using reflected_reaches ha hb hReflect hF
    have hStrict := strict_axis_piece (show -D.past < D.future by linarith) (D := D)
      (fun _ ht => ⟨(show D.past ≤ -D.past by linarith [D.regular.2.2.1]).trans ht.1,ht.2⟩)
    have hNear : ∀ᶠ p : Four in 𝓝 (D.future,0), Reaches D.g D.slab rim p := by
      have hMap : Tendsto (fun p : Four => (((-D.past,0) : Four),p)) (𝓝 (D.future,0))
          (𝓝 (((-D.past,0) : Four),((D.future,0) : Four))) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      exact (hMap.eventually hStrict).mono fun p hp => hReach.trans (Relation.ReflTransGen.single hp)
    exact False.elim (hFuture.2.1.2 (mem_interior_iff_mem_nhds.mpr hNear))

end QG.Scalar.Laboratory
