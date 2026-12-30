import QG.Scalar.Measurements.NullFaces.Charts.FacePastRawSpherical
import QG.Scalar.Fields.Slices.ADMTimeReflection

/-! Reflection carries both causal frontier tests on the signed seed slab. -/

noncomputable section
open Set QG.ScalarModel QG.Scalar.Fields
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false

/-- Time reversal of a causal chain on a reflection-invariant date slab. -/
theorem seedArrival_reaches_reflection {g : Metric4} {I : Set ℝ}
    (hI : ∀ t ∈ I, -t ∈ I)
    (hMetric : ∀ p : Four, p.1 ∈ I → ∀ v : Four,
      metricPair (g (reflectADML p)) (-reflectADML v) (-reflectADML v) = metricPair (g p) v v)
    {p q : Four} (h : Reaches g I p q) : Reaches g I (reflectADML q) (reflectADML p) := by
  have hPiece {p q : Four} (hpq : causalPiece g I p q) :
      causalPiece g I (reflectADML q) (reflectADML p) := by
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
    refine ⟨hI _ hDate,?_,?_⟩
    · rw [hF.deriv]
      simpa using (hc _ ht').2.1
    · rw [hF.deriv,hMetric _ hDate]
      exact (hc _ ht').2.2
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hStep ih => exact (Relation.ReflTransGen.single (hPiece hStep)).trans ih

/-- Time reversal exchanges past and future reachability frontiers. -/
theorem seedArrival_nullBoundary_reflection {g : Metric4} {I : Set ℝ}
    (hI : ∀ t ∈ I, -t ∈ I)
    (hMetric : ∀ p : Four, p.1 ∈ I → ∀ v : Four,
      metricPair (g (reflectADML p)) (-reflectADML v) (-reflectADML v) = metricPair (g p) v v)
    {p q : Four} (h : QG.Canonical.Null.nullBoundary g I p q) :
    QG.Canonical.Null.nullBoundary g I (reflectADML q) (reflectADML p) := by
  let H : Four ≃ₜ Four :=
    { toFun := reflectADML
      invFun := reflectADML
      left_inv := fun y => by simp
      right_inv := fun y => by simp
      continuous_toFun := reflectADML.continuous
      continuous_invFun := reflectADML.continuous }
  have hH (y : Four) : H y = reflectADML y := rfl
  have hFlip {a b : Four} (h : Reaches g I a b) := seedArrival_reaches_reflection hI hMetric h
  have hFuture : H ⁻¹' {y | Reaches g I y q} = {y | Reaches g I (reflectADML q) y} := by
    ext y
    change Reaches g I (H y) q ↔ Reaches g I (reflectADML q) y
    rw [hH]
    exact ⟨fun h => by simpa using hFlip h,fun h => by simpa using hFlip h⟩
  have hPast : H ⁻¹' {y | Reaches g I p y} = {y | Reaches g I y (reflectADML p)} := by
    ext y
    change Reaches g I p (H y) ↔ Reaches g I y (reflectADML p)
    rw [hH]
    exact ⟨fun h => by simpa using hFlip h,fun h => by simpa using hFlip h⟩
  refine ⟨hFlip h.1,?_,?_⟩
  · rw [← hFuture,← H.preimage_frontier]
    change H (reflectADML p) ∈ frontier {y | Reaches g I y q}
    rw [hH]
    simpa using h.2.2
  · rw [← hPast,← H.preimage_frontier]
    change H (reflectADML q) ∈ frontier {y | Reaches g I p y}
    rw [hH]
    simpa using h.2.1

open QG.Canonical QG.ScalarModel.Null PilotGrazingNewtonMargin

/-- The signed regular singleton has physical time symmetry before a
choice of null diamond. The same regular history controls both dates. -/
theorem seedArrival_waitMetric_reflection {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {z : Label} {χ : Test} {p : Param}
    (hz : Seed c χ p z) {t : ℝ} (ht : Regular e [(z,t)]) (r : Space3) (v : Four) :
    let g := QG.Canonical.waitMetric e [(z,0)] 0
    metricPair (g (-t,r)) (-reflectADML v) (-reflectADML v) = metricPair (g (t,r)) v v := by
  intro g
  let y := energyData c z
  have hSingleton (s : ℝ) : QG.Canonical.restart e [(z,s)] 0 = y := by
    simp [QG.Canonical.restart,QG.Canonical.follow,y]
  obtain ⟨hy,δ,hδ,hSize,hSmall,hDate⟩ := ht ⟨0,by simp⟩
  rw [hSingleton] at hy hSize
  have hδ' : δ ∈ Ioc (0 : ℝ) e.small := ⟨hδ,by simpa using hSmall⟩
  have hTime : |t| ≤ e.time / δ := (le_div_iff₀ hδ).mpr (by simpa using hDate)
  obtain ⟨hMetric,hLapse,hShift⟩ := rimSeed_adm_dateParity e hz hδ' hSize hTime
  let w := e.flow y t
  let w' := e.flow y (-t)
  change spatialMetric c w' (e.lift w') = spatialMetric c w (e.lift w) at hMetric
  change (e.lift w').2.1 = (e.lift w).2.1 at hLapse
  change (e.lift w').2.2 = -(e.lift w).2.2 at hShift
  have hNeg : |-t| ≤ e.time / δ := by simpa only [abs_neg] using hTime
  obtain ⟨hBall,hSmooth,_⟩ := (e.evolution y δ hy hSize hδ').1.2 (-t) (abs_le.mp hNeg)
  let h := spatialMetric c w' (e.lift w') r
  let n := 1 + (e.lift w').2.1 r
  let V : Space3 := WithLp.toLp 2 (fun i => (e.lift w').2.2 i r)
  have hSymm : h.IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (((e.constrained w' hBall hSmooth).1.margins r).1.1)
  have hRead (s : ℝ) : g (s,r) = liftMetric c (e.flow y s) (e.lift (e.flow y s)) r := by
    change liftMetric c (e.flow (QG.Canonical.restart e [(z,0)] 0) s)
      (e.lift (e.flow (QG.Canonical.restart e [(z,0)] 0) s)) r = _
    rw [hSingleton]
  rw [hRead (-t),hRead t]
  change metricPair (assemble h n (fun i => V i)) (-reflectADML v) (-reflectADML v) = _
  rw [adm_metricPair_time_reversal hSymm]
  unfold h n V liftMetric
  rw [hMetric,hLapse,hShift]
  simp [w]

end QG.Scalar.Laboratory
