import QG.Scalar.Measurements.Stations.Optics.StationLaunchSumGreen
import QG.Canonical.StationPlacement
import QG.Scalar.Fields.Slices.SourceWard
import QG.Scalar.Geometry.Spacetime.GaugeCalculus
import QG.Boson.Products

/-! The finite real source sum retains its Ward identity and initial dual. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Boson QG.Canonical.Null QG.Scalar.Geometry.ADM
open QG.Scalar.Geometry.Gauge (d4_sum)
open private sourcePair_integrand_integrable from QG.Scalar.Fields.Slices.SourceWard

set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem launch_tsupport_sum_subset {X E ι : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [Fintype ι] (f : ι → X → E) (U : ι → Set X)
    (hU : ∀ i, IsClosed (U i)) (hf : ∀ i, tsupport (f i) ⊆ U i) :
    tsupport (fun x => ∑ i, f i x) ⊆ ⋃ i, U i := by
  refine closure_minimal (fun x hx => ?_) (isClosed_iUnion_of_finite hU)
  by_contra h
  apply hx
  exact Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport
    (fun hi => h (Set.mem_iUnion.mpr ⟨i,hf i hi⟩))

private theorem launch_metric_smooth {ι : Type*} [Fintype ι] {J : ι → Source}
    (hJ : ∀ i, MetricSource (J i).1) (a : ι → ℝ) (n : ℕ) :
    ContDiff ℝ n (fun p => ∑ i, a i • (J i).1 p) :=
  ContDiff.sum fun i _ => ((hJ i).2.1 n).const_smul (a i)

private theorem launch_ward_left {ι : Type*} [Fintype ι] {J : ι → Source}
    (hJ : ∀ i, MetricSource (J i).1) (a : ι → ℝ) (g : Metric4) (p : Four) (j : Index) :
    (∑ i, (d4 (fun z => (∑ k, a k • (J k).1 z : Tensor) i j) i p + ∑ r,
        (connection g p i i r * (∑ k, a k • (J k).1 p : Tensor) r j +
         connection g p j i r * (∑ k, a k • (J k).1 p : Tensor) i r))) =
    ∑ k, a k * (∑ i, (d4 (fun z => (J k).1 z i j) i p + ∑ r,
        (connection g p i i r * (J k).1 p r j + connection g p j i r * (J k).1 p i r))) := by
  have hD (k : ι) (i : Index) : DifferentiableAt ℝ (fun z => (J k).1 z i j) p :=
    (contDiffAt_metric_iff.mp ((contDiff_infty.mpr (hJ k).2.1).contDiffAt) i j).differentiableAt (by simp)
  have hDer (i : Index) :
      d4 (fun z => (∑ k, a k • (J k).1 z : Tensor) i j) i p =
        ∑ k, a k * d4 (fun z => (J k).1 z i j) i p := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [d4_sum _ (fun k _ => (hD k i).const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [d4, fderiv_const_mul (hD k i)]
  let T (k : ι) (i r : Index) :=
    connection g p i i r * (J k).1 p r j + connection g p j i r * (J k).1 p i r
  have hConn (i r : Index) :
      connection g p i i r * (∑ k, a k • (J k).1 p : Tensor) r j +
      connection g p j i r * (∑ k, a k • (J k).1 p : Tensor) i r =
        ∑ k, a k * T k i r := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by dsimp [T]; ring
  calc
    _ = ∑ i, ∑ k, a k * (d4 (fun z => (J k).1 z i j) i p + ∑ r, T k i r) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [hDer i,hConn i]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun r k => a k * T k i r), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp [mul_add, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm

theorem stationLaunch_complete_sum {ι : Type*} [Fintype ι] {c : Constants}
    {x : Realized c} {e : QG.Canonical.Background x} {b : ℝ} {z : Label}
    {D : Diamond e b z} {J : ι → Source} (a : ι → ℝ) (hJ : ∀ i, completeIn D (J i)) :
    completeIn D (∑ i, a i • J i) := by
  let K : Source := ∑ i, a i • J i
  have hm : K.1 = fun p => ∑ i, a i • (J i).1 p := by
    funext p
    change ((LinearMap.fst ℝ Tensor ℝ).comp (launchSourceAt p)) K = _
    dsimp only [K]
    rw [map_sum]
    rfl
  have hs : K.2 = fun p => ∑ i, a i * (J i).2 p := by
    funext p
    change ((LinearMap.snd ℝ Tensor ℝ).comp (launchSourceAt p)) K = _
    dsimp only [K]
    rw [map_sum]
    rfl
  have hMm : tsupport K.1 ⊆ ⋃ i, tsupport (J i).1 := by
    rw [hm]
    exact launch_tsupport_sum_subset _ _ (fun _ => isClosed_closure)
      (fun _ => tsupport_smul_subset_right (fun _ => _) _)
  have hSs : tsupport K.2 ⊆ ⋃ i, tsupport (J i).2 := by
    rw [hs]
    exact launch_tsupport_sum_subset _ _ (fun _ => isClosed_closure)
      (fun i => by
        change tsupport (fun p => a i • (J i).2 p) ⊆ _
        exact tsupport_smul_subset_right (fun _ => a i) _)
  have hLoc : locus K ⊆ ⋃ i, locus (J i) := by
    intro p hp
    change p ∈ tsupport K.1 ∨ p ∈ tsupport K.2 at hp
    rcases hp with h | h
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hMm h)
      exact Set.mem_iUnion.mpr ⟨i,Or.inl hi⟩
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hSs h)
      exact Set.mem_iUnion.mpr ⟨i,Or.inr hi⟩
  refine ⟨⟨⟨(isCompact_iUnion fun i => (hJ i).1.1.1).of_isClosed_subset
    isClosed_closure hMm,?_,?_⟩,
    (isCompact_iUnion fun i => (hJ i).1.2.1).of_isClosed_subset isClosed_closure hSs,
    ?_,?_,?_⟩,?_⟩
  · rw [hm]
    exact launch_metric_smooth (fun i => (hJ i).1.1) a
  · intro p
    rw [hm]
    apply Matrix.ext
    intro i j
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg (fun r : ℝ => a k • r)
      (((hJ k).1.1.2.2 p).apply i j)
  · intro n
    rw [hs]
    exact ContDiff.sum fun i _ => ((hJ i).1.2.2.1 n).const_smul (a i)
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hLoc hp)
    exact (hJ i).1.2.2.2.1 ⟨p,hi,rfl⟩
  · intro p hp j
    rw [hm, hs, launch_ward_left (fun i => (hJ i).1.1) a, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm 2, (hJ i).1.2.2.2.2 p hp j, ← mul_assoc]
  · intro p hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hLoc hp)
    exact (hJ i).2 hi

/-- The label direction appearing in the original initial pairing. -/
def launchWardDirection {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {b : ℝ} {z : Label} (_D : Diamond e b z) (v : Label) : Source :=
  let Y (a : ℝ) := e.flow (energyData c (z + a • v))
  (fun p => deriv (fun a => metricPath c e.lift (Y a) p) 0,
    fun p => deriv (fun a => scalarPath (Y a) p) 0)

private def launchDensity (g : Metric4) (W : Source) (p : Four) : Source →ₗ[ℝ] ℝ where
  toFun J := (contract (J.1 p) (W.1 p) + J.2 p * W.2 p) * massElement (g p)
  map_add' U V := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, contract, Matrix.add_apply,
      add_mul, Finset.sum_add_distrib]
    ring
  map_smul' a U := by
    change (contract (a • U.1 p) (W.1 p) + (a * U.2 p) * W.2 p) * massElement (g p) =
      a * ((contract (U.1 p) (W.1 p) + U.2 p * W.2 p) * massElement (g p))
    have h : contract (a • U.1 p) (W.1 p) = a * contract (U.1 p) (W.1 p) := by
      simp only [contract, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    rw [h]
    ring

theorem stationLaunch_amplitude_sum {ι : Type*} {f : ι → Amp} (hf : ∀ i, Amplitude (f i))
    (a : ι → ℝ) (s : Finset ι) : Amplitude (∑ i ∈ s, a i • f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_amplitude
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact amplitude_add (amplitude_smul (a i : ℂ) (hf i)) ih

private theorem launch_pair_sum {ι : Type*} {f : ι → Amp} (hf : ∀ i, Amplitude (f i))
    {g : Amp} (hg : Amplitude g) (a : ι → ℝ) (s : Finset ι) :
    (pairAmp g (∑ i ∈ s, a i • f i)).im = ∑ i ∈ s, a i * (pairAmp g (f i)).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairAmp]
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      change (pairAmp g ((a i : ℂ) • f i + ∑ j ∈ s, a j • f j)).im = _
      rw [pair_add_right (amplitude_smul (a i : ℂ) (hf i))
        (stationLaunch_amplitude_sum hf a s) hg, Complex.add_im, ih, pair_smul_right]
      simp [Complex.mul_im]

theorem stationLaunch_initialDual_sum {ι : Type*} [Fintype ι] {c : Constants}
    {x : Realized c} {e : QG.Canonical.Background x} {b : ℝ} {z : Label}
    {D : Diamond e b z}
    (hg : ContinuousOn D.g (Prod.fst ⁻¹' D.slab))
    (hWard : ∀ v : Label, ContinuousOn (launchWardDirection D v).1 (Prod.fst ⁻¹' D.slab) ∧
      ContinuousOn (launchWardDirection D v).2 (Prod.fst ⁻¹' D.slab))
    {J : ι → Source} (hJ : ∀ i, completeIn D (J i))
    {f : ι → Amp} (hf : ∀ i, Amplitude (f i)) (hDual : ∀ i, initialDual D (J i) (f i))
    (a : ι → ℝ) : initialDual D (∑ i, a i • J i) (∑ i, a i • f i) := by
  classical
  intro v
  let W := launchWardDirection D v
  let g := amplitude c.hbar v
  change sourcePair D.g (∑ i, a i • J i) W = 2*c.hbar*(pairAmp g (∑ i, a i • f i)).im
  have hPair (i : ι) : sourcePair D.g (J i) W = 2*c.hbar*(pairAmp g (f i)).im := hDual i v
  have hInt (i : ι) : Integrable (fun p => launchDensity D.g W p (J i)) :=
    sourcePair_integrand_integrable D.regular.1 (hJ i).1 hg (hWard v).1 (hWard v).2
  have hw : sourcePair D.g (∑ i, a i • J i) W = ∑ i, a i * sourcePair D.g (J i) W := by
    change (∫ p, launchDensity D.g W p (∑ i, a i • J i)) = _
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    · exact fun i _ => (hInt i).const_mul (a i)
  rw [hw, launch_pair_sum hf (amplitude_valid c.quantum v) a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hPair i, mul_left_comm]

end QG.Scalar.Measurements.Stations
