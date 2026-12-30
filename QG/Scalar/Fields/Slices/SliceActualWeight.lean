import QG.Scalar.Fields.Slices.SliceReducedLoadOrbit
import QG.Scalar.Fields.Slices.SliceLoadOrbit
import QG.Scalar.Fields.Slices.SlicePhysicalTime
import QG.Scalar.Geometry.Flow.EinsteinFlow
import QG.Scalar.Geometry.Flow.SliceSmooth

/-! The compact slice representative has all of its physical probe
weights on the matched Einstein wait. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1700000

/-- On a matched lifted stationary wait, the complete source has a
globally smooth representative in each physical probe weight and literal
zero extension outside its compact time projection. -/
theorem physicalSliceDual_weighted_on_stationary_wait {c : Constants} (B : StationaryEnergy c)
    {x : Realized c} (e : Canonical.Background x) (hr : e.radius ≤ B.radius)
    (hmatch : e.lift = B.lift) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length)
    (hfields : Canonical.RegularSlices.SmoothFields B.lift (Canonical.segment e d i) (interior d i))
    (hcoords : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ Canonical.segment e d i) (interior d i))
    {J : Source} (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i)
      (interior d i) J) :
    ∃ f : ℝ → Amp, Canonical.SliceDual e d i J f ∧ (∀ t, Probe c (f t)) ∧
      (∀ m, ContDiff ℝ ∞ (fun t => ampLp (probeWeight c m (f t)))) ∧
      (∀ t ∉ Prod.fst '' locus J, f t = 0) := by
  let I := interior d i
  let K := Prod.fst '' locus J
  let y := Canonical.segment e d i
  have hI : IsOpen I := isOpen_Ioo
  have hy (t : ℝ) (ht : t ∈ I) := segment_branch e hd hi ht
  have hyB (t : ℝ) (ht : t ∈ I) : inBall B.radius (y t) ∧ SmoothEnergy (y t) :=
    ⟨⟨(hy t ht).ball.1, (hy t ht).ball.2.trans_le hr⟩, (hy t ht).smooth⟩
  obtain ⟨L,hL,hcov,hLz,hDeriv⟩ := physicalSlice_reduced_load_orbit B hI hfields hyB hcoords hJ
  obtain ⟨a,ha,hac,hrep⟩ := sliceEnergyRepresentative_of_translated_loads c hI hL hcov
  let u := K.indicator a
  have haz (t : ℝ) (ht : t ∈ I) (hk : t ∉ K) : a t =ᵐ[volume] 0 := by
    apply energyData_separates c (ha t ht 2)
    intro z
    have he := hrep t ht (energyData c z) (Canonical.CarrierLabels.smoothLabels c z 6)
    rw [hLz t hk, zero_apply] at he
    have hpair := congrArg Complex.re (pair_conj (energyData c z) (a t))
    rw [Complex.conj_re] at hpair
    linarith
  have heu (t : ℝ) (ht : t ∈ I) : u t =ᵐ[volume] a t := by
    by_cases hk : t ∈ K
    · rw [show u t = a t from indicator_of_mem hk _]
    · rw [show u t = 0 from indicator_of_notMem hk _]
      exact (haz t ht hk).symm
  have hu (t : ℝ) (ht : t ∈ I) (m : ℕ) : X m (u t) := by
    by_cases hk : t ∈ K
    · rw [show u t = a t from indicator_of_mem hk _]
      exact ha t ht m
    · rw [show u t = 0 from indicator_of_notMem hk _]
      exact x_zero _
  have huc (m : ℕ) : ContDiffOn ℝ ∞ (coordinates m ∘ u) I :=
    (hac m).congr (fun t ht => Canonical.SmallBranch.coordinates_congr (hu t ht m) (ha t ht m) (heu t ht))
  have huc' : ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => coordinates 2 (DS.translate p.2 (u p.1)))
      (I ×ˢ univ) := contDiffOn_joint_translate hu huc 2
  refine sliceDual_probe_of_joint_energy_translate e hd hi hJ (fun t ht => hu t ht 2) huc'
    (fun t ht z => ?_) (fun _ hk => indicator_of_notMem hk _)
  let v := energyData c z
  have hv := Canonical.CarrierLabels.smoothLabels c z
  have hD := hDeriv t ht v hv
  rw [hrep t ht v (hv 6), ← realFrame_pair_congr EventuallyEq.rfl (heu t ht)] at hD
  exact hD.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [sliceReading, v, hmatch])

/-- The Einstein flow supplies the hypotheses of the smooth weighted
representative theorem on its actual matched signed wait. -/
theorem EinsteinFlow.physicalSliceDual_weighted {c : Constants} (F : EinsteinFlow c)
    {x : Realized c} (e : Canonical.Background x) (hr : e.radius ≤ F.base.radius)
    (hf : e.flow = F.flow) (hl : e.lift = F.base.lift) (hs : e.small ≤ F.size) (ht : e.time ≤ F.time)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    {J : Source} (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i)
      (interior d i) J) :
    ∃ f : ℝ → Amp, Canonical.SliceDual e d i J f ∧ (∀ t, Probe c (f t)) ∧
      (∀ m, ContDiff ℝ ∞ (fun t => ampLp (probeWeight c m (f t)))) ∧
      (∀ t ∉ Prod.fst '' locus J, f t = 0) := by
  let x₀ := Canonical.restart e d i
  obtain ⟨δ,hδ,hsize,_,hI,_,_⟩ := e.regularOpening hd hi
  have hx₀ : SmoothEnergy x₀ := (hd ⟨i,hi⟩).1
  have hδF : δ ∈ Ioc 0 F.size := ⟨hδ.1,hδ.2.trans hs⟩
  have hwindow : interior d i ⊆ Ioo (-(4 * F.time / δ)) (4 * F.time / δ) := by
    have hT := (div_le_div_of_nonneg_right ht hδ.1.le).trans (F.public_time hδ.1).le
    exact hI.trans (Ioo_subset_Ioo (neg_le_neg hT) hT)
  have heq : Canonical.segment e d i = F.flow x₀ := congrFun hf x₀
  refine physicalSliceDual_weighted_on_stationary_wait F.base e hr hl hd hi ?_ ?_ hJ
  · rw [heq]
    have hF := F.gradient.solves_smooth_fields F.subset
      (F.solved x₀ hx₀ δ hsize (F.public_size hδF)).1
    have hslab := Set.prod_mono hwindow (Set.Subset.refl (univ : Set Space3))
    exact ⟨fun j => (hF.position j).mono hslab, fun j => (hF.velocity j).mono hslab,
      hF.conformal.mono hslab, fun j => (hF.longitudinal j).mono hslab,
      hF.lapse.mono hslab, fun j => (hF.shift j).mono hslab⟩
  · intro m
    rw [heq]
    exact (F.smooth_time hx₀ hsize hδF m).mono hwindow

end QG.Scalar.Fields
