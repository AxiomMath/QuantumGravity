import QG.Scalar.Fields.Slices.SliceProbeWeight
import QG.Scalar.Fields.Slices.SliceTranslationRegularity
import QG.Scalar.Fields.Slices.Source

/-! Connection between a jointly smooth energy dual and the canonical
compact source representative on the actual signed wait. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

/-- A jointly smooth translation orbit for the actual compact slice
energy dual supplies the canonical probe-weighted representative. -/
theorem sliceDual_probe_of_joint_energy_translate {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {g : Metric4} {φ : Function4} {J : Source}
    (hJ : CompleteSource g φ (interior d i) J) {u : ℝ → Amp}
    (hu : ∀ t ∈ interior d i, X 2 (u t))
    (hjoint : ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => coordinates 2 (DS.translate p.2 (u p.1)))
      (interior d i ×ˢ univ))
    (hrep : ∀ t ∈ interior d i, ∀ z : Label,
      HasDerivAt (sliceReading e J t (Canonical.segment e d i t) z)
        (2 * (pairAmp (energyData c z) (u t)).re) 0)
    (hz : ∀ t ∉ Prod.fst '' locus J, u t = 0) :
    ∃ f : ℝ → Amp, Canonical.SliceDual e d i J f ∧ (∀ t, Probe c (f t)) ∧
      (∀ m, ContDiff ℝ ∞ (fun t => ampLp (probeWeight c m (f t)))) ∧
      (∀ t ∉ Prod.fst '' locus J, f t = 0) := by
  let I := interior d i
  let K := Prod.fst '' locus J
  let f := slicePhysicalRepresentative c ∘ u
  have hI : IsOpen I := isOpen_Ioo
  have hK : IsCompact K := (hJ.1.1.union hJ.2.1).image continuous_fst
  have hKI : K ⊆ I := hJ.2.2.2.1
  have hfzero (t : ℝ) (ht : t ∉ K) : f t = 0 := by
    simp only [f, Function.comp_apply, hz t ht, slicePhysicalRepresentative, toEnergy]
    have he : weightedAmp (0 : Amp) (fun k => Real.sqrt (c.hbar * ‖k‖)) = 0 := by
      funext k
      exact smul_zero _
    rw [he, smul_zero]
  obtain ⟨hS, hC⟩ := sliceRegularity_of_joint_translate hI hu hjoint
  obtain ⟨hprobe, hweighted⟩ := slicePhysical_probe_smooth c hS hC
  refine ⟨f, ?_, ?_, ?_, hfzero⟩
  · intro t ht
    refine ⟨(hprobe t ht).1, fun z => ⟨?_, ?_⟩⟩
    · have hy := segment_branch e hd hi ht
      exact branch_variation e hy.ball hy.smooth (Canonical.CarrierLabels.smoothLabels c z)
    · rw [show f t = slicePhysicalRepresentative c (u t) from rfl, slicePhysicalRepresentative_pair]
      exact hrep t ht z
  · intro t
    by_cases ht : t ∈ I
    · exact hprobe t ht
    · rw [hfzero t (fun h => ht (hKI h))]
      refine ⟨zero_amplitude, fun m => ?_⟩
      have he : probeWeight c m 0 = 0 := by
        funext k
        exact smul_zero _
      rw [he]
      exact zero_amplitude
  · intro m
    apply contDiff_iff_contDiffAt.mpr
    intro t
    by_cases ht : t ∈ I
    · exact (hweighted m t ht).contDiffAt (hI.mem_nhds ht)
    · have htK : t ∈ Kᶜ := fun h => ht (hKI h)
      have hN : ∀ᶠ s in 𝓝 t, s ∉ K := hK.isClosed.isOpen_compl.mem_nhds htK
      apply contDiffAt_const (c := (0 : RealFrameAmbient)) |>.congr_of_eventuallyEq
      filter_upwards [hN] with s hs
      rw [hfzero s hs]
      have he : probeWeight c m 0 = 0 := by
        funext k
        exact smul_zero _
      rw [he, ampLp_zero]

end QG.Scalar.Fields
