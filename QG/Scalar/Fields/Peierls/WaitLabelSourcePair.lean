import QG.Scalar.Fields.Peierls.WaitHomogeneousDirections
import QG.Scalar.Fields.Slices.SliceRestoredChartPairing
import QG.Scalar.Fields.Peierls.WaitPhaseDensity
import QG.Scalar.Fields.Peierls.WaitPeierlsLateSlice

/-! Source pairing with transported physical labels on the signed wait. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Interval Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.DifferenceProof
open QG.Geometry.Hamiltonian (Direction)

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048

/-- The same homogeneous physical label test gives the complete source
pairing for every source with its slice dual. The integral lives in the
closed amplitude screen and uses future time orientation on either wait. -/
theorem EinsteinFlow.wait_homogeneous_label_sourcePair {c : Constants} (F : EinsteinFlow c) :
    ∃ δ₀ > 0, δ₀ ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∀ {x : Realized c} (e : Canonical.Background x), e.flow = F.flow → e.lift = F.base.lift →
        e.radius ≤ F.base.radius → e.small ≤ δ₀ → e.time ≤ τ →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        ∃ R : ℝ → Tangent,
          (∀ t ∈ uIcc 0 (waitTime d i), TangentBound K (R t)) ∧
          (∀ a, Amplitude a → ContinuousOn (fun t => ampLp ((R t).inverse a))
            (uIcc 0 (waitTime d i))) ∧
          (∀ (S : History → Tangent), Canonical.Linearizes e S →
            ∀ t ∈ uIcc 0 (waitTime d i), ∀ f, Amplitude f →
              (S (atDate d i t)).inverse f =ᵐ[volume]
                (S (d.take i)).inverse ((R t).inverse f)) ∧
          ∀ z : Label, ∃ u : Source,
            (∀ n : ℕ, ContDiffOn ℝ n u.1 (Prod.fst ⁻¹' interior d i) ∧
              ContDiffOn ℝ n u.2 (Prod.fst ⁻¹' interior d i)) ∧
            (∀ p : Four, p.1 ∈ interior d i → (u.1 p).IsSymm ∧
              HasDerivAt (fun s : ℝ => fieldEq c
                (Canonical.waitMetric e d i + s • u.1) (Canonical.waitScalar e d i + s • u.2) p) 0 0) ∧
            (∀ t ∈ interior d i, ∃ v, AmpCore c v ∧
              (R t).direct (amplitude c.hbar z) =ᵐ[volume] toAmp c v ∧
              ∀ r, boundaryLegendreDirection c (Canonical.waitMetric e d i)
                (Canonical.waitScalar e d i) u (t,r) = candidateRayVelocity c v
                  (stationarySliceChartDirection F.base (Canonical.segment e d i t) v).2 r) ∧
            ∀ {J : Source},
              CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J →
              ∀ {f : ℝ → Amp}, Canonical.SliceDual e d i J f →
                (∀ t, Amplitude (f t)) → Continuous (fun t => ampLp (f t)) →
                (∀ t ∉ Prod.fst '' locus J, f t = 0) →
                let jIn := ∫ t in min 0 (waitTime d i)..max 0 (waitTime d i), ampLp ((R t).inverse (f t))
                jIn ∈ screenSpace ∧ sourcePair (Canonical.waitMetric e d i) J u =
                  sourceSymplectic c (ampLp (amplitude c.hbar z)) jIn := by
  classical
  obtain ⟨δH,hδH,hδHF,τH,hτH,hτHF,hHom⟩ := EinsteinFlow.wait_homogeneous_label_directions F
  obtain ⟨δR,hδR,hδRF,τR,hτR,hτRF,K,hK,hTrans⟩ := matchedEinstein_wait_marked_tangent F
  refine ⟨min δH δR,lt_min hδH hδR,(min_le_left ..).trans hδHF,
    min τH τR,lt_min hτH hτR,(min_le_left ..).trans hτHF,K,hK,?_⟩
  intro x e hflow hlift hrad hsmall htime d i hd hi
  obtain ⟨R,hR,hStrong,hFactor⟩ := hTrans e hflow
    (hsmall.trans (min_le_right ..)) (htime.trans (min_le_right ..)) hd hi
  refine ⟨R,fun t ht => (hR t ht).1,fun a ha => (hStrong a ha).2,hFactor,?_⟩
  intro z
  obtain ⟨u,hu,hEq,hv⟩ := hHom e hflow hlift
    (hsmall.trans (min_le_left ..)) (htime.trans (min_le_left ..)) hd hi z
  have hDirect (t : ℝ) (ht : t ∈ interior d i) {v : Amp}
      (hv : toAmp c (F.tangent (Canonical.restart e d i) (energyData c z) t) =ᵐ[volume] toAmp c v) :
      (R t).direct (amplitude c.hbar z) =ᵐ[volume] toAmp c v := by
    have hZ := (rayDerivative_label c z).core
    exact (boundedReal_congr (R t).continuous.1 (amplitude_valid c.quantum z) hZ.2
      (energy_toAmp_ae c z).symm).trans
      (((hR t (uIoo_subset_uIcc_self ht)).2.1 _ hZ).trans hv)
  refine ⟨u,hu,hEq,fun t ht => ?_,?_⟩
  · obtain ⟨v,hv,hvt,hU⟩ := hv t ht
    exact ⟨v,hv,hDirect t ht hvt,fun r => (hU r).2.2⟩
  · intro J hJ f hf hfA hfC hfZ jIn
    have hB := fun t ht => (hR t ht).1
    have hS := fun a ha => (hStrong a ha).2
    have hT := (compactSlice_transport_pairing (c := c) hJ R hB hS hfA hfC hfZ).1
    have hIn : jIn ∈ screenSpace := screenSpace_intervalIntegral hT (fun t =>
      ampLp_mem_screenSpace (mapValid (R t).continuous.2 (hfA t))) _ _
    let I := interior d i
    have hvFull (t : ℝ) (ht : t ∈ I) := hv t ht
    let w (t : ℝ) : Amp := if ht : t ∈ I then (hvFull t ht).choose else 0
    have hwChoice (t : ℝ) (ht : t ∈ I) : w t = (hvFull t ht).choose := by
      simp only [w, dite_eq_left ht]
    have hw (t : ℝ) (ht : t ∈ I) := (hvFull t ht).choose_spec
    have hws (t : ℝ) (ht : t ∈ I) : SmoothEnergy (w t) := by
      rw [hwChoice t ht]
      exact (hw t ht).1.1
    have hwt (t : ℝ) (ht : t ∈ I) : (R t).direct (amplitude c.hbar z) =ᵐ[volume] toAmp c (w t) := by
      rw [hwChoice t ht]
      exact hDirect t ht (hw t ht).2.1
    let y₀ := Canonical.restart e d i
    obtain ⟨δ,hδ,hsize,_,hI,_,_⟩ := e.regularOpening hd hi
    have hy₀ : SmoothEnergy y₀ := (hd ⟨i,hi⟩).1
    have hδF : δ ∈ Ioc 0 F.size := ⟨hδ.1,hδ.2.trans (hsmall.trans ((min_le_left ..).trans hδHF))⟩
    have hwindow : I ⊆ Ioo (-(4 * F.time / δ)) (4 * F.time / δ) := by
      have hT := (div_le_div_of_nonneg_right (htime.trans ((min_le_left ..).trans hτHF)) hδ.1.le).trans
        (F.public_time hδ.1).le
      exact hI.trans (Ioo_subset_Ioo (neg_le_neg hT) hT)
    have hseg : Canonical.segment e d i = F.flow y₀ := congrFun hflow y₀
    have hcoords (m : ℕ) : ContDiffOn ℝ ∞ (coordinates m ∘ Canonical.segment e d i) I := by
      rw [hseg]
      exact (F.smooth_time hy₀ hsize hδF m).mono hwindow
    have hfields : Canonical.RegularSlices.SmoothFields F.base.lift (Canonical.segment e d i) I := by
      rw [hseg]
      have h := F.gradient.solves_smooth_fields F.subset (F.solved y₀ hy₀ δ hsize (F.public_size hδF)).1
      have hslab := prod_mono hwindow (subset_refl (univ : Set Space3))
      exact ⟨fun j => (h.position j).mono hslab,fun j => (h.velocity j).mono hslab,
        h.conformal.mono hslab,fun j => (h.longitudinal j).mono hslab,h.lapse.mono hslab,
        fun j => (h.shift j).mono hslab⟩
    refine ⟨hIn,?_⟩
    have hPair := actualWait_restored_pairing_of_chart_tangents e F.base hrad hlift hd hi hfields hcoords
      hJ (hu 0).1.continuousOn (hu 0).2.continuousOn (X := (0 : Four → Four)) contDiffOn_const
      R (amplitude_valid c.quantum z) hB hS hf hfA hfC hfZ w hws hwt
      (fun t ht r => by rw [hwChoice t ht]; exact ((hw t ht).2.2 r).1)
      (fun t ht r => by rw [hwChoice t ht]; exact ((hw t ht).2.2 r).2.1)
    simpa only [movePoints_zero,jIn] using hPair

end QG.Scalar.Fields
