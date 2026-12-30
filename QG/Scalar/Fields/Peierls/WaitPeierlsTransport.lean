import QG.Scalar.Fields.Peierls.WaitLabelSourcePair
import QG.Scalar.Fields.Slices.SliceActualWeight
import QG.Scalar.Fields.Reconstruction.CausalPhysicalWord

/-! From the late canonical representative to the signed physical phase. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Interval InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Geometry.Hamiltonian (Direction)
open QG.Scalar.Geometry.DifferenceProof

private theorem signed_interval_sourceSymplectic (c : Constants) (t : ℝ)
    (f h : ℝ → RealFrameAmbient) :
    sourceSymplectic c (∫ s in min 0 t..max 0 t, f s) (∫ s in min 0 t..max 0 t, h s) =
      2 * c.hbar * (⟪∫ s in 0..t, f s, ∫ s in 0..t, h s⟫_ℂ).im := by
  rcases le_total 0 t with ht | ht
  · simp only [min_eq_left ht,max_eq_right ht,sourceSymplectic_apply]
  · rw [min_eq_right ht,max_eq_left ht,sourceSymplectic_apply,
      intervalIntegral.integral_symm (a := t) (b := 0),
      intervalIntegral.integral_symm (a := t) (b := 0),inner_neg_left,inner_neg_right,neg_neg]

/-- The Peierls phase on the actual matched wait follows from the late
canonical representative. The hypothesis identifies the two causal
boundary slots and their pairings against free label tests. The signed
orientation is used in both physical time integrals. -/
theorem EinsteinFlow.wait_phase_of_canonical_representatives {c : Constants} (F : EinsteinFlow c) :
    ∃ δ > 0, δ ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
      ∀ {x : Realized c} (w : Field x) (e : Canonical.Background x),
        e.flow = F.flow → e.lift = F.base.lift → e.radius ≤ F.base.radius → e.small ≤ δ → e.time ≤ τ →
        ∀ S : History → Tangent, Canonical.Linearizes e S → MarkedCharacteristics w e S →
          ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
          let g := Canonical.waitMetric e d i
          let φ := Canonical.waitScalar e d i
          let I := interior d i
          ∀ J K, CompleteSource g φ I J → CompleteSource g φ I K →
          ∀ {jr ja kr ka : Source},
          Green c g φ I J jr true → Green c g φ I J ja false →
          Green c g φ I K kr true → Green c g φ I K ka false →
          WaitSpatialCarrier d i jr → WaitSpatialCarrier d i ja →
          WaitSpatialCarrier d i kr → WaitSpatialCarrier d i ka → I.Nonempty →
          (∀ t ∈ I,
            let U := fun y => boundaryLegendreDirection c g φ (jr - ja) (t,y)
            let V := fun y => boundaryLegendreDirection c g φ (kr - ka) (t,y)
            ∃ j k, Amplitude j ∧ Amplitude k ∧
              fullCanonicalForm U V = sourceSymplectic c (ampLp j) (ampLp k) ∧
              ∀ v, AmpCore c v →
                let A := candidateRayVelocity c v
                  (stationarySliceChartDirection F.base (Canonical.segment e d i t) v).2
                fullCanonicalForm A U = sourceSymplectic c (ampLp (toAmp c v)) (ampLp j) ∧
                fullCanonicalForm A V = sourceSymplectic c (ampLp (toAmp c v)) (ampLp k)) →
          ∃ f h, Canonical.SliceDual e d i J f ∧ Canonical.SliceDual e d i K h ∧
            PhaseTest w d i f h (sourcePair g J (kr - ka)) ∧
            ((∀ p ∈ locus J, ∀ q ∈ locus K, ¬ Reaches g I p q ∧ ¬ Reaches g I q p) →
              sourcePair g J (kr - ka) = 0) := by
  obtain ⟨δ,hδ,hδF,τ,hτ,hτF,L,_,hLabel⟩ := EinsteinFlow.wait_homogeneous_label_sourcePair F
  refine ⟨δ,hδ,hδF,τ,hτ,hτF,?_⟩
  intro x w e hFlow hl hrad hs ht S hS hTr d i hd hi g φ I J K hJ hK
    jr ja kr ka hjr hja hkr hka hjrc hjac hkrc hkac hI hRep
  obtain ⟨R,hB,hStrong,hFactor,hLabel⟩ := hLabel e hFlow hl hrad hs ht hd hi
  obtain ⟨f,hf,hfp,hfw,hfz⟩ := EinsteinFlow.physicalSliceDual_weighted F e hrad hFlow hl
    (hs.trans hδF) (ht.trans hτF) hd hi hJ
  obtain ⟨h,hh,hhp,hhw,hhz⟩ := EinsteinFlow.physicalSliceDual_weighted F e hrad hFlow hl
    (hs.trans hδF) (ht.trans hτF) hd hi hK
  have hfa (s : ℝ) := (hfp s).1
  have hha (s : ℝ) := (hhp s).1
  have hfc := (ampLp_contDiff_of_probe_zero (fun s => (hfp s).2 0) (hfw 0)).continuous
  have hhc := (ampLp_contDiff_of_probe_zero (fun s => (hhp s).2 0) (hhw 0)).continuous
  have hft := (compactSlice_transport_pairing (c := c) hJ R hB hStrong hfa hfc hfz).1
  have hht := (compactSlice_transport_pairing (c := c) hK R hB hStrong hha hhc hhz).1
  obtain ⟨t,htI,_,_,_,hPeierls,hLate⟩ :=
    wait_causalDifferenceLegendre_latePair e hd hi hI hJ hK hjr hja hkr hka hjrc hjac hkrc hkac
  obtain ⟨j,k,hj,hk,hUV,hRep⟩ := hRep t htI
  let J₀ := ∫ s in min 0 (waitTime d i)..max 0 (waitTime d i), ampLp ((R s).inverse (f s))
  let K₀ := ∫ s in min 0 (waitTime d i)..max 0 (waitTime d i), ampLp ((R s).inverse (h s))
  have hJ₀ : J₀ ∈ screenSpace := screenSpace_intervalIntegral hft
    (fun s => ampLp_mem_screenSpace (mapValid (R s).continuous.2 (hfa s))) _ _
  have hK₀ : K₀ ∈ screenSpace := screenSpace_intervalIntegral hht
    (fun s => ampLp_mem_screenSpace (mapValid (R s).continuous.2 (hha s))) _ _
  have hTest (z : Label) :
      sourceSymplectic c (ampLp (amplitude c.hbar z)) J₀ =
        -sourceSymplectic c (ampLp ((R t).direct (amplitude c.hbar z))) (ampLp j) ∧
      sourceSymplectic c (ampLp (amplitude c.hbar z)) K₀ =
        -sourceSymplectic c (ampLp ((R t).direct (amplitude c.hbar z))) (ampLp k) := by
    obtain ⟨u,hSmooth,hEq,hDir,hSource⟩ := hLabel z
    obtain ⟨v,hv,hR,hU⟩ := hDir t htI
    obtain ⟨hJlate,hKlate⟩ := hLate u hSmooth hEq
    have hUJ := (hSource hJ (f := f) hf hfa hfc hfz).2
    have hUK := (hSource hK (f := h) hh hha hhc hhz).2
    have hSlot := funext hU
    rw [hSlot] at hJlate hKlate
    have hAmp := ampLp_congr (mapValid (R t).continuous.1 (amplitude_valid c.quantum z)) hv.2 hR
    obtain ⟨hj,hk⟩ := hRep v hv
    rw [hAmp]
    exact ⟨hUJ.symm.trans (hJlate.trans (congrArg Neg.neg hj)),
      hUK.symm.trans (hKlate.trans (congrArg Neg.neg hk))⟩
  have hP := hPeierls.trans (hUV.trans (peierls_pair_of_late_transport c (R t)
    hJ₀ hK₀ hj hk (fun z => (hTest z).1) (fun z => (hTest z).2)))
  have hSigned := signed_interval_sourceSymplectic c (waitTime d i)
    (fun s => ampLp ((R s).inverse (f s))) (fun s => ampLp ((R s).inverse (h s)))
  exact ⟨f,h,hf,hh,phaseTest_of_characteristics w e S hTr d hd i hi R (hFactor S hS)
    hft.continuousOn hht.continuousOn (hP.trans hSigned), green_sourcePair_sub_eq_zero hJ hkr hka⟩

end QG.Scalar.Fields
