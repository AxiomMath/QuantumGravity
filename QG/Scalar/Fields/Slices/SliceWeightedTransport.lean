import QG.Scalar.Fields.Slices.SliceActualWeight
import QG.Scalar.Fields.Slices.SliceProbeOrdinary
import QG.Scalar.Fields.Slices.SliceTransportTime

/-! The weighted compact slice representative and actual inverse
transport on the same signed Einstein wait. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology Interval

namespace QG.Scalar.Fields
open ScalarModel Boson QG.Scalar.Geometry

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

/-- The actual compact source representative is smooth in all probe
weights and vanishes near both endpoints. Pulling back in the ordinary
physical norm gives the signed interaction-picture primitive and both
orientations of its symplectic pairing on the actual Einstein wait. -/
theorem EinsteinFlow.weightedCompactSlice_transport {c : Constants} (F : EinsteinFlow c) :
    ∃ d₀ > 0, d₀ ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧ ∃ K ≥ 1,
      ∀ {x : Realized c} (e : Canonical.Background x), e.radius ≤ F.base.radius →
        e.flow = F.flow → e.lift = F.base.lift → e.small ≤ d₀ → e.time ≤ τ →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        ∀ {J : Source}, CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i)
          (interior d i) J →
        ∃ (f : ℝ → Amp) (R : ℝ → Tangent), Canonical.SliceDual e d i J f ∧
          (∀ t, Probe c (f t)) ∧ (∀ m, ContDiff ℝ ∞ (fun t => ampLp (probeWeight c m (f t)))) ∧
          (∀ t ∉ Prod.fst '' locus J, f t = 0) ∧
          f =ᶠ[𝓝 0] (fun _ => 0) ∧ f =ᶠ[𝓝 (waitTime d i)] (fun _ => 0) ∧
          (∀ t ∈ uIcc 0 (waitTime d i), TangentBound K (R t) ∧
            (∀ v, AmpCore c v → (R t).direct (toAmp c v) =ᵐ[volume]
              toAmp c (F.tangent (Canonical.restart e d i) v t)) ∧
            (∀ v, AmpCore c v → (R t).inverse (toAmp c v) =ᵐ[volume]
              toAmp c (F.tangent (Canonical.segment e d i t) v (-t)))) ∧
          let b := fun t => ampLp ((R t).inverse (f t))
          let lo := min 0 (waitTime d i)
          let hi := max 0 (waitTime d i)
          Continuous b ∧ b 0 = 0 ∧ b (waitTime d i) = 0 ∧
            (∀ t, HasDerivAt (fun s => ∫ v in 0..s, b v) (b t) t) ∧
            ∀ u, Amplitude u →
              let p := fun t => 2 * c.hbar * (pairAmp ((R t).direct u) (f t)).im
              (∫ t in 0..waitTime d i, p t) = sourceSymplectic c (ampLp u)
                (∫ t in 0..waitTime d i, b t) ∧
              (∫ t in lo..hi, p t) = sourceSymplectic c (ampLp u) (∫ t in lo..hi, b t) := by
  obtain ⟨d₀,hd₀,hd₀F,τ,hτ,hτF,K,hK,hR⟩ := matchedEinstein_wait_transport F
  refine ⟨d₀,hd₀,hd₀F,τ,hτ,hτF,K,hK,?_⟩
  intro x e hr hf hl hs ht d i hd hi J hJ
  obtain ⟨f,hdual,hprobe,hweighted,hz⟩ :=
    QG.Scalar.Fields.EinsteinFlow.physicalSliceDual_weighted F e hr hf hl (hs.trans hd₀F) (ht.trans hτF) hd hi hJ
  obtain ⟨R,hRmatch,hRstrong⟩ := hR e hf hs ht hd hi
  obtain ⟨hzero₀,hzero₁⟩ := compactSlice_zero_near_endpoints hJ hz
  have hordinary := ampLp_contDiff_of_probe_zero (fun t => (hprobe t).2 0) (hweighted 0)
  refine ⟨f,R,hdual,hprobe,hweighted,hz,hzero₀,hzero₁,hRmatch,?_⟩
  exact compactSlice_transport_pairing hJ R (fun t ht => (hRmatch t ht).1)
    (fun u hu => (hRstrong u hu).2) (fun t => (hprobe t).1) hordinary.continuous hz

end QG.Scalar.Fields
