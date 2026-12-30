import QG.Scalar.Fields.Slices.SliceDualTimeNearVacuum
import QG.Scalar.Geometry.Flow.StrongTransport

/-! Ordinary compact slice duals transported to the opening of the same signed wait. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval

namespace QG.Scalar.Fields
open ScalarModel Boson
open QG.Scalar.Geometry QG.Scalar.Geometry.DifferenceProof

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

/-- The actual Einstein tangent and inverse on the closed signed wait, on
common size and time caps chosen before the history. -/
theorem matchedEinstein_wait_transport {c : Constants} (F : EinsteinFlow c) :
    ∃ d₀ > 0, d₀ ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧ ∃ K ≥ 1,
      ∀ {x : Realized c} (e : Canonical.Background x), e.flow = F.flow →
        e.small ≤ d₀ → e.time ≤ τ →
        ∀ {d : History} {i : ℕ}, Canonical.Regular e d → i < d.length →
        ∃ R : ℝ → ScalarModel.Tangent,
          (∀ t ∈ uIcc 0 (waitTime d i), TangentBound K (R t) ∧
            (∀ v, AmpCore c v → (R t).direct (toAmp c v) =ᵐ[volume]
              toAmp c (F.tangent (Canonical.restart e d i) v t)) ∧
            (∀ v, AmpCore c v → (R t).inverse (toAmp c v) =ᵐ[volume]
              toAmp c (F.tangent (Canonical.segment e d i t) v (-t)))) ∧
          ∀ a, Amplitude a →
            ContinuousOn (fun t => ampLp ((R t).direct a)) (uIcc 0 (waitTime d i)) ∧
            ContinuousOn (fun t => ampLp ((R t).inverse a)) (uIcc 0 (waitTime d i)) := by
  obtain ⟨d₀, hd₀, hd₀F, τ, hτ, hτF, K, hK, hR⟩ := F.amplitude_transport_continuous
  refine ⟨d₀, hd₀, hd₀F, τ, hτ, hτF, K, hK, ?_⟩
  intro x e hf he₀ heτ d i hd hi
  obtain ⟨hx, δ, hδ, hsize, htime⟩ := regular_restart e hd hi
  obtain ⟨R, hB, hc⟩ := hR ⟨hδ.1, hδ.2.trans he₀⟩ hx hsize
  have hT : 0 ≤ τ / δ := (div_pos hτ hδ.1).le
  have hwin : uIcc 0 (waitTime d i) ⊆ Icc (-(τ / δ)) (τ / δ) :=
    uIcc_subset_Icc (abs_le.mp (by simpa only [abs_zero] using hT))
      (abs_le.mp (htime.trans (div_le_div_of_nonneg_right heτ hδ.1.le)))
  have hseg : Canonical.segment e d i = F.flow (Canonical.restart e d i) :=
    congrFun hf (Canonical.restart e d i)
  refine ⟨R, ?_, fun a ha => ⟨((hc a ha).1).mono hwin, ((hc a ha).2).mono hwin⟩⟩
  intro t ht
  rw [hseg]
  exact hB t (abs_le.mpr (hwin ht))

/-- Pull back a continuous compact slice dual to the opening by actual
inverse transport. The signed and future-oriented integrals both pair with
the corresponding integral of the direct transport. The signed primitive
is differentiable with derivative the inverse-transported slice dual. -/
theorem compactSlice_transport_pairing {c : Constants} {d : History} {i : ℕ}
    {g : Metric4} {φ : Function4} {J : Source} (hJ : CompleteSource g φ (interior d i) J)
    (R : ℝ → Tangent) {K : ℝ} {f : ℝ → Amp}
    (hR : ∀ t ∈ uIcc 0 (waitTime d i), TangentBound K (R t))
    (hstrong : ∀ u, Amplitude u →
      ContinuousOn (fun t => ampLp ((R t).inverse u)) (uIcc 0 (waitTime d i)))
    (hf : ∀ t, Amplitude (f t)) (hc : Continuous (fun t => ampLp (f t)))
    (hzero : ∀ t ∉ Prod.fst '' locus J, f t = 0) :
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
  dsimp only
  let b := fun t => ampLp ((R t).inverse (f t))
  let I := interior d i
  let M := Prod.fst '' locus J
  have hIo : IsOpen I := isOpen_Ioo
  have hM : IsCompact M := (hJ.1.1.union hJ.2.1).image continuous_fst
  have hMI : M ⊆ I := hJ.2.2.2.1
  obtain ⟨hB, hpair⟩ := continuousSlice_transport_integral (c := c) (d := d) (i := i) R
    (fun t ht u hu => ((hR t ht).2 u hu).2) hstrong hf hc
  have hbzero (t : ℝ) (ht : t ∉ M) : b t = 0 := by
    change ampLp ((R t).inverse (f t)) = 0
    rw [hzero t ht]
    exact (ampLp_congr (mapValid (R t).continuous.2 zero_amplitude) zero_amplitude
      (mapZero (R t).continuous.2)).trans ampLp_zero
  have heq : b = I.indicator b := by
    funext t
    by_cases ht : t ∈ I
    · exact (indicator_of_mem ht b).symm
    · rw [indicator_of_notMem ht b]
      exact hbzero t (fun h => ht (hMI h))
  have hbc : Continuous b := heq.symm ▸ continuous_interior_zeroExtension hIo hM hMI
    (hB.mono uIoo_subset_uIcc_self) (fun t _ ht => hbzero t ht)
  refine ⟨hbc, hbzero 0 (fun h => left_notMem_uIoo (hMI h)),
    hbzero (waitTime d i) (fun h => right_notMem_uIoo (hMI h)),
    fun t => (hbc.integral_hasStrictDerivAt 0 t).hasDerivAt, ?_⟩
  intro u hu
  refine ⟨hpair hu, ?_⟩
  exact transportedSlice_integral c R hu (fun t _ => hf t) hbc.continuousOn.intervalIntegrable

end QG.Scalar.Fields
