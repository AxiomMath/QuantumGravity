import QG.Scalar.Laboratory.Communication.Apertures.BandReader
import QG.Scalar.Laboratory.Communication.Apertures.IncidentPairing

/-! Pair the unselected coherent band read with the physical incident
packet, using the same forty position and momentum coordinates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Canonical.InstalledSupply
open private position_pairing packet_integrable from QG.Scalar.Laboratory.Communication.Apertures.IncidentPairing
open private bandProduct_mem from QG.Scalar.Laboratory.Communication.Apertures.BandCoherent

variable {c : Constants} {x : Realized c} {j : ℕ}

private theorem bandScalar_packet_pairing (E : Envelopes) {f : Amp} (hf : Amplitude f) :
    (∫ X, conj (bandScalar c j f X) * packet E j X) =
      ∫ p, conj (bandProduct c j f p) * ∏ i, packetAmp c E j i (p i) sc := by
  let F (X p : Forty) :=
    conj (positionRow c (physicalS j) p X) * packet E j X * conj (bandProduct c j f p)
  let C := ‖(((physicalS j * c.length / (2 * Real.pi)) ^ (60 : ℕ) : ℝ) : ℂ)‖
  have hPacket := packet_integrable E j
  have hBand := (bandProduct_mem c j hf).1
  have hpos : Continuous (fun w : Forty × Forty => positionRow c (physicalS j) w.2 w.1) := by
    unfold positionRow cis
    fun_prop
  have hF : Integrable (fun w : Forty × Forty => F w.1 w.2) (volume.prod volume) := by
    refine ((hPacket.norm.const_mul C).mul_prod hBand.norm).mono' ?_ ?_
    · exact (hpos.star.aestronglyMeasurable.mul hPacket.aestronglyMeasurable.comp_fst).mul
        hBand.aestronglyMeasurable.comp_snd.star
    · refine ae_of_all _ fun w => ?_
      have he : ‖positionRow c (physicalS j) w.2 w.1‖ = C := by
        rw [positionRow, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, mul_one]
      change ‖F w.1 w.2‖ ≤ C * ‖packet E j w.1‖ * ‖bandProduct c j f w.2‖
      simp only [F, norm_mul, Complex.norm_conj, he, le_refl]
  calc
    _ = ∫ X, ∫ p, F X p := by
      refine integral_congr_ae (ae_of_all _ fun X => ?_)
      change conj (∫ p, positionRow c (physicalS j) p X * bandProduct c j f p) * packet E j X = _
      rw [← integral_conj, ← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [F, map_mul]
      ac_rfl
    _ = ∫ p, ∫ X, F X p := integral_integral_swap hF
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [F, integral_mul_const, position_pairing]
      exact mul_comm _ _

private theorem pairAmp_packet_scalar (E : Envelopes) (i : Fin 40) (f : Amp) :
    pairAmp f (packetAmp c E j i) = ∫ k, conj (f k sc) * packetAmp c E j i k sc := by
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  refine Finset.sum_eq_single sc (fun a _ ha => ?_) (fun h => (h (Finset.mem_univ _)).elim)
  simp [packetAmp, ha]

private theorem bandProduct_packet_pairing (E : Envelopes) {f h g : Amp}
    (hsplit : h + g = f) (hg : ∀ᵐ k ∂volume, k ∉ lowRegion x → g k = 0)
    (hSupport : ∀ i k, k ∈ tsupport (packetAmp c E j i) →
      lowEdge x ≤ c.length * ‖k‖ ∧ |c.length * ‖k‖ - bandSlot j i| < (j : ℝ)^(-3 : ℤ)) :
    (∫ p, conj (bandProduct c j h p) * ∏ i, packetAmp c E j i (p i) sc) =
      conj (∏ i, pairAmp (packetAmp c E j i) f) := by
  have hgP : ∀ᵐ p : Forty ∂volume, ∀ i, p i ∉ lowRegion x → g (p i) = 0 :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin 40 => (volume : Measure Space3)) i).ae hg
  calc
    _ = ∫ p : Forty, ∏ i, conj (f (p i) sc) * packetAmp c E j i (p i) sc := by
      refine integral_congr_ae ?_
      filter_upwards [hgP] with p hp
      by_cases hBand : highSupport c j p
      · simp only [bandProduct, hBand, ite_true, map_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : p i ∈ tsupport (packetAmp c E j i)
        · have hz := hp i (not_lt.mpr (hSupport i (p i) hi).1)
          have he : f (p i) = h (p i) := by rw [← hsplit, Pi.add_apply, hz, add_zero]
          rw [he]
        · have hz := image_eq_zero_of_notMem_tsupport hi
          rw [hz, Pi.zero_apply, mul_zero, mul_zero]
      · obtain ⟨i, hi⟩ : ∃ i, ¬ |c.length * ‖p i‖ - bandSlot j i| < (j : ℝ)^(-3 : ℤ) :=
          not_forall.mp hBand
        have hz := image_eq_zero_of_notMem_tsupport
          (fun hm => hi (hSupport i (p i) hm).2)
        simp only [bandProduct, hBand, ite_false, map_zero, zero_mul]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, Pi.zero_apply, mul_zero])
    _ = ∏ i, ∫ k, conj (f k sc) * packetAmp c E j i k sc :=
      integral_fintype_prod_volume_eq_prod (fun i k => conj (f k sc) * packetAmp c E j i k sc)
    _ = _ := by simp only [← pairAmp_packet_scalar, map_prod, pair_conj]

/-- The adjoint packet column has the product of the forty exact
one-particle overlaps against every ordinary exponential vector. -/
theorem BandReader.packet_pairing {S : Sectors x.H} {T : x.H.E →L[ℂ] FrameSpace x.H}
    (hT : BandReader x S j T) (E : Envelopes)
    (hSupport : ∀ i k, k ∈ tsupport (packetAmp c E j i) →
      lowEdge x ≤ c.length * ‖k‖ ∧ |c.length * ‖k‖ - bandSlot j i| < (j : ℝ)^(-3 : ℤ))
    (hLp : MemLp (fun X => packet E j X • S.vac) 2 volume) {f : Amp} (hf : Amplitude f) :
    ⟪S.expVec f, T.adjoint (hLp.toLp _)⟫_ℂ = conj (∏ i, pairAmp (packetAmp c E j i) f) := by
  obtain ⟨h,g,hh,hg,hhV,hgV,hsplit⟩ := split_coherent_labels (lowRegion_measurable x) hf
  have hRead : ⇑(T (S.expVec f)) =ᵐ[volume] (fun X => bandScalar c j h X • S.expVec g) :=
    hsplit ▸ hT.coherent h g hh hg hhV hgV
  have hVac : ⟪S.expVec g, S.vac⟫_ℂ = 1 := by
    rw [Sectors.vac, S.coherent_pair hg zero_amplitude]
    simp [pairAmp]
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  calc
    _ = ∫ X, conj (bandScalar c j h X) * packet E j X := by
      refine integral_congr_ae ?_
      filter_upwards [hRead, hLp.coeFn_toLp] with X hX hP
      rw [hX, hP, inner_smul_left, inner_smul_right, hVac, mul_one]
    _ = _ := (bandScalar_packet_pairing E hh).trans (bandProduct_packet_pairing E hsplit hgV hSupport)

end QG.Scalar.Measurements.Laboratory
