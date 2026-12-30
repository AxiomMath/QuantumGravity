import QG.Canonical.BlackHoles.PartnerSplit
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.TwoWaves
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

/-! The exact separation of the ordinary grid waves and the already
emitted partner on the original Fock space. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Boson QG.Recognition
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3}
variable {D : PartnerFrame.Data s μ} (P : PartnerPorts.Data x H F d D)

/-- Keep the complement of the reserved partner frequencies. The
projection acts on all scalar and TT components at the same frequency. -/
def ordinaryWaveProjection : WaveProjection where
  keep := PartnerSplit.ordinaryAmp P
  valid := fun _ hf => PartnerSplit.ordinaryAmplitude P hf
  symmetric f g _ _ := by
    unfold pairAmp
    apply integral_congr_ae
    apply Eventually.of_forall
    intro k
    by_cases hk : k ∈ PartnerSplit.partnerMomenta P <;>
      simp [PartnerSplit.ordinaryAmp, hk]
  idempotent f g _ _ := by
    have h : PartnerSplit.ordinaryAmp P (PartnerSplit.ordinaryAmp P g) =
        PartnerSplit.ordinaryAmp P g := by
      funext k a
      by_cases hk : k ∈ PartnerSplit.partnerMomenta P <;>
        simp [PartnerSplit.ordinaryAmp, hk]
    rw [h]

theorem ordinaryWaveProjection_reject (f : Amp) :
    (ordinaryWaveProjection P).reject f = PartnerSplit.partnerAmp P f := by
  funext k a
  by_cases hk : k ∈ PartnerSplit.partnerMomenta P <;>
    simp [WaveProjection.reject, ordinaryWaveProjection, PartnerSplit.ordinaryAmp,
      PartnerSplit.partnerAmp, hk]

variable {K : Hilbert} (J : Split x.H x.H K)

/-- The canonical frequency split is the second quantization of the
two indicators, including the vacuum and all occupation sectors. -/
def partnerFrequencySplit : Iso x.H K :=
  splitLift x.F J (ordinaryWaveProjection P)

theorem partnerFrequencySplit_expVec (f : Amp) (hf : Amplitude f) :
    partnerFrequencySplit P J (x.F.expVec f) =
      J.pair (x.F.expVec (PartnerSplit.ordinaryAmp P f))
        (x.F.expVec (PartnerSplit.partnerAmp P f)) := by
  rw [partnerFrequencySplit, splitLift_expVec _ _ _ hf, ordinaryWaveProjection_reject]
  rfl

/-- A vector supported entirely on the partner frequencies reads the
same coherent coefficient after removing the ordinary amplitude. -/
theorem partnerFrequency_coherent {v : x.H.E}
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ a, x.F.wave n v k a ≠ 0 →
      ∀ j, k j ∈ PartnerSplit.partnerMomenta P) {f : Amp} (hf : Amplitude f) :
    ⟪x.F.expVec (PartnerSplit.partnerAmp P f), v⟫_ℂ = ⟪x.F.expVec f, v⟫_ℂ := by
  apply (x.F.inner (x.F.expVec (PartnerSplit.partnerAmp P f)) v).unique
  refine (x.F.inner (x.F.expVec f) v).congr_fun fun n => ?_
  unfold sectorInner
  apply integral_congr_ae
  filter_upwards [hv n, x.F.exponential _ hf n,
    x.F.exponential _ (PartnerSplit.partnerAmplitude P hf) n] with k hk hfull hcut
  rw [hfull, hcut]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : x.F.wave n v k a = 0
  · simp [h]
  · have hcoeff : exponentialSector (PartnerSplit.partnerAmp P f) n k a =
        exponentialSector f n k a := by
      unfold exponentialSector
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      simp [PartnerSplit.partnerAmp, hk a h j]
    rw [hcoeff]

/-- No partner-supported occupation is changed by the ordinary split.
The equality holds in the full tensor-product norm. -/
theorem partnerFrequencySplit_supported {v : x.H.E}
    (hv : ∀ n, ∀ᵐ k ∂volume, ∀ a, x.F.wave n v k a ≠ 0 →
      ∀ j, k j ∈ PartnerSplit.partnerMomenta P) :
    partnerFrequencySplit P J v = J.pair x.o v := by
  let E := partnerFrequencySplit P J
  let q := J.pair x.o v
  have htotal : Total (fun f : {f : Amp // Amplitude f} => x.F.expVec f) := by
    rw [totalSpan]
    apply x.F.total.mono
    apply Submodule.span_mono
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
  have ho : x.o = x.F.o := x.Q.vacuum
  have hadj : E.toContinuousLinearMap.adjoint q = v := by
    apply eqByTotal htotal
    intro f
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪partnerFrequencySplit P J (x.F.expVec f.val), q⟫_ℂ = _
    rw [partnerFrequencySplit_expVec P J f.val f.property, J.inner, ho,
      inner_empty x.F _ _ (fun _ => vacuum_positive x.F), vacuum_empty]
    have hempty : x.F.wave 0 (x.F.expVec (PartnerSplit.ordinaryAmp P f.val)) 0 default = 1 := by
      have h := x.F.exponential _ (PartnerSplit.ordinaryAmplitude P f.property) 0
      rw [Measure.volume_pi_eq_dirac (0 : Shell 0), ae_dirac_eq] at h
      rw [h]
      simp [exponentialSector]
    rw [hempty, map_one, one_mul, one_mul, partnerFrequency_coherent P hv f.property]
  have hdiag : ⟪q,q⟫_ℂ = ⟪v,v⟫_ℂ := by
    rw [J.inner, ho, vacuum_unit, one_mul]
  have hmix : ⟪E v,q⟫_ℂ = ⟪v,v⟫_ℂ := by
    change ⟪E.toContinuousLinearMap v,q⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
  have hz : ⟪E v - q, E v - q⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, E.inner_map_map, hdiag, hmix,
      ← inner_conj_symm q (E v), hmix, inner_self_conj]
    simp
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

/-- In particular the actual signed and coded packet has the ordinary
vacuum as its first tensor factor at every integer slot. -/
theorem partnerFrequencySplit_packet (slot : ℤ) (j : D.Index) :
    partnerFrequencySplit P J (P.packet slot j) = J.pair x.o (P.packet slot j) := by
  apply partnerFrequencySplit_supported P J
  intro n
  filter_upwards [P.support slot j n] with k hk a ha l
  obtain ⟨b, hb, hf⟩ := ((hk a ha).1 l).2
  exact Set.mem_iUnion₂.mpr ⟨b, hb, hf⟩

end QG.Scalar.Microscopic
