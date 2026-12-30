import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPackets
import QG.Scalar.BlackHoles.Evaporation.Observations.EarGram
import QG.Scalar.Fields.Operators.MixedShift

/-! The complete ordinary frame of the canonical receipt, with the actual
time addresses, both quadratures and the original physical Lebesgue pairing. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ComplexConjugate ContDiff Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Boson
open QG.Canonical.InstalledSupply (modeQ modeP)
open QG.Scalar.Evaporation (mode_pair positiveBand_mode_valid)

namespace QG.Scalar.Binding.ReceiptFrame

open private pairAmp_modes from QG.Scalar.Fields.Operators.MixedShift

variable {F : Barrier} {s : Span F} {R T a₁ a₂ : ℝ}

private theorem bandWave_positive (G : BandPackets) (j : ℕ) : positiveBand (bandWave G j) := by
  refine ⟨fun n => ?_, G.positive.2.2.1.mul_left, tsupport_mul_subset_right.trans G.positive.2.2.2⟩
  unfold bandWave cis
  have hphase : ContDiff ℝ n (fun k : ℝ => -k * (j : ℝ) * G.sep) := by fun_prop
  exact ((contDiff_const (c := Complex.I)).mul
    (Complex.ofRealCLM.contDiff.comp hphase)).cexp.mul (G.positive.2.1 n)

private theorem disjoint_bandWave_gram {G H : BandPackets} (i j : ℕ)
    (h : Disjoint (tsupport G.g) (tsupport H.g)) :
    waveGram (bandWave G i) (bandWave H j) = 0 := by
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro k
  by_cases hk : k ∈ tsupport G.g
  · have hz := image_eq_zero_of_notMem_tsupport (f := H.g) (disjoint_left.mp h hk)
    simp [bandWave, hz]
  · have hz := image_eq_zero_of_notMem_tsupport (f := G.g) hk
    simp [bandWave, hz]

private theorem physicalLength_pos (c : Constants) {R : ℝ} (hR : 0 < R) :
    0 < length c R := mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))

/-- Every actual receipt packet is admissible in the original Fock
carrier, on both kinds of finite design and at every positive radius. -/
theorem packet_valid (L : Catch s R T a₁ a₂) (c : Constants) (H : Harmonics)
    (hR : 0 < R) (j : Fin L.count) : Amplitude (L.packet c H j) :=
  dilate_valid (physicalLength_pos c hR) (positiveBand_mode_valid H _ (bandWave_positive _ _))

/-- Equal angular modes are separated either by the precise time-packet
Gram or by disjoint supports of the bands. Distinct angular modes
are already orthogonal on the solid-angle measure. -/
theorem packet_pair (L : Catch s R T a₁ a₂) (c : Constants) (H : Harmonics)
    (hR : 0 < R) (i j : Fin L.count) :
    pairAmp (L.packet c H i) (L.packet c H j) = if i = j then 1 else 0 := by
  simp only [Catch.packet, dilate_pair (physicalLength_pos c hR), mode_pair]
  by_cases he : i = j
  · subst j
    simp [bandWave_orthogonal]
  rw [ite_eq_right he]
  by_cases htag : s.tags (L.address i).1 = s.tags (L.address j).1
  · rw [ite_eq_left htag]
    by_cases hb : (L.address i).1 = (L.address j).1
    · rw [congrArg s.g hb, bandWave_orthogonal, ite_eq_right]
      exact fun h => he (L.address.injective (Prod.ext hb h))
    · exact disjoint_bandWave_gram _ _ (s.apart hb htag)
  · rw [ite_eq_right htag]

/-- The complete two-quadrature oscillator family uses the very same
physical packets in both slots. -/
theorem packet_shift (L : Catch s R T a₁ a₂) (c : Constants) (H : Harmonics)
    (hR : 0 < R) : Shift (modeQ ∘ L.packet c H) (modeP ∘ L.packet c H) := by
  refine ⟨fun i => ⟨amplitude_smul _ (packet_valid L c H hR i),
    amplitude_smul _ (packet_valid L c H hR i)⟩, fun i j => ?_⟩
  simp only [Function.comp_apply]
  obtain ⟨hqq, hpp, hqp⟩ := pairAmp_modes (L.packet c H i) (L.packet c H j)
  rw [hqq, hpp, hqp, packet_pair L c H hR]
  split_ifs <;> norm_num [Complex.div_im]

end QG.Scalar.Binding.ReceiptFrame
