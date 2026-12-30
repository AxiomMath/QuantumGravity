import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleLabelOps
import QG.Scalar.Fields.Slices.SliceProbeEnergy

/-! Representative changes for the weighted label jets. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

variable {L : ℕ → ℝ} {f g : ℕ → ℝ → Amp}

private theorem response_label_weight_congr (w : Space3 → ℝ) {a b : Amp} (h : a =ᵐ[volume] b) :
    weightAmp w a =ᵐ[volume] weightAmp w b :=
  h.mono fun k hk => by simp only [weightAmp, hk]

/-- Changing representatives near zero strength preserves the jet. -/
theorem ScaleLabelJet.congr_ae (h : ScaleLabelJet L f)
    (he : ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0 : ℝ), f n t =ᵐ[volume] g n t) :
    ScaleLabelJet L g := by
  obtain ⟨hBase, d, e, r, hd, he', hr⟩ := h
  have hAtZero : ∀ᶠ n in atTop, f n 0 =ᵐ[volume] g n 0 :=
    he.mono fun _ hn => hn.self_of_nhds
  have hBase' : ScaleLabel L (fun n => g n 0) := by
    refine ⟨?_, fun j ε hε => ?_⟩
    · filter_upwards [hBase.valid, hAtZero] with n hn hEq
      exact ⟨(amplitude_congr hEq).mp hn.1, fun j =>
        (amplitude_congr (response_label_weight_congr (labelWeight j) hEq)).mp (hn.2 j)⟩
    · filter_upwards [hBase.size j ε hε, hAtZero] with n hn hEq
      exact (normAmp_congr (response_label_weight_congr (labelWeight j) hEq)).symm.trans_le hn
  refine ⟨hBase', d, e, r, hd, he', ?_⟩
  filter_upwards [hr, he] with n hn hEq
  refine ⟨?_, hn.2⟩
  filter_upwards [hn.1, hEq] with t ht hTime
  refine ⟨ht.1, ht.2.1, hTime.symm.trans (ht.2.2.trans ?_)⟩
  exact ((hEq.self_of_nhds.add EventuallyEq.rfl).add EventuallyEq.rfl).add EventuallyEq.rfl

/-- The canonical energy round trip changes only the amplitude representative. -/
theorem ScaleLabelJet.energy_repr (h : ScaleLabelJet L f) (c : Constants) :
    ScaleLabelJet L (fun n t => toAmp c (toEnergy c (f n t))) :=
  h.congr_ae (.of_forall fun n => .of_forall fun t => (toAmp_toEnergy c (f n t)).symm)

end QG.Scalar.Fields
