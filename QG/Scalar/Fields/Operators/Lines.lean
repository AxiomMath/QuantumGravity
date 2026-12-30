import QG.ScalarModel.Amplitudes
import QG.Boson.Cut
import QG.Boson.Characteristics
import QG.Scalar.Fields.Operators.Continuity
import QG.Scalar.Fields.Operators.Ordinary

/-! Stone generators on the full amplitude space, before the choice of a fit. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Fields
open ScalarModel Boson

variable {c : Constants} {H : Hilbert} (a : Shear c) (S : Sectors H) (b : WhiteBasis)
  {f : Amp}

theorem cut_line (hf : Amplitude f) (s t : ℝ) (v : H.E) :
    a.W S b (s • f) (a.W S b (t • f) v) = a.W S b ((s + t) • f) v := by
  rw [a.W_mul S b (line_valid hf s) (line_valid hf t), phase_line, one_smul, add_smul]

theorem cut_continuous (hf : Amplitude f) (v : H.E) :
    Continuous fun t : ℝ => a.W S b (t • f) v :=
  continuous_iff_continuousAt.mpr fun t =>
    a.W_tendsto S b (line_valid hf) (line_valid hf t) ((line_continuous hf).tendsto t) v

theorem ordinary_continuous (hf : Amplitude f) (v : H.E) :
    Continuous fun t : ℝ => S.displacement (t • f) v :=
  continuous_iff_continuousAt.mpr fun t =>
    S.displacement_tendsto (line_valid hf) (line_valid hf t) ((line_continuous hf).tendsto t) v

theorem lines (hf : Amplitude f) :
    ∃ P Q : Spectrum H, Stone P (fun t => a.W S b (t • f)) ∧
      Stone Q (fun t => S.displacement (t • f)) := by
  obtain ⟨P, hP⟩ := stone_exists _ (cut_line a S b hf) (cut_continuous a S b hf)
  obtain ⟨Q, hQ⟩ := stone_exists _ (ordinary_line S hf) (ordinary_continuous S hf)
  exact ⟨P, Q, hP, hQ⟩

end QG.Scalar.Fields
