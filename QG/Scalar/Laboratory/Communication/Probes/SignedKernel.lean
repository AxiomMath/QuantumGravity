import QG.Scalar.Laboratory.Communication.Probes.SignCoordinates
import QG.Scalar.Laboratory.Communication.Probes.SpinKernel

/-! The scalar integral at each finite cutoff is precisely the normal
symbol. The lift preserves the L² norm, including for a pure sign. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096


variable {m d e : ℕ} {a : Fin m → Bool}

namespace SignSplit

variable (P : SignSplit a d e) (s : Spins m)

def kernel (F : Shell m → ℂ) : Modes d × Modes e → ℂ :=
  spinKernel (P.left s) (P.right s) (F ∘ P.collect)

theorem symbol (R : Smoothing) (F : ℕ → Shell m → ℂ)
    (ρ : ℝ) (r : Space3) (n : ℕ) (f g : Amp) :
    signedEntry R a s F ρ r n f g =
      Removal.symbol (P.kernel s (signedAverage R a (F n) ρ r)) f g := by
  rw [P.entry, kernel, spinKernel_symbol]
  simp_rw [Function.comp_apply, P.average]

theorem collect_preserving : MeasurePreserving P.collect volume volume := by
  rw [← funext P.chart_apply]
  exact P.chart_preserving

theorem kernel_mem {F : Shell m → ℂ} (hF : MemLp F 2 volume) :
    MemLp (P.kernel s F) 2 ((dm d).prod (dm e)) :=
  spinKernel_mem _ _ (hF.comp_measurePreserving P.collect_preserving)

theorem kernel_norm {F : Shell m → ℂ} (hF : MemLp F 2 volume) :
    ‖(P.kernel_mem s hF).toLp _‖ = ‖hF.toLp _‖ :=
  (spinKernel_norm (P.left s) (P.right s) (hF.comp_measurePreserving P.collect_preserving)).trans
    (Lp.norm_compMeasurePreserving (hF.toLp F) P.collect_preserving)

end SignSplit

end QG.Scalar.Measurements.Laboratory
