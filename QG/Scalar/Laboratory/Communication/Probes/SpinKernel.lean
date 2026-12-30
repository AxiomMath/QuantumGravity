import QG.Scalar.Laboratory.Communication.Probes.SpinSlice

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Boson.Removal

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {d e : ℕ} (s : Spins d) (t : Spins e)

def spinKernel (F : Shell d × Shell e → ℂ) : Modes d × Modes e → ℂ :=
  (spinSlice s ×ˢ spinSlice t).indicator fun p => F (p.1.1, p.2.1)

theorem spinKernel_symbol (F : Shell d × Shell e → ℂ) (f g : Amp) :
    Removal.symbol (spinKernel s t F) f g =
      ∫ p, F p * conj (modeProd f (p.1,s)) * modeProd g (p.2,t) := by
  calc
    _ = ∫ p, (spinSlice s ×ˢ spinSlice t).indicator
        (fun p => F (p.1.1, p.2.1) * conj (modeProd f p.1) * modeProd g p.2) p
        ∂(dm d).prod (dm e) := by
      unfold Removal.symbol spinKernel
      congr 1
      funext p
      rw [Set.indicator_mul_left, Set.indicator_mul_left]
    _ = _ := by
      rw [integral_indicator ((spinSlice_measurable s).prod (spinSlice_measurable t)),
        spinInclude_measure, (spinInclude_embedding s t).integral_map]
      rfl

theorem spinKernel_measurable {F : Shell d × Shell e → ℂ} (hF : Measurable F) :
    Measurable (spinKernel s t F) := by
  exact (hF.comp (measurable_fst.fst.prodMk measurable_snd.fst)).indicator
    ((spinSlice_measurable s).prod (spinSlice_measurable t))

theorem spinKernel_mem {F : Shell d × Shell e → ℂ} (hF : MemLp F 2 volume) :
    MemLp (spinKernel s t F) 2 ((dm d).prod (dm e)) := by
  have hs := (spinSlice_measurable s).prod (spinSlice_measurable t)
  rw [spinKernel, memLp_indicator_iff_restrict hs.nullMeasurableSet, spinInclude_measure,
    (spinInclude_embedding s t).memLp_map_measure_iff]
  exact hF

theorem spinKernel_norm {F : Shell d × Shell e → ℂ} (hF : MemLp F 2 volume) :
    ‖(spinKernel_mem s t hF).toLp _‖ = ‖hF.toLp _‖ := by
  have hs := (spinSlice_measurable s).prod (spinSlice_measurable t)
  rw [Lp.norm_toLp, Lp.norm_toLp, spinKernel,
    eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, spinInclude_measure,
    (spinInclude_embedding s t).eLpNorm_map_measure]
  rfl

end QG.Scalar.Measurements.Laboratory
