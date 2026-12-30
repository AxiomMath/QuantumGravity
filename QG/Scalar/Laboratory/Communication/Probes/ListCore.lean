import QG.Scalar.Laboratory.Communication.Probes.ListAverage
import QG.Scalar.Laboratory.Communication.Probes.SignedKernel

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

/-- The smooth part of the estimate after extracting the individual logs. -/
def listCore (R : Smoothing) (a : Fin m → Bool) (ρ : ℝ) (q : Shell m) : ℝ :=
  ‖labSplitTimeFactor R ρ (signedFrequency a q)‖ *
    radialTail (ρ • signedVector a q) * ∏ i, radialTail (q i)

namespace SignSplit

variable (P : SignSplit a d e)

theorem kernel_measurable (s : Spins m) {F : Shell m → ℂ} (hF : Measurable F) :
    Measurable (P.kernel s F) :=
  spinKernel_measurable _ _ (hF.comp P.collect_preserving.measurable)

theorem kernel_le (s : Spins m) (F : Shell m → ℂ) (p : Modes d × Modes e) :
    ‖P.kernel s F p‖ ≤ ‖F (P.collect (p.1.1,p.2.1))‖ := by
  unfold kernel spinKernel
  by_cases hp : p ∈ spinSlice (P.left s) ×ˢ spinSlice (P.right s)
  · rw [Set.indicator_of_mem hp]
    exact le_rfl
  rw [Set.indicator_of_notMem hp, norm_zero]
  exact norm_nonneg _

theorem collect_prod (G : Space3 → ℝ) (q : Shell d × Shell e) :
    (∏ i, G (P.collect q i)) = (∏ i, G (q.1 i)) * ∏ i, G (q.2 i) := by
  let f (i : Fin m) := G (P.collect q i)
  rw [← Fintype.prod_equiv P.order (f ∘ P.order) f (fun _ => rfl), Fintype.prod_sum_type]
  simp [f, collect]

end SignSplit

end QG.Scalar.Measurements.Laboratory
