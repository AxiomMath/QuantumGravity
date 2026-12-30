import QG.Approximation.GramKernels.ReferenceResolution
import QG.Approximation.GramKernels.MixtureEntry

/-! The same mixture is continuous over the whole shape box in all integer number graphs. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator


variable {c : Constants} {P : WeightedAxes} {B : Counts} {H : Hilbert} {h : ℝ}
    {j k r n : ℕ} {L : LabelLists} {ε : ℝ} {d : Levels k}

def WeightedAxes.referenceFrame (P : WeightedAxes) (B : Counts) :=
  splitResolution P.modes P.split B.g B.s

theorem smooth_sum {X ι : Type} [TopologicalSpace X] [Fintype ι]
    {hh : 0 < h} {U : H.E ≃ₗᵢ[ℂ] Osc n} {v : ι → X → H.E}
    (hv : ∀ i, QG.Oscillator.SmoothFamily hh U (v i)) (a : ι → ℂ) :
    QG.Oscillator.SmoothFamily hh U (fun x => ∑ i, a i • v i x) := by
  intro p
  choose u hu hg using fun i => hv i p
  exact ⟨fun x => ∑ i, a i • u i x,
    continuous_finsetSum _ (fun i _ => (hu i).const_smul (a i)),
    fun x => QG.Spectral.graphSum Finset.univ a (fun i => hg i x)⟩

theorem smooth_ket (P : WeightedAxes) (B : Counts) (hh : 0 < h)
    (U : H.E ≃ₗᵢ[ℂ] Osc (B.g+B.s)) (z : Label) :
    QG.Oscillator.SmoothFamily hh U (fun θ : Box j j => ket hh (P.basis (B.box θ)) U z) := by
  have hb := empty_support (occupationBasis hh U)
  have hv : QG.Oscillator.SmoothFamily hh U (fun _ : Box j j => occupationBasis hh U 0) := by
    rw [← hb.eq_sum]
    exact bandVector_smooth hh U _ _
  have hc : Continuous (fun θ : Box j j =>
      reread (P.referenceFrame B) (P.frameAt B.g B.s θ) z) :=
    reread_continuous P B _ z
  have hw := hv.disp (P.referenceFrame B) hc
  simp_rw [same_move] at hw
  exact hw

namespace Recipe

variable (R : Recipe k) (d : Levels k) (c : Constants) (P : WeightedAxes) (B : Counts)

def family (θ : Box j j) : Fin k → (oscillatorSpace (B.g+B.s)).E :=
  R.assemble d c.quantum (P.basis (B.box θ)) (coordinates _)

theorem smooth (i : Fin k) :
    QG.Oscillator.SmoothFamily c.quantum (coordinates (B.g+B.s)) (fun θ : Box j j => R.family d c P B θ i) :=
  smooth_sum (fun a => smooth_ket P B c.quantum (coordinates _) (R.shift i a)) (R.coeff d i)

theorem family_signed (θ : Box j j) (i) :
    SignedLine (unitBasis c B) (scalarSigns B.g B.s) (d.sign i) (R.family d c P B θ i) :=
  R.signed d c.quantum (P.basis (B.box θ)) (coordinates _) (P.reflects _) i

end Recipe
end QG.Approximation
