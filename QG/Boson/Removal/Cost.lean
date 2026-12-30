import QG.Boson.Removal.Normal
import QG.Boson.WeightedPair.Radial

noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace QG.Boson.Removal
open ScalarModel

def symbol {d e : ℕ} (K : Modes d × Modes e → ℂ) (f g : Amp) : ℂ :=
  ∫ p, K p * conj (modeProd f p.1) * modeProd g p.2 ∂(dm d).prod (dm e)

def cost (m : ℕ) {d : ℕ} (a : Modes d) : ℝ :=
  ∏ i, ((1 + ‖a.1 i‖)^m * removalWeight (a.1 i))

def costly (m : ℕ) {d e : ℕ} (K : Modes d × Modes e → ℂ) (p : Modes d × Modes e) : ℂ :=
  K p * (cost m p.1 : ℂ) * (cost m p.2 : ℂ)

end QG.Boson.Removal
