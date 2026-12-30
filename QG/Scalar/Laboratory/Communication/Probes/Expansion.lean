import QG.Scalar.Laboratory.Communication.Probes.PolarSlots
import QG.Scalar.Fields.SplitStress.LabSplitFubini

/-! Finite signed coherent expansions on the two independent incident labels. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096


variable {ι κ : Type} [Fintype ι] [Fintype κ]

def Expansion (A : SplitSymbol) (w : ι → ℂ) (L : ι → SplitSymbol) : Prop :=
  ∀ (n : ℕ) (p : ℝ × Space3) (f g : Amp), Amplitude f → Amplitude g →
    A n p f g = ∑ i, w i * L i n p f g

variable {c : Constants} {H : Hilbert} {S : Sectors H} {R : Smoothing}
    {A B : SplitSymbol} {w : ι → ℂ} {L : ι → SplitSymbol} {v : κ → ℂ} {M : κ → SplitSymbol}

theorem Expansion.price (h : Expansion A w L) (hp : ∀ i, SymbolPrice c S R (L i)) :
    SymbolPrice c S R A := by
  have hSum := SymbolPrice.sum (c := c) (S := S) (R := R) Finset.univ
    (fun i => w i • L i) (fun i _ => (hp i).smul (w i))
  refine hSum.congr (fun n f g hf hg => ae_of_all _ fun p => ?_)
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    (h n p f g hf hg).symm

theorem Expansion.product (h : Expansion A w L) (g : Expansion B v M)
    (hp : ∀ i j, SymbolPrice c S R (L i * M j)) : SymbolPrice c S R (A * B) := by
  have hProduct : Expansion (A * B) (fun q : ι × κ => w q.1 * v q.2)
      (fun q => L q.1 * M q.2) := by
    intro n p f a hf ha
    change A n p f a * B n p f a = _
    rw [h n p f a hf ha, g n p f a hf ha, Fintype.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change (w i * L i n p f a) * (v j * M j n p f a) =
      (w i * v j) * (L i n p f a * M j n p f a)
    ring
  exact hProduct.price (fun q => hp q.1 q.2)

def linearFlight (c : Constants) (R : Smoothing) (j : Index) (e : Bool) : SplitSymbol :=
  fun n p f g => labSplitFlightPair c R 1 n j e (if e then f else g) p.1 p.2

theorem linear_expansion (c : Constants) (R : Smoothing) (j : Index) :
    Expansion (linearTerm c R j) (fun e => -legCoefficient e) (linearFlight c R j) := by
  intro n p f g _ _
  simp only [linearTerm, sample, linearMean, Fintype.sum_bool, legCoefficient, linearFlight,
    labSplitFlightPair, Bool.false_eq_true, ite_false, ite_true]
  ring

end QG.Scalar.Measurements.Laboratory
