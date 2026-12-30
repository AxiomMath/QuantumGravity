import QG.Oscillator.MatrixRuns

/-! Integer number graphs on the full Hilbert space, with the output norm measured after applying (1 + N)^p. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {n p q : ℕ} {x y z : H.E} {R S : ℝ}

abbrev numberScale (b : HilbertBasis (Occupation n) ℂ H.E) := weightSpectrum b shiftLevel

def InPower (b : HilbertBasis (Occupation n) ℂ H.E) (p : ℕ) (x : H.E) (R : ℝ) :=
  (numberScale b).graphBound p x R

namespace InPower

variable {b : HilbertBasis (Occupation n) ℂ H.E}

theorem norm (h : InPower b p x R) : ‖x‖ ≤ R := by
  obtain ⟨y,hy,hb⟩ := h
  exact (energy_norm_le (weightNonnegative b shiftLevel shiftLevel_one) p hy).trans hb

theorem nonneg (h : InPower b p x R) : 0 ≤ R := (norm_nonneg _).trans h.norm

theorem zero (b : HilbertBasis (Occupation n) ℂ H.E) (p : ℕ) (hR : 0 ≤ R) :
    InPower b p 0 R :=
  ⟨0,Recognition.graphMem.mpr ((numberScale b).power p).graph.zero_mem,by rwa [norm_zero]⟩

theorem base (b : HilbertBasis (Occupation n) ℂ H.E) (hx : ‖x‖ ≤ R) : InPower b 0 x R :=
  ⟨x,(energy_zero _ _ _).mpr rfl,hx⟩

theorem mono (h : InPower b p x R) (hr : R ≤ S) : InPower b p x S := by
  obtain ⟨v,hv,hv'⟩ := h
  exact ⟨v,hv,hv'.trans hr⟩

theorem weaken (h : InPower b p x R) (hq : q ≤ p) : InPower b q x R := by
  obtain ⟨v,hv,hv'⟩ := h
  obtain ⟨z,hz,hz'⟩ := energy_mono (weightNonnegative b shiftLevel shiftLevel_one) hq hv
  exact ⟨z,hz,hz'.trans hv'⟩

theorem add (h : InPower b p x R) (h' : InPower b p y S) : InPower b p (x+y) (R+S) := by
  obtain ⟨u,hu,hu'⟩ := h
  obtain ⟨v,hv,hv'⟩ := h'
  exact ⟨u+v,Recognition.graphMem.mpr (((numberScale b).power p).graph.add_mem
    (Recognition.graphMem.mp hu) (Recognition.graphMem.mp hv)),
    (norm_add_le u v).trans (add_le_add hu' hv')⟩

theorem sub (h : InPower b p x R) (h' : InPower b p y S) : InPower b p (x-y) (R+S) := by
  obtain ⟨u,hu,hu'⟩ := h
  obtain ⟨v,hv,hv'⟩ := h'
  exact ⟨u-v,graphSub hu hv,(norm_sub_le u v).trans (add_le_add hu' hv')⟩

theorem symm (h : InPower b p (x-y) R) : InPower b p (y-x) R := by
  obtain ⟨u,hu,hu'⟩ := h
  rw [← neg_sub]
  exact ⟨-u,Recognition.graphMem.mpr (((numberScale b).power p).graph.neg_mem
    (Recognition.graphMem.mp hu)),by rwa [norm_neg]⟩

end InPower
end QG.Approximation
