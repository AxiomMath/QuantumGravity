import QG.Scalar.Scattering.Products.OrderedGenerator
import QG.Scalar.Scattering.Products.MarkComplex

/-! Bounded representatives of the physical marks on finite occupations. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields
open private realAmplitude_valid imagAmplitude_valid from QG.Scalar.Scattering.Products.MarkComplex

/-- Complexify the finite-occupation line derivative for the chosen mark. -/
def orderedMark {c : Constants} {x : Realized c} (p : Packets x) (S : Sectors x.H)
    (T : Op x.H) (N : ℕ) (j : MarkKind) (g : Amp) : Op x.H :=
  markComplex j (orderedGenerator p S T N) g

/-- On a bounded occupation interval, the complexified derivative belongs to
the physical mark graph and raises the occupation bound by at most two. -/
theorem orderedMark_graph {c : Constants} {x : Realized c} (p : Packets x) (S : Sectors x.H)
    (T : Op x.H) (hF : x.F = S.fock c.hbar) {A : Shear c} (hT : OrderedVertex S A T)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (w : Field x) (j : MarkKind)
    {g : Amp} (hg : Amplitude g) {m N : ℕ} (hm : m ≤ N) {v : x.H.E}
    (hv : v ∈ orderedLow S m) :
    orderedMark p S T N j g v ∈ orderedLow S (m+2) ∧
      Graph (markOperator w j g) (x.J v) (x.J (orderedMark p S T N j g v)) := by
  let d := orderedGenerator p S T N
  let L := orderedLow S (m+2)
  have hLow (f : Amp) (hf : Amplitude f) : d f v ∈ L :=
    orderedGenerator_low p hT hF hf hm hv
  have hDeriv (f : Amp) (hf : Amplitude f) :
      HasDerivAt (fun t : ℝ => w.W (t • f) (x.J v)) (x.J (d f v)) 0 := by
    have he : (fun t : ℝ => w.W (t • f) (x.J v)) =
        (fun t : ℝ => x.J (A.W S B (t • f) v)) := by
      funext t
      exact field_action x A S B hx w (line_valid hf t) v
    rw [he]
    exact (x.J.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
      |>.comp_hasDerivAt 0
        ((orderedLine_expansion p S T hF hT hf).derivative B hf (orderedLow_mono S hm hv))
  have hMark (f : Amp) (hf : Amplitude f) :
      markComponent j d f v ∈ L ∧ MarkReal w f (x.J v) (x.J (markComponent j d f v)) j := by
    have hIf : Amplitude (Complex.I • f) := amplitude_smul _ hf
    have hImag : HasDerivAt (fun t : ℝ => w.W (t • Complex.I • f) (x.J v))
        (Complex.I • x.J ((-Complex.I) • d (Complex.I • f) v)) 0 := by
      rw [map_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      exact hDeriv _ hIf
    have hImagLow : (-Complex.I) • d (Complex.I • f) v ∈ L := L.smul_mem _ (hLow _ hIf)
    cases j with
    | real => exact ⟨hLow f hf, hDeriv f hf⟩
    | imaginary => exact ⟨hImagLow, hImag⟩
    | both =>
      simp only [markComponent, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_apply, add_apply]
      refine ⟨L.smul_mem _ (L.add_mem (hLow f hf) hImagLow),
        x.J (d f v), x.J ((-Complex.I) • d (Complex.I • f) v), hDeriv f hf, hImag, ?_⟩
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_add]
  obtain ⟨hRealLow, hReal⟩ := hMark _ (realAmplitude_valid hg)
  obtain ⟨hImagLow, hImag⟩ := hMark _ (imagAmplitude_valid hg)
  change markComplex j d g v ∈ L ∧
    Graph (markOperator w j g) (x.J v) (x.J (markComplex j d g v))
  simp only [markComplex, add_apply, smul_apply]
  refine ⟨L.add_mem hRealLow (L.smul_mem Complex.I hImagLow),
    (graph_markOperator w j g _ _).mpr ⟨_, _, hReal, hImag, ?_⟩⟩
  rw [map_add, map_smul]

end QG.Scalar.Scattering
