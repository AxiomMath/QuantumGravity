import QG.Approximation.FiniteNets.GaugeTests
import QG.Approximation.FiniteNets.BoundedMark
import QG.Boson.Supply

/-! A common power budget for displacements and fields on a ball of one weighted Fourier norm. The field estimate is linear in that norm. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition

variable {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {E : Spectrum H}
    {p q l : ℕ} {x : H.E} {R C : ℝ}

def pushLabel (D : Dynamics H hbar) (z : Label) := D.S.act (.disp z)
def readLabel (D : Dynamics H hbar) (z : Label) (x : H.E) :=
  now (current D) (.field z) x

@[simp] theorem now_move (D : Dynamics H hbar) (z : Label) (x : H.E) :
    now (current D) (.move z) x = pushLabel D z x := by
  rw [now,Snapshot.act_move,Snapshot.act_nil]
  rfl

theorem regular_constant (hx : x ∈ regularSet E) {ι : Type} [TopologicalSpace ι] :
    Boson.SmoothFamily E (fun _ : ι => x) :=
  fun p => ⟨_,continuous_const,fun _ => reg_graph hx p⟩

theorem smooth_regular {ι : Type} [TopologicalSpace ι] {f : ι → H.E}
    (hf : Boson.SmoothFamily E f) (i : ι) : f i ∈ regularSet E := by
  intro p
  obtain ⟨v,_,hv⟩ := hf p
  exact ⟨_,hv i⟩

theorem smooth_preserved (h : Boson.SmoothActions D D.energy) :
    Preserved (current D) (regularSet D.energy) := by
  constructor
  · intro z x hx
    exact smooth_regular (h.disp (continuous_const (y := z)) (regular_constant hx)) ()
  intro z x hx
  obtain ⟨v,hv,hg⟩ := h.field (continuous_const (y := z)) (regular_constant (ι := Unit) hx)
  exact ⟨_,smooth_regular hv (),hg ()⟩

theorem read_graph (h : Preserved (current D) (regularSet D.energy)) (hx : x ∈ regularSet D.energy)
    (z : Label) : Graph (D.field z).operator x (readLabel D z x) :=
  h.ready hx (.field z) []

structure Price (D : Dynamics H hbar) (p q l : ℕ) (R C : ℝ) : Prop where
  one : 1 ≤ C
  move : ∀ z, ‖gauge l z‖ ≤ R → ∀ x ∈ regularSet D.energy,
    grade D.energy p (pushLabel D z x) ≤ C * grade D.energy q x
  field : ∀ z, ∀ x ∈ regularSet D.energy,
    grade D.energy p (readLabel D z x) ≤ C * ‖gauge l z‖ * grade D.energy q x

structure Priced (D : Dynamics H hbar) : Prop where
  stable : Preserved (current D) (regularSet D.energy)
  costs : ∀ p, ∃ q l, ∀ R : ℝ, 1 ≤ R → ∃ C, Price D p q l R C

theorem Price.enlarge (h : Price D p q l R C) {q' l' C'} (hq : q ≤ q') (hl : l ≤ l')
    (hc : C ≤ C') : Price D p q' l' R C' := by
  have hC := zero_le_one.trans h.one
  have hC' := hC.trans hc
  refine ⟨h.one.trans hc,fun z hz x hx => ?_,fun z x hx => ?_⟩
  · exact (h.move _ ((gauge_mono hl z).trans hz) x hx).trans
      (mul_le_mul hc (grade_mono D.positive hx hq) (grade_nonneg ..) hC')
  exact (h.field z x hx).trans
    (mul_le_mul (mul_le_mul hc (gauge_mono hl z) (norm_nonneg _) hC')
      (grade_mono D.positive hx hq) (grade_nonneg ..) (by positivity))

end QG.Approximation
