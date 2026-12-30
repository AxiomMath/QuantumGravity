import QG.Canonical.SpareReset
import QG.Canonical.Controller

/-! Volume III · The canonical stencils are the addressed pairs. The other pairs complete
the finite ordinary one-particle plane. -/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace QG.Canonical.Spares
open ScalarModel ScalarModel.Lab

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A}

/-- Spans in the one-particle space use equality of representatives a.e. -/
def finitePlane (A : OscFrame w ι) (f : Amp) :=
  let addressed := Set.range A.q ∪ Set.range A.p
  ∃ h ∈ Submodule.span ℂ (addressed ∪ realMate '' addressed), f =ᵐ[volume] h

structure Frame (D : Ordinary A) (m : ℕ) extends Columns x.H ((ι ⊕ Fin m) → ℕ) where
  q : (ι ⊕ Fin m) → Amp
  p : (ι ⊕ Fin m) → Amp
  first : ∀ i, q (.inl i) = A.q i ∧ p (.inl i) = A.p i
  pairs : Shift q p
  species : ∀ i, (ScalarOnly (q i) ∧ ScalarOnly (p i)) ∨ (TensorOnly (q i) ∧ TensorOnly (p i))
  spans : ∀ f, finitePlane A f ↔
    ∃ h ∈ Submodule.span ℝ (Set.range q ∪ Set.range p), f =ᵐ[volume] h
  spare : Columns D.rem (Fin m → ℕ)
  remaining : Unitary rem spare.rem
  split : ∀ a v, V a v =
    D.V (a ∘ Sum.inl) (spare.V (a ∘ Sum.inr) (remaining v))
  ladder : ∀ i a v,
    let plus := Real.sqrt ((a i : ℝ)+1) • V (changeNumber a i (a i+1)) v
    let minus := Real.sqrt (a i) • V (changeNumber a i (a i-1)) v
    Graph (w.freeΦ (q i)).operator (V a v) ((Real.sqrt 2)⁻¹ • (plus+minus)) ∧
    Graph (w.freeΦ (p i)).operator (V a v) ((Complex.I / Real.sqrt 2) • (plus-minus))

variable {m r : ℕ} {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}
    (F : Frame D m) (B : Timing.DialBank x r) (C : Timing.Circle D S ε y g t)

def disjointClock :=
  ∀ s k i, pairAmp (B.f s k) (F.q i) = 0 ∧ pairAmp (B.f s k) (F.p i) = 0 ∧
    pairAmp (realMate (B.f s k)) (F.q i) = 0 ∧ pairAmp (realMate (B.f s k)) (F.p i) = 0

def prepared (s : Timing.Preset) (τ σ : State x.H) :=
  reset F.toColumns 0 x.o σ ∧
    (∑' j, ENNReal.ofReal (‖τ.vec j - Timing.startClock B C s (pilotShift A y (σ.vec j))‖^2)) ≤
      ENNReal.ofReal (ε^2)

theorem stock {s : Timing.Preset} {τ σ : State x.H} (h : prepared F B C s τ σ) :
      F.read σ 0 0 = 1 ∧
      (∀ a i, a (Sum.inr i) ≠ 0 → F.read σ a a = 0) ∧
      (∀ U : Op F.rem, σ.read ((F.V 0).toContinuousLinearMap.comp
        (U.comp (F.V 0).toContinuousLinearMap.adjoint)) =
        ∑' a, ev ((F.V a).toContinuousLinearMap.adjoint x.o) U) ∧
      (∑' j, ENNReal.ofReal (‖τ.vec j - Timing.startClock B C s (pilotShift A y (σ.vec j))‖^2)) ≤
        ENNReal.ofReal (ε^2) := by
  obtain ⟨ok, approx⟩ := h
  refine ⟨?_, ?_, reset_marginal ok, approx⟩
  · exact (reset_column_mass ok 0).trans (ite_eq_left rfl)
  · intro a i hi
    exact (reset_column_mass ok a).trans
      (ite_eq_right (fun h => hi (congrFun h (Sum.inr i))))

end QG.Canonical.Spares
