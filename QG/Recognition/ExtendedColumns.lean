import QG.Recognition.Translation
import QG.Recognition.Uniqueness
import QG.Recognition.Uniform

/-! Necessity of the old-span, continuity and all-context tests. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {hbar : ℝ} (C : Continuum hbar)

def headAction : Label ⊕ Four → Unitary C.H C.H
  | .inl z => C.D.S.act (.disp z)
  | .inr a => C.V a

theorem headColumn (b : Label ⊕ Four) (w : Extended) :
    C.column (b :: w) = headAction C b (C.column w) := by cases b <;> rfl

theorem extendedPattern (n : ℕ) :
    Continuous fun p : Fin n → Label ⊕ Four => C.column (List.ofFn p) := by
  induction n with
  | zero => simp only [List.ofFn_zero]; exact continuous_const
  | succ n ih =>
    have hh (v : C.H.E) : Continuous fun b => headAction C b v :=
      continuous_sum_dom.mpr ⟨C.strong v, C.stronglyContinuous v⟩
    simp only [List.ofFn_succ, headColumn]
    exact continuousAction (fun p : Fin (n+1) → Label ⊕ Four => headAction C (p 0)) (fun v => (hh v).comp (continuous_apply _))
      (ih.comp (continuous_pi fun i => continuous_apply i.succ))

theorem necessaryExtendedContinuous : ExtendedContinuous C.extended :=
  fun n m => ((extendedPattern C n).comp continuous_fst).inner
    ((extendedPattern C m).comp continuous_snd)

theorem columnContext (p q r : Extended) (z : ℂ) (he : C.column q = z • C.column r) :
    C.column (p ++ q) = z • C.column (p ++ r) := by
  induction p with
  | nil => exact he
  | cons b p ih => rw [List.cons_append, List.cons_append, headColumn, ih, map_smul, headColumn]

theorem translationZero (v : C.H.E) : C.V 0 v = v := by
  apply (C.V 0).injective
  rw [C.groupLaw, zero_add]

theorem necessaryContexts : AllContexts hbar C.extended := by
  constructor
  · intro b u v
    simp only [Continuum.extended, Matrix.gram_apply, headColumn, LinearIsometryEquiv.inner_map_map]
  intro u p q
  have aux (s t : Extended) (he : C.column s = C.column t) :
      C.extended u (p ++ s) = C.extended u (p ++ t) := by
    have hx := columnContext C p s t 1 (by rwa [one_smul])
    simp only [Continuum.extended, Matrix.gram_apply, hx, one_smul]
  refine ⟨aux _ _ (translationZero C _), aux _ _ (C.zeroLabel _),
    fun a b => aux _ _ (C.groupLaw a b _), ?_⟩
  intro z w
  have he := C.D.S.weyl z w (C.column q)
  rw [C.skew] at he
  rw [Continuum.extended, Matrix.gram_apply, Matrix.gram_apply,
    columnContext C p (.inl z :: .inl w :: q) (.inl (z + w) :: q) _ he, inner_smul_right]

theorem necessaryExtension (ht : ConeTest hbar C.extended) :
    K4 hbar C.kernel C.extended := by
  refine ⟨gram_positive C.column, ?_, necessaryExtendedContinuous C,
    necessaryContexts C, oldSpanOfTotal _ ?_, ht⟩
  · intro w u
    simp only [Continuum.extended, Matrix.gram_apply, oldColumn, Continuum.kernel]
  · rw [show C.column ∘ old = C.D.S.column from funext (oldColumn C)]
    exact continuumTotal C

end QG.Recognition
