import QG.Approximation.GramKernels.OrthoStep

/-! The pivot preserves a common band and each line character. Its dependence on the parameters is continuous on a box of nonvanishing pivots. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {H : Hilbert} {n r k j : ℕ} {b : HilbertBasis (Occupation n) ℂ H.E}
    {σ : Fin n → ℂ} {f : Fin k → H.E}

theorem BandSupport.pivot (hb : ∀ i, BandSupport b r (f i)) (i t : Fin k) :
    BandSupport b r (pivotAt f i t) := by
  have h : BandSupport b r (unitLine (f i)) := (hb i).mul _
  rw [pivotAt]
  split
  · exact h
  exact (hb t).sub (h.mul _)

theorem SignedLine.pivot {d : Levels k} (hb : ∀ i, BandSupport b r (f i))
    (hs : ∀ i, SignedLine b σ (d.sign i) (f i)) (i t : Fin k) :
    SignedLine b σ (d.sign t) (pivotAt f i t) := by
  have h : SignedLine b σ (d.sign i) (unitLine (f i)) :=
    (hs i).mul (by simp) (mul_comm ..)
  rw [pivotAt]
  split
  · subst t
    exact h
  have he := h.pair (hs t) ((hb i).mul _)
  exact (hs t).sub (h.mul he.1 he.2)

theorem pivot_continuous {X : Type} [TopologicalSpace X] {g : X → Fin k → H.E}
    (hg : ∀ t, Continuous fun x => g x t) (i : Fin k) (hi : ∀ x, 0 < ‖g x i‖) (t) :
    Continuous (fun x => pivotAt (g x) i t) := by
  have h : Continuous fun x => unitLine (g x i) :=
    ((Complex.continuous_ofReal.comp (hg i).norm).inv₀
      (fun x => Complex.ofReal_ne_zero.mpr (hi x).ne')).smul (hg i)
  by_cases he : i = t
  · simp only [pivotAt,ite_eq_left he]
    exact h
  simp only [pivotAt,ite_eq_right he]
  exact (hg t).sub ((h.inner (hg t)).smul h)

theorem BandLines.pivot {c : Constants} {B : Counts} {d : Levels k}
    {v : Box j j → Fin k → (oscillatorSpace (B.g+B.s)).E} (h : BandLines c B j r d v)
    (i : Fin k) (hi : ∀ θ, 0 < ‖v θ i‖) :
    BandLines c B j r d (fun θ => pivotAt (v θ) i) :=
  ⟨pivot_continuous h.varies i hi,fun θ => BandSupport.pivot (h.band θ) i,
    fun θ => SignedLine.pivot (d := d) (h.band θ) (h.signed θ) i⟩

end QG.Approximation
