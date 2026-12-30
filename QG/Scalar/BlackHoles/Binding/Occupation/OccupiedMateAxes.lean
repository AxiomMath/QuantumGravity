import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedAnalysis
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The same ordered occupied axes on both clock signs, paired by the physical mate. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.OccupiedMateAxes

open GlobalTableSpectrum (floor)
open MovingCellInternal (Allowed basis)
open MovingDigitSupply (digits)
open OccupiedAnalysis (Axes Ordered)
open private cellEvent from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReleaseFibre

variable {c : Constants} (x : Realized c) (μ : Measure Front.Fine)

local notation "ν" => μ.prod (volume : Measure ℝ)
local notation "mate" => x.θ.boundary.symmetry.mate

private def mateLp : Lp x.H.E 2 ν →SL[starRingEnd ℂ] Lp x.H.E 2 ν :=
  (RowMate.mateOp x.θ.boundary.symmetry).compLpL 2 ν

private theorem mateLp_ae (d : Lp x.H.E 2 ν) :
    ∀ᵐ e ∂ν, mateLp x μ d e = mate (d e) :=
  (RowMate.mateOp x.θ.boundary.symmetry).coeFn_compLpL d

private theorem mateLp_involutive : Function.Involutive (mateLp x μ) := by
  intro d
  apply Lp.ext
  filter_upwards [mateLp_ae x μ (mateLp x μ d), mateLp_ae x μ d] with e he he'
  exact he.trans ((congrArg mate he').trans (x.θ.boundary.symmetry.involutive _))

private theorem mateLp_inner (d f : Lp x.H.E 2 ν) :
    ⟪mateLp x μ d, mateLp x μ f⟫_ℂ = conj ⟪d, f⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [mateLp_ae x μ d, mateLp_ae x μ f] with e hd hf
  change ⟪mateLp x μ d e, mateLp x μ f e⟫_ℂ = conj ⟪d e, f e⟫_ℂ
  rw [hd, hf]
  exact x.θ.boundary.symmetry.anti _ _

private theorem mateLp_support {Z : Set (Front.Fine × ℝ)} (d : Lp x.H.E 2 ν)
    (hd : ∀ᵐ e ∂ν, d e ≠ 0 → e ∈ Z) :
    ∀ᵐ e ∂ν, mateLp x μ d e ≠ 0 → e ∈ Z := by
  filter_upwards [mateLp_ae x μ d, hd] with e he hs hne
  apply hs
  intro hz
  apply hne
  rw [he, hz]
  exact map_zero (RowMate.mateOp x.θ.boundary.symmetry)

private theorem axes_total {a : Cell} (A : Axes x.H μ a) (d : Lp x.H.E 2 ν)
    (hd : ∀ᵐ e ∂ν, d e ≠ 0 → e ∈ cellEvent a.mate) :
    d ∈ closure (Submodule.span ℂ (range (fun i => mateLp x μ (A.vector i))) :
      Set (Lp x.H.E 2 ν)) := by
  let M := mateLp x μ
  let V := Submodule.span ℂ (range (fun i => M (A.vector i)))
  have hle : (Submodule.span ℂ (range A.vector)).topologicalClosure ≤
      V.topologicalClosure.comap M.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change M (A.vector i) ∈ V.topologicalClosure
      apply Submodule.le_topologicalClosure V
      exact Submodule.subset_span ⟨i, rfl⟩
    · exact (Submodule.isClosed_topologicalClosure V).preimage M.continuous
  have hm := hle (A.total (M d) (mateLp_support x μ d hd))
  change M (M d) ∈ V.topologicalClosure at hm
  rw [mateLp_involutive x μ d] at hm
  exact hm

/-- Conjugate the ordered axes pointwise on the same release measure. -/
def axes {a : Cell} (A : Axes x.H μ a) : Axes x.H μ a.mate where
  vector i := mateLp x μ (A.vector i)
  ortho := by
    change Orthonormal ℂ (fun i : Bool × Allowed (digits a.scaleIndex) => mateLp x μ (A.vector i))
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪mateLp x μ (A.vector i), mateLp x μ (A.vector j)⟫_ℂ = _
    rw [mateLp_inner, orthonormal_iff_ite.mp A.ortho i j]
    split_ifs <;> simp only [map_zero, map_one]
  support i := mateLp_support x μ (A.vector i) (A.support i)
  total := axes_total x μ A

theorem axes_read_mate {a : Cell} (A : Axes x.H μ a) (side : Bool)
    (i : Allowed (digits a.scaleIndex)) :
    ∀ᵐ e ∂ν, (axes x μ A).read side (basis _ i) e = mate (A.read side (basis _ i) e) := by
  have hneg : (axes x μ A).read side (basis _ i) = (axes x μ A).vector (side, i) :=
    OccupiedBasis.read_basis (axes x μ A).vector (axes x μ A).ortho side i
  have hpos : A.read side (basis _ i) = A.vector (side, i) :=
    OccupiedBasis.read_basis A.vector A.ortho side i
  rw [hneg, hpos]
  exact mateLp_ae x μ (A.vector (side, i))

/-- Supply one positive family at every eligible dyad and mesh index. -/
abbrev Positive (H : Hilbert) (μ : Measure Front.Fine) (n : ℕ) :=
  ∀ (j k : ℕ), floor n ≤ (Cell.mk j true false k).scaleIndex →
    (Cell.mk j true false k).band.Nonempty → Axes H μ (Cell.mk j true false k)

/-- Use the supplied axes on the positive cell and derive the negative axes. -/
def ordered {n : ℕ} (G : Positive x.H μ n) : Ordered x.H μ n := by
  rintro ⟨j, s, p, k⟩ hp hfirst hband
  change p = false at hp
  subst p
  cases s
  · exact axes x μ (G j k hfirst hband)
  · exact G j k hfirst hband

/-- For either clock sign, the opposite ordered read is the physical mate
at each prescribed basis vector and on the same measure. -/
theorem ordered_read_mate {n : ℕ} (G : Positive x.H μ n) (a : Cell)
    (hfirst : floor n ≤ a.scaleIndex) (hband : a.band.Nonempty) (side : Bool)
    (i : Allowed (digits a.scaleIndex)) :
    ∀ᵐ e ∂ν,
      (ordered x μ G {a.mate with parity := false} rfl hfirst hband).read side (basis _ i) e =
        mate ((ordered x μ G {a with parity := false} rfl hfirst hband).read side (basis _ i) e) := by
  rcases a with ⟨j, s, p, k⟩
  cases s
  · filter_upwards [axes_read_mate x μ (G j k hfirst hband) side i] with e he
    exact (x.θ.boundary.symmetry.involutive _).symm.trans (congrArg mate he).symm
  · exact axes_read_mate x μ (G j k hfirst hband) side i

end QG.Scalar.Binding.OccupiedMateAxes
