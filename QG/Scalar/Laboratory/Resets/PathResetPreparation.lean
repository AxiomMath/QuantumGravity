import QG.Scalar.Laboratory.Paths.PathStored
import QG.Canonical.PathAccess

/-! Exact preparation and endpoint on the physical reset's common carrier. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Witness QG.Canonical
open private pathSwapVector pathSwapVector_norm pathSwapDensity_read from QG.Scalar.Laboratory.Paths.PathStored

variable {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}
  (w : Field x) (R : Reset l r c) {S Y : Hilbert}
  (F : Split pathMemory S x.H) (J : Split x.H pathMemory Y)

private theorem pathGround_norm : ‖x.o‖ = 1 := Cutoffs.vacuumNorm x.D

private theorem pathGround_read (A : Op x.H) : (Admission.ground x).read A = ev x.o A := by
  simp [Admission.ground, Density.pure, Density.read, ev, apply_ite]

private theorem pathStartVector_norm : ‖J.pair x.o (pathPacketVector R)‖ = 1 := by
  rw [pairNorm, pathGround_norm, pathPacketVector_norm, one_mul]

/-- The normalized product of the original field vacuum and the supplied fresh packet. -/
def pathResetStart : State Y :=
  Density.pure (J.pair x.o (pathPacketVector R)) (pathStartVector_norm R J)

theorem pathResetStart_read (A : Op Y) :
    (pathResetStart R J).read A = ev (J.pair x.o (pathPacketVector R)) A := by
  simp [pathResetStart, Density.pure, Density.read, ev, apply_ite]

theorem pathResetStart_reduced :
    Reduced (partialExpectation J (pathPacketState R)).pull (Admission.ground x) (pathResetStart R J) := by
  intro A
  rw [pathResetStart_read, pathGround_read]
  symm
  have h := (blankRead J (pathPacketState R) A x.o x.o).tsum_eq
  have hzero : J.pair x.o (0 : pathMemory.E) = 0 := by
    apply norm_eq_zero.mp
    rw [pairNorm, norm_zero, mul_zero]
  have he (j : ℕ) :
      ⟪J.pair x.o ((pathPacketState R).vec j), A (J.pair x.o ((pathPacketState R).vec j))⟫_ℂ =
        if j = 0 then ev (J.pair x.o (pathPacketVector R)) A else 0 := by
    by_cases hj : j = 0 <;> simp [pathPacketState, Density.pure, hj, ev, hzero]
  simp_rw [he] at h
  simpa [ev] using h.symm

theorem pathResetStart_fresh :
    Fresh J (pathPacketState R) (partialExpectation J (pathPacketState R)).pull :=
  blankFresh J _

theorem pathResetStart_swap
    (he : ∀ a b, F.left.pull (unitaryOp (pathMemoryWeyl a b)) =
      unitaryOp (displacement w R L a b)) :
    Reduced (pullOp (pathTensorSwap F J)) (pathResetStart R J)
      (pathStored_of_field_split w R F J he).blank := by
  intro A
  change (Density.pure (pathSwapVector R F J) (pathSwapVector_norm R F J)).read A = _
  rw [pathSwapDensity_read, pathResetStart_read]
  let U := pathTensorSwap F J
  let y := J.pair x.o (pathPacketVector R)
  change ⟪U y, A (U y)⟫_ℂ = ⟪y, U.symm (A (U y))⟫_ℂ
  rw [← U.inner_map_map y, LinearIsometryEquiv.apply_symm_apply]

theorem pathStored_regularMemory
    (he : ∀ a b, F.left.pull (unitaryOp (pathMemoryWeyl a b)) =
      unitaryOp (displacement w R L a b)) :
    Gate.RegularMemoryWeyl (pathStored_of_field_split w R F J he) := by
  refine ⟨pathMemoryWeyl_zero, ?_, pathMemoryWeyl_regular⟩
  intro a b u v
  change unitaryOp (pathMemoryWeyl a b) * unitaryOp (pathMemoryWeyl u v) =
    QG.phase c.hbar (c.hbar * ∑ i, (b i * u i - a i * v i)) •
      unitaryOp (pathMemoryWeyl (a+u) (b+v))
  rw [pathMemoryWeyl_mul]
  congr 1
  unfold cis QG.phase
  congr 1
  simp only [Finset.sum_sub_distrib, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr c.quantum.ne']
  ring

end QG.Scalar.Laboratory
