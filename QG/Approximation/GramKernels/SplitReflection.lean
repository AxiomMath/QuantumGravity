import QG.Approximation.GramKernels.KetCoordinates

/-! The species decomposition of the actual shaped frames is diagonal on every occupation. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Boson


variable {H : Hilbert} {h : ℝ} {g s n : ℕ} {A : Snapshot H} {G : FormPair}
    {x y u v : H.E} {a b z : Label}

def flipSlice (u : Slice) : Slice := (u.1,-u.2)

def SplitReflection (B : Resolution g s) : Prop :=
  ∀ z i, B.project (flipSlice z) i = if i.val < g then B.project z i else -B.project z i

theorem flip_tensor (f : TT) (z : Slice) : flat (tensorSlot f) (flipSlice z) = flat (tensorSlot f) z := by
  change flat (f,0) _ = flat (f,0) _
  simp [flat,flipSlice]

theorem flip_scalar (f : Test) (z : Slice) : flat (scalarSlot f) (flipSlice z) = -flat (scalarSlot f) z := by
  change flat (0,f) _ = -flat (0,f) _
  simp [flat,flipSlice,MeasureTheory.integral_neg]

theorem split_reflection (m : Modes) (hp : SplitOrtho m) :
    SplitReflection (splitResolution m hp g s) := by
  intro z i
  change flat (splitFrame m g s i) _ = if i.val < g then flat (splitFrame m g s i) z
    else -flat (splitFrame m g s i) z
  cases i using Fin.addCases with
  | left i => simp [splitFrame,flip_tensor,i.isLt]
  | right i => simp [splitFrame,flip_scalar]

theorem WeightedAxes.reflects (P : WeightedAxes) (a : Site) : SplitReflection (P.basis a) :=
  split_reflection _ (P.direction.action.split P.modes P.split (siteParameters a))

variable {B : Resolution g s}

theorem SplitReflection.norm_sq (hB : SplitReflection B) (u : Slice) :
    ‖B.project (flipSlice u)‖^2 = ‖B.project u‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hB]
  split <;> simp

theorem SplitReflection.diag (hB : SplitReflection B) (z : Label) :
    siteForm h B (scalarLabel z) (scalarLabel z) = siteForm h B z z := by
  rw [siteForm,qForm_diag,qForm_diag]
  change -(temp h : ℂ) * ↑(‖B.project (flipSlice z.1)‖^2 + ‖B.project (flipSlice z.2)‖^2) = _
  rw [hB.norm_sq,hB.norm_sq]
  rfl

theorem SplitReflection.wave (hB : SplitReflection B) (z : Label) (i : Fin (g+s)) :
    waveSlot B (scalarLabel z) i = scalarSigns g s i * waveSlot B z i := by
  change (B.project (flipSlice z.1) i:ℂ) + Complex.I * ↑(B.project (flipSlice z.2) i) = _
  rw [hB,hB,scalarSigns,waveSlot]
  split <;> simp [add_comm]

end QG.Approximation
