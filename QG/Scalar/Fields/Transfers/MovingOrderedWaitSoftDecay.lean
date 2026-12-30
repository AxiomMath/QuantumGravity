import QG.Scalar.Fields.Transfers.MovingOrderedWaitSoft
import QG.Canonical.CellFrame
import Mathlib.Algebra.Polynomial.Inductions

/-! Strong two-ended free decay of the full biased slack word. -/

noncomputable section

open Filter
open scoped Topology Polynomial

namespace QG.Scalar.Fields

open ScalarModel Recognition Canonical.CellFrame

variable {c : Constants} {x : Realized c}

private def WaitDiagonal (x : Realized c) (A : Op x.H) : Prop :=
  ∀ t : ℝ, Commute A (x.F.free t : Op x.H)

private def WaitFreeComparison (x : Realized c) (A B : Op x.H) : Prop :=
  WaitDiagonal x B ∧ decaysOnFree x (A-B)

namespace WaitFreeComparison

private theorem same {A : Op x.H} (hA : WaitDiagonal x A) :
    WaitFreeComparison x A A := by
  refine ⟨hA,?_⟩
  intro out v
  simpa only [sub_self,zero_apply] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : x.H.E)) _ (𝓝 0))

private theorem zero {A : Op x.H} (hA : decaysOnFree x A) : WaitFreeComparison x A 0 :=
  ⟨fun _ => Commute.zero_left _,by simpa only [sub_zero] using hA⟩

private theorem add {A B C D : Op x.H}
    (h : WaitFreeComparison x A B) (k : WaitFreeComparison x C D) :
    WaitFreeComparison x (A+C) (B+D) := by
  refine ⟨fun t => (h.1 t).add_left (k.1 t),?_⟩
  intro out v
  have hs : A+C-(B+D) = (A-B)+(C-D) := by abel
  rw [hs]
  simpa only [add_apply,add_zero] using (h.2 out v).add (k.2 out v)

private theorem sub {A B C D : Op x.H}
    (h : WaitFreeComparison x A B) (k : WaitFreeComparison x C D) :
    WaitFreeComparison x (A-C) (B-D) := by
  refine ⟨fun t => (h.1 t).sub_left (k.1 t),?_⟩
  intro out v
  have hs : A-C-(B-D) = (A-B)-(C-D) := by abel
  rw [hs]
  simpa only [sub_apply,sub_zero] using (h.2 out v).sub (k.2 out v)

private theorem mul {A B C D : Op x.H}
    (h : WaitFreeComparison x A B) (k : WaitFreeComparison x C D) :
    WaitFreeComparison x (A*C) (B*D) := by
  refine ⟨fun t => (h.1 t).mul_left (k.1 t),?_⟩
  intro out v
  have hs : A*C-B*D = A*(C-D)+(A-B)*D := by noncomm_ring
  have hA := (A.continuous.tendsto 0).comp (k.2 out v)
  rw [map_zero] at hA
  have hD (t : ℝ) : x.F.free t (D v) = D (x.F.free t v) :=
    DFunLike.congr_fun (k.1 t).eq.symm v
  rw [hs]
  simpa only [add_apply,mul_apply_eq_comp,Function.comp_apply,
    hD,add_zero] using hA.add (h.2 out (D v))

private theorem smul (r : ℝ) {A B : Op x.H} (h : WaitFreeComparison x A B) :
    WaitFreeComparison x (r • A) (r • B) := by
  refine ⟨fun t => (h.1 t).smul_left r,?_⟩
  intro out v
  rw [← smul_sub]
  simpa only [smul_apply,smul_zero] using
    tendsto_const_nhds.smul (h.2 out v) (c := r)

private theorem pow {A B : Op x.H} (h : WaitFreeComparison x A B) (n : ℕ) :
    WaitFreeComparison x (A^n) (B^n) := by
  induction n with
  | zero => simpa only [pow_zero] using same (x := x) (A := 1) fun _ => Commute.one_left _
  | succ n ih => simpa only [pow_succ] using ih.mul h

private theorem polynomial {A B : Op x.H} (h : WaitFreeComparison x A B) (p : ℝ[X]) :
    WaitFreeComparison x (Polynomial.aeval A p) (Polynomial.aeval B p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | monomial n r =>
    simpa only [Polynomial.aeval_monomial, Algebra.smul_def] using (h.pow n).smul r

end WaitFreeComparison

/-- The interacting part of the ordered slack gate decays at each free
end even though the value of its polynomial at zero can be nonzero.
The free comparison retains the same length correction and all
diagonal factors. -/
private theorem movingOrderedWait_slackGate_free_comparison (p : ℝ[X]) (M C J K U : Op x.H)
    (hM : decaysOnFree x M)
    (hC : ∀ t : ℝ, Commute C (x.F.free t : Op x.H))
    (hJ : ∀ t : ℝ, Commute J (x.F.free t : Op x.H))
    (hK : ∀ t : ℝ, Commute K (x.F.free t : Op x.H))
    (hU : ∀ t : ℝ, Commute U (x.F.free t : Op x.H)) :
    WaitFreeComparison x
      (movingOrderedWait_slackGate p (movingOrderedWait_slack M C) J K U)
      (movingOrderedWait_slackGate p C J K U) := by
  let j := WaitFreeComparison.same hJ
  let k := WaitFreeComparison.same hK
  let u := WaitFreeComparison.same hU
  have hP : WaitFreeComparison x (Polynomial.aeval (M+C) p) (Polynomial.aeval C p) := by
    simpa only [zero_add] using
      ((WaitFreeComparison.zero hM).add (WaitFreeComparison.same hC)).polynomial p
  exact (j.pow 2).add ((((k.mul u).mul hP).mul u).mul k)

/-- Both ordered energy insertions and the biased mass term may each
have their own compact relative kernel. Free decay of those three
inputs suffices for the exact ordered soft copy, including the
noncommuting slack polynomial. -/
theorem movingOrderedWait_softCopy_decays (p : ℝ[X]) (bias gamma beta : ℝ)
    (M C J K U A E₀ Eν : Op x.H) (hM : decaysOnFree x M)
    (hE₀ : decaysOnFree x E₀) (hEν : decaysOnFree x Eν)
    (hC : ∀ t : ℝ, Commute C (x.F.free t : Op x.H))
    (hJ : ∀ t : ℝ, Commute J (x.F.free t : Op x.H))
    (hK : ∀ t : ℝ, Commute K (x.F.free t : Op x.H))
    (hU : ∀ t : ℝ, Commute U (x.F.free t : Op x.H))
    (hA : ∀ t : ℝ, Commute A (x.F.free t : Op x.H)) :
    decaysOnFree x (movingOrderedWait_softCopy bias gamma beta M
      (movingOrderedWait_slackGate p (movingOrderedWait_slack M C) J K U) A E₀ Eν) := by
  have w := movingOrderedWait_slackGate_free_comparison p M C J K U hM hC hJ hK hU
  have w' := (WaitFreeComparison.same (x := x) (A := 1) fun _ => Commute.one_left _).sub w
  have m := WaitFreeComparison.zero hM
  have e₀ := WaitFreeComparison.zero hE₀
  have eν := WaitFreeComparison.zero hEν
  have a := WaitFreeComparison.same hA
  have h := (m.sub (((w'.mul m).mul w').smul gamma)).add
    ((w.mul (((m.smul bias).sub (e₀.smul beta)).sub ((a.mul eν).mul a))).mul w)
  simpa only [movingOrderedWait_softCopy,mul_zero,zero_mul,smul_zero,sub_zero,add_zero]
    using h.2

/-- The signed correction respects strong free decay without any new
cutoff or restriction on inactive legs. -/
theorem movingOrderedWait_soft_decays (J first second : Op x.H)
    (hJ : ∀ t : ℝ, Commute J (x.F.free t : Op x.H))
    (hfirst : decaysOnFree x first) (hsecond : decaysOnFree x second) :
    decaysOnFree x (movingOrderedWait_soft J first second) := by
  have j := WaitFreeComparison.same hJ
  have f := WaitFreeComparison.zero hfirst
  have s := WaitFreeComparison.zero hsecond
  have h := f.add (((j.mul (f.sub s)).mul j).smul (1/7))
  simpa only [movingOrderedWait_soft,mul_zero,zero_mul,smul_zero,sub_zero,add_zero] using h.2

/-- The energy, angle and occupation gates commute with free flight, so
the exact ordered shell inherits both free ends from its four active
rows. The hard projection stays in the collision word alone. -/
theorem movingOrderedWait_shell_decays (S : MovingOrderedWaitShell x.H) (r : ℝ)
    (hSoft : decaysOnFree x S.soft) (hUpper : decaysOnFree x S.upper)
    (hMiddle : decaysOnFree x S.intermediate) (hHard : decaysOnFree x S.collision)
    (hStrong : ∀ t : ℝ, Commute S.strongGuard (x.F.free t : Op x.H))
    (hMass : ∀ t : ℝ, Commute S.massGate (x.F.free t : Op x.H))
    (hOrdinary : ∀ t : ℝ, Commute S.ordinaryWindow (x.F.free t : Op x.H))
    (hUpperGuard : ∀ t : ℝ, Commute S.upperGuard (x.F.free t : Op x.H))
    (hMiddleGuard : ∀ t : ℝ, Commute S.intermediateGuard (x.F.free t : Op x.H))
    (hAngle : ∀ t : ℝ, Commute S.intermediateAngle (x.F.free t : Op x.H))
    (hProjection : ∀ t : ℝ, Commute S.hardProjection (x.F.free t : Op x.H)) :
    decaysOnFree x (S.interaction r) := by
  have u := WaitFreeComparison.same hStrong
  have d := WaitFreeComparison.same hMass
  have f := WaitFreeComparison.same hOrdinary
  have g := WaitFreeComparison.same hUpperGuard
  have h := WaitFreeComparison.same hMiddleGuard
  have a := WaitFreeComparison.same hAngle
  have p := WaitFreeComparison.same hProjection
  have c := WaitFreeComparison.zero hHard
  have base := (WaitFreeComparison.zero hSoft).smul r
  have up := ((g.mul (WaitFreeComparison.zero hUpper)).mul g)
  have mid := ((((a.mul h).mul (WaitFreeComparison.zero hMiddle)).mul h).mul a)
  have v := ((((u.mul d).mul ((base.add up).add mid)).mul d).mul u).add
    (((p.mul f).mul c).mul (f.mul p))
  simpa only [MovingOrderedWaitShell.interaction,MovingOrderedWaitShell.ordinary,
    mul_zero,zero_mul,smul_zero,add_zero,sub_zero,mul_assoc] using v.2

end QG.Scalar.Fields
