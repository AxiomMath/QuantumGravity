import QG.Scalar.Laboratory.Paths.PathTensorSwap
import QG.Scalar.Integration.Operations.Admission
import QG.Recognition.Actions

/-! Join the two acted-on factors, retaining the field spectator. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Witness Records Recognition

variable {M S H K Y : Hilbert} (F : Split M S H) (J : Split H M Y) (D : Split M M K)

private theorem pathRebracket_exists :
    ∃ B : Split K S Y, ∀ a s b, B.pair (D.pair a b) s = J.pair (F.pair a s) b := by
  obtain ⟨Z,⟨A⟩⟩ := hasSplit K S
  let f := fun z : M.E × S.E × M.E => J.pair (F.pair z.1 z.2.1) z.2.2
  let g := fun z : M.E × S.E × M.E => A.pair (D.pair z.1 z.2.2) z.2.1
  have hf : Total f := pathTripleTotal F J
  have hg : Total g := by
    apply (totalSpan _).mpr
    apply ((totalSpan _).mp (pathTripleTotal D A)).mono
    apply Submodule.span_mono
    rintro _ ⟨⟨a,b,s⟩,rfl⟩
    exact ⟨(a,s,b),rfl⟩
  obtain ⟨U, hU⟩ := totalEquiv hf hg (by
    ext x y
    simp only [f, g, Matrix.gram_apply, F.inner, J.inner, D.inner, A.inner]
    ring)
  exact ⟨transportSplit A U, fun a s b => U.symm_apply_eq.mpr (hU (a,s,b)).symm⟩

/-- The tensor presentation keeping the spectator outside the two rotated legs. -/
def pathRebracket : Split K S Y := (pathRebracket_exists F J D).choose

theorem pathRebracket_pair (a : M.E) (s : S.E) (b : M.E) :
    (pathRebracket F J D).pair (D.pair a b) s = J.pair (F.pair a s) b :=
  (pathRebracket_exists F J D).choose_spec a s b

theorem pathRebracket_product (A B : Op M) (C : Op S) :
    (pathRebracket F J D).left.pull (D.left.pull A * D.right.pull B) *
      (pathRebracket F J D).right.pull C =
    J.left.pull (F.left.pull A * F.right.pull C) * J.right.pull B := by
  apply onTotal (pathTripleTotal F J)
  rintro ⟨a,s,b⟩
  let K' := pathRebracket F J D
  change (K'.left.pull (D.left.pull A * D.right.pull B) * K'.right.pull C) (J.pair (F.pair a s) b) =
    (J.left.pull (F.left.pull A * F.right.pull C) * J.right.pull B) (J.pair (F.pair a s) b)
  have hp : J.pair (F.pair a s) b = K'.pair (D.pair a b) s :=
    (pathRebracket_pair F J D a s b).symm
  calc
    _ = K'.pair (D.pair (A a) (B b)) (C s) := by
      rw [hp, mul_apply_eq_comp, K'.second, K'.first, mul_apply_eq_comp, D.second, D.first]
    _ = J.pair (F.pair (A a) (C s)) (B b) := pathRebracket_pair F J D _ _ _
    _ = _ := by rw [mul_apply_eq_comp, J.second, J.first, mul_apply_eq_comp, F.second, F.first]

section Lift

variable (B : Split K S Y)

/-- Extend a rotation of the two acted-on factors by identity on the spectator. -/
def pathLiftRotation (U : Unitary K K) : Unitary Y Y :=
  QG.Scalar.Integration.splitUnitary B U (LinearIsometryEquiv.refl ℂ S.E)

theorem pathLiftRotation_pair (U : Unitary K K) (k : K.E) (s : S.E) :
    pathLiftRotation B U (B.pair k s) = B.pair (U k) s :=
  QG.Scalar.Integration.splitUnitary_pair B U _ k s

theorem pathLiftRotation_one :
    pathLiftRotation B (LinearIsometryEquiv.refl ℂ K.E) = LinearIsometryEquiv.refl ℂ Y.E := by
  apply unitaryOnTotal (pairTotal B)
  rintro ⟨k,s⟩
  exact pathLiftRotation_pair B _ k s

theorem pathLiftRotation_pull (U : Unitary K K) (A : Op K) (C : Op S) :
    pullOp (pathLiftRotation B U) (B.left.pull A * B.right.pull C) =
      B.left.pull (pullOp U A) * B.right.pull C := by
  apply onTotal (pairTotal B)
  rintro ⟨k,s⟩
  let V := pathLiftRotation B U
  change V.symm ((B.left.pull A * B.right.pull C) (V (B.pair k s))) =
    (B.left.pull (pullOp U A) * B.right.pull C) (B.pair k s)
  simp only [V, pathLiftRotation_pair, mul_apply_eq_comp, B.second, B.first]
  change V.symm (B.pair (A (U k)) (C s)) = B.pair (U.symm (A (U k))) (C s)
  apply V.symm_apply_eq.mpr
  rw [pathLiftRotation_pair, U.apply_symm_apply]

theorem pathLiftRotation_continuous {T : Type*} [TopologicalSpace T] (U : T → Unitary K K)
    (hU : ∀ k, Continuous (fun t => U t k)) (v : Y.E) :
    Continuous (fun t => pathLiftRotation B (U t) v) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply strongOnTotal (pairTotal B) (fun t => pathLiftRotation B (U t)) (pathLiftRotation B (U t))
    _ v
  rintro ⟨k,s⟩
  simp only [pathLiftRotation_pair]
  exact ((pairWith B s).continuous.comp (hU k)).continuousAt

end Lift
end QG.Scalar.Laboratory
