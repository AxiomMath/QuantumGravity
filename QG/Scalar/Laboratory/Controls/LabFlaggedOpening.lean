import QG.Scalar.Laboratory.Controls.LabOpeningSupply
import QG.Scalar.Laboratory.Controls.LabOpeningAngleOperators
import QG.Scalar.Laboratory.Controls.LabPressedWriter

/-! The physical opening retains both outcome flags and uses the
original parity writer on every occupation column. -/

noncomputable section

open ContinuousLinearMap Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Witness Recognition

variable {H K : Hilbert}

private theorem labOpening_flag_inner (f g : Flag) :
    ⟪(ket f : (Register Flag).E),ket g⟫_ℂ = if f = g then 1 else 0 := by
  exact orthonormal_iff_ite.mp (EuclideanSpace.basisFun Flag ℂ).orthonormal f g

private def labOpening_enterMap (J : Split H (Register Flag) K)
    (P Q : Op H) (V : ScalarModel.Lab.Letter → Iso H H) (l : ScalarModel.Lab.Letter) : Between H K :=
  (pairWith J (ket none)).comp ((V l).toContinuousLinearMap.comp P) +
    (pairWith J (ket (some l))).comp Q

private theorem labOpening_enterMap_apply (J : Split H (Register Flag) K)
    (P Q : Op H) (V : ScalarModel.Lab.Letter → Iso H H) (l : ScalarModel.Lab.Letter) (v : H.E) :
    labOpening_enterMap J P Q V l v =
      J.pair (V l (P v)) (ket none) + J.pair (Q v) (ket (some l)) := rfl

private theorem labOpening_enterMap_inner (J : Split H (Register Flag) K)
    (P Q : Op H) (V : ScalarModel.Lab.Letter → Iso H H) (l k : ScalarModel.Lab.Letter) (u v : H.E) :
    ⟪labOpening_enterMap J P Q V l u, labOpening_enterMap J P Q V k v⟫_ℂ =
      ⟪V l (P u), V k (P v)⟫_ℂ + if l = k then ⟪Q u, Q v⟫_ℂ else 0 := by
  simp only [labOpening_enterMap_apply, inner_add_left, inner_add_right, J.inner]
  rw [labOpening_flag_inner none none, labOpening_flag_inner none (some k),
    labOpening_flag_inner (some l) none, labOpening_flag_inner (some l) (some k)]
  by_cases e : l = k <;> simp [e]

private def labOpening_enter (J : Split H (Register Flag) K)
    (P Q : Op H) (V : ScalarModel.Lab.Letter → Iso H H)
    (h : P.adjoint * P + Q.adjoint * Q = 1) (l : ScalarModel.Lab.Letter) : Iso H K :=
  ⟨(labOpening_enterMap J P Q V l).toLinearMap, fun v => by
    change ‖labOpening_enterMap J P Q V l v‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v,
      labOpening_enterMap_inner, ite_eq_left rfl, (V l).inner_map_map]
    rw [← P.adjoint_inner_right v (P v), ← Q.adjoint_inner_right v (Q v), ← inner_add_right]
    change (⟪v, (P.adjoint * P + Q.adjoint * Q) v⟫_ℂ).re = _
    rw [h, one_apply_eq_self]
    rfl⟩

private theorem labOpening_enter_orthogonal (J : Split H (Register Flag) K)
    (P Q : Op H) (V : ScalarModel.Lab.Letter → Iso H H) (h : P.adjoint * P + Q.adjoint * Q = 1)
    (hV : ∀ l k, l ≠ k → ∀ u v, ⟪V l u, V k v⟫_ℂ = 0)
    (l k : ScalarModel.Lab.Letter) (hlk : l ≠ k) (u v : H.E) :
    ⟪labOpening_enter J P Q V h l u, labOpening_enter J P Q V h k v⟫_ℂ = 0 := by
  change ⟪labOpening_enterMap J P Q V l u, labOpening_enterMap J P Q V k v⟫_ℂ = 0
  rw [labOpening_enterMap_inner, hV l k hlk, ite_eq_right hlk, add_zero]

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι}

/-- Install the exact native flagged opening on the original stock,
using the native operators and their full-algebra locality. -/
def labFlaggedOpening (J : Split x.H (Register Flag) K)
    (I : Rails ι) (hI : live I) (pilots : Set ι)
    (hSpare : Disjoint pilots (range (Function.uncurry I))) (σ : State x.H)
    (P Q : Op x.H) (hP : P ∈ A.axes pilots) (hQ : Q ∈ A.axes pilots)
    (h : P.adjoint * P + Q.adjoint * Q = 1) : Opening A where
  joint := K
  split := J
  supply := labSupply_of_orthogonal
    (labOpening_enter J P Q (labPressedWriter A.toColumns I hI) h)
    (labOpening_enter_orthogonal J P Q (labPressedWriter A.toColumns I hI) h
      (labPressedWriter_orthogonal A.toColumns I hI)) σ
  input := I
  distinct := hI
  pilots := pilots
  spare := hSpare
  accept := P
  reject := Q
  control := ⟨hP, hQ, h⟩
  write := labPressedWriter A.toColumns I hI
  double := labPressedWriter_apply A.toColumns I hI
  branches := labOpening_enterMap_apply J P Q (labPressedWriter A.toColumns I hI)

end QG.Scalar.Laboratory
