import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalMountedLegActions
import QG.Scalar.Integration.Shapes.RegisteredShapePrecutAction

/-! The complementary old coefficients depend only on the labelled
section tests. The pullback acts on the same label and recoil measures. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open Canonical.BH.IdleLaw (Feed Opening)
open QG.Scalar.Microscopic.PhysicalMountedLegActions (oldLeg)
open Witness (pairWith)
open private recoilTurn recoilTurn_preserving from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenOpticalActions

set_option autoImplicit false
set_option maxHeartbeats 450000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    {B : Canonical.BH.System w f J F} {s : IdleLaw.Setting} {P : Opening B s}
    {b : Radius} {p : Body.Calibration b} (G : Feed p P)
    (U : Unitary x.H x.H) (D : Unitary (Dits P.orient) (Dits P.orient))
    (R : Space3 ≃ₗᵢ[ℝ] Space3)

private theorem paired_inner {μ : Measure Front.Fine} {σ : Front.Fine → Front.Fine}
    (hσ : MeasurePreserving σ μ μ) (hi : Function.Involutive σ)
    (u v u' v' : Lp x.H.E 2 μ)
    (hu : ∀ᵐ t ∂μ, u (σ t) = U (u' t)) (hv : ∀ᵐ t ∂μ, v (σ t) = U (v' t)) :
    ⟪u, v⟫_ℂ = ⟪u', v'⟫_ℂ := by
  let e : Front.Fine ≃ᵐ Front.Fine :=
    ⟨⟨σ, σ, hi, hi⟩, hσ.measurable, hσ.measurable⟩
  rw [L2.inner_def, L2.inner_def,
    ← hσ.integral_comp e.measurableEmbedding (fun l => ⟪u l, v l⟫_ℂ)]
  apply integral_congr_ae
  filter_upwards [hu, hv] with t h₁ h₂
  rw [h₁, h₂, U.inner_map_map]

/-- The old leg transforms in the conjugate orientation basis. It
suffices to test the labelled read on the actual old subspace and
on the incident column, without controlling any completion of the basis. -/
theorem oldLeg_of_labelled {μ : Measure Front.Fine} {σ : Front.Fine → Front.Fine}
    (hσ : MeasurePreserving σ μ μ) (hi : Function.Involutive σ)
    (read : x.H.E →ₗᵢ[ℂ] Lp x.H.E 2 μ)
    (sections : ∀ y z, ∀ᵐ t ∂μ,
      read (G.divide.pair (G.sections.pre (D y)) (U z)) (σ t) =
        U (read (G.divide.pair (G.sections.pre y) z) t))
    (fibre : Commute G.precut.fibre (unitaryOp U))
    (free : ∀ t z, x.F.free t (U z) = U (x.F.free t z))
    (v : x.H.E)
    (incident : ∀ᵐ q : Four ∂volume, ∀ᵐ t ∂μ, read (G.whole (U v) q) (σ t) =
      U (read (G.whole v (recoilTurn R q)) t)) :
    ∀ᵐ q : Four ∂volume, ∀ j, oldLeg G (U v) q j =
      ∑ i, conj ⟪ket i, D.symm (ket j)⟫_ℂ • U (oldLeg G v (recoilTurn R q) i) := by
  obtain ⟨S, hCount, hDense⟩ := TopologicalSpace.exists_countable_dense x.H.E
  let : Countable S := hCount.to_subtype
  apply ae_all_iff.mpr
  intro j
  let y := D.symm (ket j)
  let α (i : Fin P.orient) := ⟪ket i, y⟫_ℂ
  have expansion (z : x.H.E) :
      G.divide.pair (G.sections.pre y) z =
        ∑ i, α i • G.divide.pair (G.sections.pre (ket i)) z := by
    have hy : (∑ i, α i • ket i) = y :=
      (EuclideanSpace.basisFun (Fin P.orient) ℂ).sum_repr' y
    change pairWith G.divide z (G.sections.pre y) = _
    conv_lhs => rw [← hy, map_sum, map_sum]
    simp only [map_smul]
    rfl
  have hold : ∀ᵐ q : Four ∂volume, G.old j (U v) q =
      ∑ i, conj (α i) • U (G.old i v (recoilTurn R q)) := by
    filter_upwards [incident, ae_all_iff.mpr (fun z : S => G.complementary j (U v) z),
      (recoilTurn_preserving R).quasiMeasurePreserving.ae
        (ae_all_iff.mpr fun i => ae_all_iff.mpr fun z : S => G.complementary i v (U.symm z))]
      with q hq hLeft hRight
    apply hDense.eq_of_inner_right ℂ
    intro z hz
    have he := paired_inner U hσ hi _ _ _ _ (sections y (U.symm z)) hq
    rw [read.inner_map_map, read.inner_map_map, U.apply_symm_apply,
      show D y = ket j from D.apply_symm_apply _, expansion, sum_inner] at he
    rw [hLeft ⟨z,hz⟩, he, inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_left, inner_smul_right, ← hRight i ⟨z,hz⟩]
    exact congrArg (conj (α i) * ·) (by
      simpa only [U.apply_symm_apply] using (U.inner_map_map (U.symm z) (G.old i v (recoilTurn R q))).symm)
  have cut := precut_mixed G.precut (unitaryOp U) R fibre (fun i => conj (α i))
    (fun i => G.old i v) (G.old j (U v)) hold
  filter_upwards [cut] with q hq
  simp only [oldLeg, Canonical.BH.OldSource.fly, hq, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (conj (α i) • ·) (free _ _)

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
