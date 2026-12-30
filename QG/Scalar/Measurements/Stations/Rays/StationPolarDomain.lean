import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureStandardSum
import QG.Scalar.Measurements.Stations.Rays.StationPolarDifference

/-! The common real part of the two projection ranges fills the directions missed by the
complex span of the test submodule. -/

noncomputable section

open scoped ClosedSubmodule InnerProductSpace
open QG.Scalar.Laboratory.Enlargement

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem complexDomain_eq_span {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (H : Submodule ℝ E) :
    complexDomain H = (Submodule.span ℂ (H : Set E) : Set E) := by
  ext z
  constructor
  · rintro ⟨f, hf, g, hg, rfl⟩
    exact (Submodule.span ℂ (H : Set E)).add_mem (Submodule.subset_span hf)
      ((Submodule.span ℂ (H : Set E)).smul_mem Complex.I (Submodule.subset_span hg))
  · intro hz
    change z ∈ Submodule.span ℂ (H : Set E) at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      exact ⟨x, hx, 0, H.zero_mem, by rw [smul_zero, add_zero]⟩
    | zero =>
      exact ⟨0, H.zero_mem, 0, H.zero_mem, by rw [smul_zero, add_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, hf, g, hg, rfl⟩ := hx
      obtain ⟨f', hf', g', hg', rfl⟩ := hy
      refine ⟨f + f', H.add_mem hf hf', g + g', H.add_mem hg hg', ?_⟩
      rw [smul_add]
      abel
    | smul c x _ hx =>
      obtain ⟨f, hf, g, hg, rfl⟩ := hx
      refine ⟨c.re • f - c.im • g, H.sub_mem (H.smul_mem _ hf) (H.smul_mem _ hg),
        c.re • g + c.im • f, H.add_mem (H.smul_mem _ hg) (H.smul_mem _ hf), ?_⟩
      have hSplit (w : E) : c • w = c.re • w + c.im • (Complex.I • w) := by
        conv_lhs => rw [← Complex.re_add_im c]
        simp only [add_smul, mul_smul]
        exact congrArg₂ (· + ·)
          (RCLike.real_smul_eq_coe_smul (K := ℂ) c.re w).symm
          (RCLike.real_smul_eq_coe_smul (K := ℂ) c.im (Complex.I • w)).symm
      have hSquare : Complex.I • (Complex.I • g) = -g := by
        rw [smul_smul, Complex.I_mul_I, neg_one_smul]
      rw [hSplit]
      simp only [smul_add, hSquare, smul_neg, smul_comm Complex.I c.re g,
        smul_comm Complex.I c.im f]
      abel

/-- If the complex orthogonal complement of `D` is killed by the projection difference,
adjoining the common real projection range gives a dense complex domain. -/
theorem stationPolarDomain {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (K : ClosedSubmodule ℝ E) (S : E →L[ℂ] E)
    (hs : ∀ x, S x = K.toSubmodule.starProjection x - K.symplComp.toSubmodule.starProjection x)
    (D : Submodule ℝ E) (hD : ∀ x : E, (∀ y ∈ D, ⟪y, x⟫_ℂ = 0) → S x = 0) :
    Dense (complexDomain (D ⊔ (K.toSubmodule ⊓ K.symplComp.toSubmodule))) := by
  let P := K.toSubmodule.starProjection
  let Q := K.symplComp.toSubmodule.starProjection
  let C := K.toSubmodule ⊓ K.symplComp.toSubmodule
  let F := D ⊔ C
  let V := Submodule.span ℂ (F : Set E)
  obtain ⟨-, -, -, -, hPI, -, -, -, -, -⟩ := stationPolarDifference K
  change ∀ x, P (Complex.I • x) = Complex.I • (x - Q x) at hPI
  have hProjectionEq (x : E) (hx : S x = 0) : P x = Q x :=
    sub_eq_zero.mp ((hs x).symm.trans hx)
  have hCentral (x : E) (hx : S x = 0) : P x ∈ C :=
    ⟨K.toSubmodule.starProjection_apply_mem x,
      (hProjectionEq x hx).symm ▸ K.symplComp.toSubmodule.starProjection_apply_mem x⟩
  change Dense (complexDomain F)
  rw [complexDomain_eq_span]
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  change V.topologicalClosure = ⊤
  have hOrthogonal : Vᗮ = ⊥ := by
    refine le_antisymm (fun z hz => ?_) bot_le
    have hInner := (V.mem_orthogonal z).mp hz
    have hzS : S z = 0 := hD z fun y hy =>
      hInner y (Submodule.subset_span (Submodule.mem_sup_left hy : y ∈ F))
    have hzIS : S (Complex.I • z) = 0 := by rw [map_smul, hzS, smul_zero]
    have hRep : P z + Complex.I • (-P (Complex.I • z)) = z := by
      rw [smul_neg, hPI, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg,
        hProjectionEq z hzS, add_sub_cancel]
    have hzDomain : z ∈ complexDomain F :=
      ⟨P z, Submodule.mem_sup_right (hCentral z hzS), -P (Complex.I • z),
        Submodule.mem_sup_right (C.neg_mem (hCentral (Complex.I • z) hzIS)), hRep⟩
    rw [complexDomain_eq_span] at hzDomain
    exact (Submodule.mem_bot ℂ).mpr ((inner_self_eq_zero (𝕜 := ℂ)).mp (hInner z hzDomain))
  rw [← V.orthogonal_orthogonal_eq_closure, hOrthogonal, Submodule.bot_orthogonal_eq_top]

end QG.Scalar.Measurements.Stations
