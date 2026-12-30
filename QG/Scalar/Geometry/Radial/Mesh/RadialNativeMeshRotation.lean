import QG.Scalar.Geometry.Radial.Mesh.RadialMeshPhysicalMode
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshStageInstallPhysical
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularRotation

/-! The scalar action of the native matrix commutes with orthogonal pullback. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate Matrix

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH Boson QG.Scalar.Barriers QG.Scalar.Microscopic
open QG.Canonical.BH.FractionSymbol

open private nativeModeProfile from QG.Scalar.Geometry.Radial.Mesh.RadialMeshPhysicalMode
open private retainedIndex from QG.Scalar.Geometry.Radial.Mesh.RadialMeshRetainedWindows
open private angularEmbedding from QG.Scalar.Geometry.Radial.Mesh.RadialMeshFinite
open private cutoff_sum from QG.Scalar.Geometry.Radial.Mesh.RadialMeshPhysicalNorm
open private amplitude_pullScalar from QG.Scalar.Geometry.Radial.Mesh.RadialMeshStageInstallPhysical

set_option maxHeartbeats 950000
set_option synthInstance.maxSize 2048

private def multiplet (m n : ℤ) (l : ℕ) (a : Fin (2 * l + 1)) : Space3 → ℂ :=
  nativeModeProfile m (n, ⟨l, a⟩)

private theorem multiplet_rotation (m n : ℤ) (l : ℕ)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) (a : Fin (2 * l + 1)) (k : Space3) :
    multiplet m n l a (U k) =
      ∑ b, (partnerAngularRotation modes l U a b : ℂ) * multiplet m n l b k := by
  simp only [multiplet, nativeModeProfile, U.norm_map, ← U.map_smul,
    partnerAngularRotation_read modes l U, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem multiplet_kernel_rotation (m n : ℤ) (l : ℕ)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) (p k : Space3) :
    (∑ a, conj (multiplet m n l a (U p)) * multiplet m n l a (U k)) =
      ∑ a, conj (multiplet m n l a p) * multiplet m n l a k := by
  let R := partnerAngularRotation modes l U
  let f := multiplet m n l
  have hOrth (b c : Fin (2 * l + 1)) :
      (∑ a, (R a b : ℂ) * (R a c : ℂ)) = if b = c then 1 else 0 := by
    have hr := congrFun (congrFun (partnerAngularRotation_transpose_mul modes l U) b) c
    have hc := congrArg (fun r : ℝ => (r : ℂ)) hr
    by_cases h : b = c <;>
      simpa [R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, h] using hc
  calc
    (∑ a, conj (f a (U p)) * f a (U k)) =
        ∑ a, ∑ b, ∑ c, ((R a b : ℂ) * (R a c : ℂ)) * (conj (f b p) * f c k) := by
      simp_rw [f, multiplet_rotation m n l U, map_sum, map_mul, Complex.conj_ofReal,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ b, ∑ c, (if b = c then 1 else 0) * (conj (f b p) * f c k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hOrth]
    _ = ∑ a, conj (f a p) * f a k := by simp

private theorem multiplet_project_rotation (m n : ℤ) (l : ℕ)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) {g : Space3 → ℂ} (hg : MemLp g 2 volume)
    (hf : ∀ a, MemLp (multiplet m n l a) 2 volume) (k : Space3) :
    (∑ a, (∫ p, conj (multiplet m n l a p) * g (U p)) * multiplet m n l a k) =
      ∑ a, (∫ p, conj (multiplet m n l a p) * g p) * multiplet m n l a (U k) := by
  let f := multiplet m n l
  have hIntegral (V : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) :
      (∑ a, (∫ p, conj (f a p) * g (V p)) * f a x) =
        ∫ p, (∑ a, conj (f a p) * f a x) * g (V p) := by
    simp only [← integral_mul_const]
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      exact .of_forall fun p => by
        dsimp only
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
    · intro a _
      exact ((hf a).star.integrable_mul (hg.comp_measurePreserving V.measurePreserving)).mul_const _
  change (∑ a, (∫ p, conj (f a p) * g (U p)) * f a k) = _
  rw [hIntegral U k, show (∑ a, (∫ p, conj (f a p) * g p) * f a (U k)) =
      ∫ p, (∑ a, conj (f a p) * f a (U k)) * g p from
      hIntegral (LinearIsometryEquiv.refl ℝ Space3) (U k)]
  rw [← U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
    (fun p => (∑ a, conj (f a p) * f a (U k)) * g p)]
  apply integral_congr_ae
  exact .of_forall fun p => by
    change (∑ a, conj (f a p) * f a k) * g (U p) =
      (∑ a, conj (f a (U p)) * f a (U k)) * g (U p)
    rw [multiplet_kernel_rotation]

private theorem mode_pair_scalar {s : Schedule} {j : ℕ}
    (q : Fin (nativeRadialMeshWindows s j).count × (nativeRadialMeshWindows s j).Cutoff) (z : Amp) :
    pairAmp ((nativeRadialMeshWindows s j).mode q) z =
      ∫ p, conj ((nativeRadialMeshWindows s j).mode q p sc) * z p sc := by
  apply integral_congr_ae
  exact .of_forall fun p => by
    apply Finset.sum_eq_single sc
    · intro a _ ha
      simp [RadialMeshWindows.mode, radialMeshWindowMode, ha]
    · simp

private theorem native_scalar_project_multiplets (s : Schedule) (j : ℕ) {z : Amp}
    (hz : Amplitude z) (k : Space3) :
    let W := nativeRadialMeshWindows s j
    let N := ⌈s.band j ^ (32 : ℕ)⌉₊
    nativeRadialPhysicalProject s j z k sc =
      ∑ i : Fin W.count, ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ l : Fin (N + 1), ∑ a : Fin (2 * l.val + 1),
          let f := multiplet (retainedIndex s j i).val n l.val a
          (∫ p, conj (f p) * z p sc) * f k := by
  let W := nativeRadialMeshWindows s j
  let N := ⌈s.band j ^ (32 : ℕ)⌉₊
  let C := nativeRadialMeshSpeciesCoordinates s j
  change meshProject C.modes (radialMeshGram C.coordinate) z k sc = _
  rw [radialMeshCoordinate_project_eq_rankOne C hz]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, nativeRadialMeshTTMode_scalar, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mode_pair_scalar, nativeRadialMeshWindowMode_scalar_formula]
  let F (q : RadialMeshIndex) : ℂ :=
    let f := nativeModeProfile (retainedIndex s j i).val q
    (∫ p, conj (f p) * z p sc) * f k
  change (∑ q : W.Cutoff, F q.val) =
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ l : Fin (N + 1),
      ∑ a : Fin (2 * l.val + 1), F (n, ⟨l.val, a⟩)
  rw [cutoff_sum W F, radialMeshCutoff, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_map, Fintype.sum_sigma]
  rfl

/-- Pointwise scalar covariance of the exact native scalar and Cartesian TT matrix
under every orthogonal spatial map on the physical Fourier Lebesgue L² domain. -/
theorem nativeRadialPhysicalProject_pullScalar (s : Schedule) (j : ℕ)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) {z : Amp} (hz : Amplitude z) :
    scalar (nativeRadialPhysicalProject s j (pullScalar U z)) =
      pullScalar U (nativeRadialPhysicalProject s j z) := by
  funext k a
  rcases a with a | ⟨⟩
  · rfl
  change nativeRadialPhysicalProject s j (pullScalar U z) k sc =
    nativeRadialPhysicalProject s j z (U k) sc
  rw [native_scalar_project_multiplets s j (amplitude_pullScalar U hz),
    native_scalar_project_multiplets s j hz]
  dsimp only
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n hn =>
    Finset.sum_congr rfl fun l _ => ?_
  apply multiplet_project_rotation _ n l.val U (hz.1 sc) _ k
  intro a
  have hn' := Finset.mem_Icc.mp hn
  let q : (nativeRadialMeshWindows s j).Cutoff :=
    ⟨(n, ⟨l.val, a⟩), by
      rw [radialMesh_mem_cutoff, logAngularOrder, max_le_iff]
      exact ⟨by dsimp; omega, by dsimp; omega⟩⟩
  simpa only [nativeRadialMeshWindowMode_scalar_formula, multiplet, q] using
    (nativeRadialMeshWindowMode_amplitude (i, q)).1 sc

end QG.Scalar.Geometry
