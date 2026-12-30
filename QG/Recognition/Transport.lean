import QG.Recognition.Levy
import QG.Recognition.NecessaryContinuity

/-! Onto identifications and bounded continuous functional calculus. Normalize
only a fixed nonzero vector, then use polarization and the second reading |f|². -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H K : Hilbert} {ι : Type} {l : Filter ι}

def carry (J : Unitary K H) (T : Op K) : Op H := includeOp J.toLinearIsometry T

theorem carryApply (J : Unitary K H) (T : Op K) (v : H.E) :
    carry J T v = J (T (J.symm v)) := by
  have he := includeApply J.toLinearIsometry T (J.symm v)
  change carry J T (J (J.symm v)) = _ at he
  rw [J.apply_symm_apply] at he
  exact he

theorem carryAt (J : Unitary K H) (T : Op K) (v : K.E) : carry J T (J v) = J (T v) :=
  includeApply _ _ _

theorem carryAdj (J : Unitary K H) (T : Op K) : carry J T.adjoint = (carry J T).adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro u v
  obtain ⟨x, rfl⟩ := J.surjective u
  obtain ⟨y, rfl⟩ := J.surjective v
  rw [carryAt, carryAt, J.inner_map_map, J.inner_map_map, ContinuousLinearMap.adjoint_inner_left]

theorem carryMul (J : Unitary K H) (S T : Op K) (v : H.E) :
    carry J (S * T) v = carry J S (carry J T v) := by
  rw [carryApply J (S*T), carryApply J T, carryAt]
  rfl

theorem carryInner (J : Unitary K H) (T : Op K) (v w : H.E) :
    ⟪v, carry J T w⟫_ℂ = ⟪J.symm v, T (J.symm w)⟫_ℂ := by
  rw [carryApply, ← J.inner_map_map (J.symm v), J.apply_symm_apply]

theorem carryBound (J : Unitary K H) (T : Op K) : ‖carry J T‖ ≤ ‖T‖ :=
  includeBound _ _

theorem diagScale (T : Op H) (v : H.E) (c : ℂ) :
    ⟪c • v, T (c • v)⟫_ℂ = conj c * c * ⟪v, T v⟫_ℂ := by
  rw [map_smul, inner_smul_left, inner_smul_right, mul_assoc]

theorem diagOfUnit {T : ι → Op H} {S : Op H}
    (h : ∀ x, ‖x‖ ^ 2 = 1 → Tendsto (fun i => ⟪x, T i x⟫_ℂ) l (𝓝 ⟪x, S x⟫_ℂ)) (v : H.E) :
    Tendsto (fun i => ⟪v, T i v⟫_ℂ) l (𝓝 ⟪v, S v⟫_ℂ) := by
  by_cases hv : v = 0
  · simp [hv]
    exact tendsto_const_nhds
  let c : ℂ := ‖v‖
  let x := c⁻¹ • v
  have hx : ‖x‖ = 1 := norm_smul_inv_norm hv
  have he : c • x = v := smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)) _
  rw [← he]
  simp only [diagScale]
  exact (h x (by rw [hx, one_pow])).const_mul _

theorem crossOfDiag {T : ι → Op H} {S : Op H}
    (h : ∀ x, Tendsto (fun i => ⟪x, T i x⟫_ℂ) l (𝓝 ⟪x, S x⟫_ℂ)) (v w : H.E) :
    Tendsto (fun i => ⟪v, T i w⟫_ℂ) l (𝓝 ⟪v, S w⟫_ℂ) := by
  have he (B : Op H) : ⟪v, B w⟫_ℂ = (⟪v + w, B (v + w)⟫_ℂ - ⟪v - w, B (v - w)⟫_ℂ -
      Complex.I * (⟪v + Complex.I • w, B (v + Complex.I • w)⟫_ℂ -
        ⟪v - Complex.I • w, B (v - Complex.I • w)⟫_ℂ)) / 4 := by
    simp only [map_add, map_sub, map_smul]
    exact polarPair _ _ _ _
  simp only [he]
  exact (((h _).sub (h _)).sub (((h _).sub (h _)).const_mul _)).div_const _

theorem strongOfMoments {x : ι → H.E} {y : H.E}
    (hn : Tendsto (fun i => ‖x i‖ ^ 2) l (𝓝 (‖y‖ ^ 2)))
    (hi : Tendsto (fun i => ⟪y, x i⟫_ℂ) l (𝓝 ⟪y, y⟫_ℂ)) :
    Tendsto x l (𝓝 y) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hd (z : H.E) : dist z y = Real.sqrt
      (‖y‖ ^ 2 - 2 * (⟪y, z⟫_ℂ).re + ‖z‖ ^ 2) := by
    rw [dist_comm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (_ - _)),
      norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]
  rw [← dist_self y]
  simp only [hd]
  exact ((tendsto_const_nhds.sub ((Complex.continuous_re.tendsto _ |>.comp hi).const_mul 2)).add hn).sqrt

variable {E : ι → Hilbert} {J : ∀ i, Unitary (E i) H}
    {B : ∀ i, Spectrum (E i)} {L : Spectrum H}

def CharLimits (B : ∀ i, Spectrum (E i)) (L : Spectrum H) (J : ∀ i, Unitary (E i) H)
    (l : Filter ι) : Prop := ∀ (v : H.E) t,
  Tendsto (fun i => charFun ((B i).law ((J i).symm v)) t) l (𝓝 (charFun (L.law v) t))

variable [l.IsCountablyGenerated] {f : ℝ → ℂ}

theorem diagLimits (h : CharLimits B L J l) (hc : Continuous f) (hb : IsBoundedBorel f)
    (v : H.E) : Tendsto (fun i => ⟪v, carry (J i) ((B i).bounded f) v⟫_ℂ)
      l (𝓝 ⟪v, L.bounded f v⟫_ℂ) := by
  apply diagOfUnit
  intro x hx
  simp only [carryInner, boundedDiag _ hb]
  exact levyIntegral (fun i => unitLaw (B i) ((J i).symm x) (by rwa [LinearIsometryEquiv.norm_map]))
    (unitLaw L _ hx) (h x) hc hb

theorem calculusLimits (h : CharLimits B L J l) (hc : Continuous f) (hb : IsBoundedBorel f)
    (v : H.E) : Tendsto (fun i => carry (J i) ((B i).bounded f) v) l (𝓝 (L.bounded f v)) := by
  apply strongOfMoments (H := H) _ (crossOfDiag (diagLimits h hc hb) _ _)
  have hl := diagLimits h (f := star f * f) (hc.star.mul hc) (bbMul (bbStar hb) hb) v
  have he (K : Hilbert) (M : Spectrum K) (x : K.E) :
      (⟪x, M.bounded (star f * f) x⟫_ℂ).re = ‖M.bounded f x‖ ^ 2 := by
    rw [← boundedPair _ hb hb]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (M.bounded f x)
  simp only [carryApply, LinearIsometryEquiv.norm_map]
  simp only [carryInner] at hl
  simpa only [Function.comp_def, he] using (Complex.continuous_re.tendsto _).comp hl

end QG.Recognition
