import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding

/-! Screen and exact spin normalization of the literal carrier profile. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPolygonPolarization

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView

private theorem inner_components (u v : Space3) : ⟪u,v⟫_ℝ = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

private theorem cross_left (u v : Space3) : ⟪u,cross u v⟫_ℝ = 0 := by
  simp [inner_components, cross, Fin.sum_univ_three]
  ring

private theorem cross_right (u v : Space3) : ⟪v,cross u v⟫_ℝ = 0 := by
  simp [inner_components, cross, Fin.sum_univ_three]
  ring

private theorem cross_square (u v : Space3) :
    ‖cross u v‖^2 = ‖u‖^2 * ‖v‖^2 - ⟪u,v⟫_ℝ^2 := by
  simp [inner_components, cross, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  ring

private theorem unit_norm {v : Space3} (hv : v ≠ 0) : ‖unit v‖ = 1 := by
  rw [unit, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private def transverseAxis (k w : Space3) : Space3 :=
  w - (⟪k,w⟫_ℝ / ‖k‖^2) • k

private theorem transverseAxis_orthogonal {k : Space3} (hk : k ≠ 0) (w : Space3) :
    ⟪k,transverseAxis k w⟫_ℝ = 0 := by
  rw [transverseAxis, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hk)), sub_self]

private theorem frameProperties {k w : Space3} (hk : k ≠ 0) (hw : transverseAxis k w ≠ 0) :
    let u := unit (transverseAxis k w)
    let v := cross (unit k) u
    ‖u‖^2 = 1 ∧ ‖v‖^2 = 1 ∧ ⟪u,v⟫_ℝ = 0 ∧ ⟪k,u⟫_ℝ = 0 ∧ ⟪k,v⟫_ℝ = 0 := by
  dsimp only
  have hu : ⟪k,unit (transverseAxis k w)⟫_ℝ = 0 := by
    rw [unit, real_inner_smul_right, transverseAxis_orthogonal hk, mul_zero]
  have hku : ⟪unit k,unit (transverseAxis k w)⟫_ℝ = 0 := by
    change ⟪‖k‖⁻¹ • k,unit (transverseAxis k w)⟫_ℝ = _
    rw [real_inner_smul_left, hu, mul_zero]
  have hv := cross_left (unit k) (unit (transverseAxis k w))
  change ⟪‖k‖⁻¹ • k,cross (unit k) (unit (transverseAxis k w))⟫_ℝ = 0 at hv
  rw [real_inner_smul_left, mul_eq_zero] at hv
  refine ⟨by rw [unit_norm hw, one_pow], ?_, cross_right _ _, hu,
    hv.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hk))⟩
  rw [cross_square, hku, unit_norm hk, unit_norm hw]
  norm_num

private theorem frameTensor_mass (u v : Space3)
    (hu : ‖u‖^2 = 1) (hv : ‖v‖^2 = 1) (huv : ⟪u,v⟫_ℝ = 0) :
    (∑ τ : Axis × Axis, ((u τ.1 * u τ.2 - v τ.1 * v τ.2) / Real.sqrt 2)^2) = 1 := by
  calc
    _ = (‖u‖^2 * ‖u‖^2 + ‖v‖^2 * ‖v‖^2 - 2 * ⟪u,v⟫_ℝ^2) / 2 := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)),
        EuclideanSpace.real_norm_sq_eq, inner_components]
      ring
    _ = _ := by rw [hu, hv, huv]; norm_num

private theorem frameTensor_screen (k u v : Space3) (hu : ‖u‖^2 = 1) (hv : ‖v‖^2 = 1)
    (hku : ⟪k,u⟫_ℝ = 0) (hkv : ⟪k,v⟫_ℝ = 0) :
    Screen k (Sum.elim (fun τ : Axis × Axis =>
      (((u τ.1 * u τ.2 - v τ.1 * v τ.2) / Real.sqrt 2 : ℝ) : ℂ)) (fun _ => 0)) := by
  constructor
  · intro i j
    simp [tt, mul_comm]
  constructor
  · have ht : (∑ i, (u i * u i - v i * v i) / Real.sqrt 2) = 0 := by
      simp only [← Finset.sum_div, Finset.sum_sub_distrib, ← pow_two,
        ← EuclideanSpace.real_norm_sq_eq, hu, hv, sub_self, zero_div]
    simpa only [tt, Sum.elim_inl, Complex.ofReal_sum, Complex.ofReal_zero] using
      congrArg Complex.ofReal ht
  · intro j
    have hs : (∑ i, k i * ((u i*u j - v i*v j) / Real.sqrt 2)) =
        (⟪k,u⟫_ℝ * u j - ⟪k,v⟫_ℝ * v j) / Real.sqrt 2 := by
      simp only [inner_components, Fin.sum_univ_three]
      ring
    rw [hku, hkv, zero_mul, zero_mul, sub_self, zero_div] at hs
    simpa only [tt, Sum.elim_inl, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero] using
      congrArg Complex.ofReal hs

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
  (A : Chart s μ shape)

private theorem momentum_ne_zero {odd : Bool} {a : Row} (ha : a ∈ A.domain odd)
    (j : Fin 16) : (A.momenta a).1 j ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hleg⟩ := A.regular odd a ha
  apply norm_ne_zero_iff.mp
  exact ((Real.rpow_nonneg (by unfold r; positivity) _).trans_lt (hleg j)).ne'

theorem polarization_mass {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) (j : Fin 16) :
    (∑ τ, A.polarization a j τ ^ 2) = 1 := by
  let k := (A.momenta a).1 j
  let w := rotate a.frame (A.pole a.shape j)
  obtain ⟨hu, hv, huv, _, _⟩ := frameProperties (momentum_ne_zero A ha j) (A.transverse odd a ha j)
  exact frameTensor_mass (unit (transverseAxis k w)) (cross (unit k) (unit (transverseAxis k w))) hu hv huv

theorem polarization_screen {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) (j : Fin 16) :
    Screen ((A.momenta a).1 j)
      (Sum.elim (fun τ => (A.polarization a j τ : ℂ)) (fun _ => 0)) := by
  let k := (A.momenta a).1 j
  let w := rotate a.frame (A.pole a.shape j)
  obtain ⟨hu, hv, _, hku, hkv⟩ := frameProperties (momentum_ne_zero A ha j) (A.transverse odd a ha j)
  exact frameTensor_screen k (unit (transverseAxis k w)) (cross (unit k) (unit (transverseAxis k w)))
    hu hv hku hkv

/-- The 16 tensor components contribute unit mass, leaving exactly the
normalized odd scalar bump or the even unit atom. -/
theorem profile_mass {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) :
    (∑ τ, A.profile odd a τ ^ 2) = if odd then A.scalarWave a.scalar ^ 2 else 1 := by
  have hprod :
      (∑ τ : Fin 16 → Axis × Axis, ∏ j, A.polarization a j (τ j)^2) =
        ∏ j, ∑ τ : Axis × Axis, A.polarization a j τ^2 :=
    (Fintype.prod_sum (fun j τ => A.polarization a j τ^2)).symm
  unfold Chart.profile
  simp_rw [mul_pow, ← Finset.prod_pow]
  rw [← Finset.sum_mul, hprod]
  simp only [polarization_mass A ha, Finset.prod_const_one, one_mul]
  cases odd <;> simp

/-- On a complete scalar fiber no normalization is lost by the chart
restriction. The odd fiber retains all nonzero values of its scalar bump. -/
theorem scalar_fiber_mass (g : Mat3) (P : Space3) (ζ : ℝ) (y : Shape41) (odd : Bool)
    (h : A.hasScalarFiber g P ζ y) (hodd : A.oddShape y = odd) :
    (∫ ξ in {ξ | (g,P,ζ,y,ξ) ∈ A.domain odd},
      if odd then A.scalarWave ξ ^ 2 else 1 ∂scalarMeasure odd) = 1 := by
  unfold Chart.hasScalarFiber at h
  rw [hodd] at h
  cases odd with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    rw [h, scalarMeasure]
    simp
  | true =>
    simp only [ite_true] at h
    rw [h, scalarMeasure]
    simp only [ite_true]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact A.scalarProfile.2.2.2.1
    · intro ξ hξ
      have hzero : A.scalarWave ξ = 0 := by simpa using hξ
      simp [hzero]


/-- On each complete row fiber, summing the carrier spins and integrating
the allowed scalar leg preserves the squared residual coefficient. -/
theorem coefficient_fiber_mass (g : Mat3) (P : Space3) (ζ : ℝ) (y : Shape41) (odd : Bool)
    (h : A.hasScalarFiber g P ζ y) (hodd : A.oddShape y = odd) (z : ℂ) :
    (∫ ξ in {ξ | (g,P,ζ,y,ξ) ∈ A.domain odd},
      ∑ τ, ‖(A.profile odd (g,P,ζ,y,ξ) τ : ℂ) * z‖^2 ∂scalarMeasure odd) = ‖z‖^2 := by
  let E : Set Space3 := {ξ | (g,P,ζ,y,ξ) ∈ A.domain odd}
  have he : MeasurableSet E :=
    (A.measurableDomain odd).preimage (by fun_prop : Measurable (fun ξ : Space3 => (g,P,ζ,y,ξ)))
  calc
    _ = ∫ ξ in E, (if odd then A.scalarWave ξ ^ 2 else 1) * ‖z‖^2 ∂scalarMeasure odd := by
      apply setIntegral_congr_fun he
      intro ξ hξ
      have hp := profile_mass A hξ
      simp_rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.sum_mul, hp]
      rfl
    _ = _ := by
      rw [integral_mul_const, scalar_fiber_mass A g P ζ y odd h hodd, one_mul]

end QG.Scalar.Microscopic.PhysicalPolygonPolarization
