import QG.Scalar.Geometry.Radial.Mesh.RadialMeshWindowMoment
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Iterated spherical multipliers of the original translated plane phase. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Scalar.Laboratory
open private angularLaplace_iterate_smooth from QG.Scalar.Measurements.NullFaces.Flux.FaceParseval

set_option maxHeartbeats 350000
set_option synthInstance.maxSize 2048

private abbrev AngularTerm := (Axis × Axis) ⊕ Axis

private def angularTermCoefficient : AngularTerm → Function3
  | .inl (i, j) => fun x => x i * x j - (if i = j then 1 else 0)
  | .inr i => fun x => 2 * x i

private def angularTermField (f : Function3) : AngularTerm → Function3
  | .inl (i, j) => partialD (partialD f i) j
  | .inr i => partialD f i

private theorem angularLaplace_terms (f : Function3) :
    angularLaplace f = fun x => ∑ i : AngularTerm, angularTermCoefficient i x * angularTermField f i x := by
  funext x
  simp [angularLaplace, grad2, angularTermCoefficient, angularTermField, Fintype.sum_sum_type,
    Fintype.sum_prod_type, sub_mul, Finset.sum_sub_distrib, ite_mul, Finset.mul_sum, mul_assoc]

private theorem angularTermCoefficient_smooth (j : AngularTerm) :
    ContDiff ℝ ∞ (angularTermCoefficient j) := by
  have h (i : Axis) : ContDiff ℝ ∞ (fun x : Space3 => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  rcases j with ⟨i,j⟩ | i
  · exact ((h i).mul (h j)).sub contDiff_const
  · exact contDiff_const.mul (h i)

private theorem angularPartial_smooth {f : Function3} (hf : ContDiff ℝ ∞ f) (i : Axis) :
    ContDiff ℝ ∞ (partialD f i) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem angularPartial_jet_bound {f : Function3} (hf : ContDiff ℝ ∞ f)
    (i : Axis) (n : ℕ) (x : Space3) :
    ‖iteratedFDeriv ℝ n (partialD f i) x‖ ≤ ‖iteratedFDeriv ℝ (n+1) f x‖ := by
  have h := norm_iteratedFDeriv_clm_apply_const (c := axis i) (n := n)
    (hf.fderiv_right (m := ∞) (by simp) |>.contDiffAt (x := x)) (by simp)
  change ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ f y (axis i)) x‖ ≤ _
  simpa only [norm_iteratedFDeriv_fderiv, axis, EuclideanSpace.single, PiLp.norm_single, norm_one,
    one_mul] using h

private theorem angularTermField_smooth {f : Function3} (hf : ContDiff ℝ ∞ f) (j : AngularTerm) :
    ContDiff ℝ ∞ (angularTermField f j) := by
  rcases j with ⟨i,j⟩ | i
  · exact angularPartial_smooth (angularPartial_smooth hf i) j
  · exact angularPartial_smooth hf i

private theorem angularCoefficient_jet_bound :
    ∃ C : AngularTerm → ℕ → ℝ, (∀ j i, 0 ≤ C j i) ∧ ∀ j i, ∀ x : Space3, ‖x‖ = 1 →
      ‖iteratedFDeriv ℝ i (angularTermCoefficient j) x‖ ≤ C j i := by
  have h (j : AngularTerm) (i : ℕ) : ∃ C ≥ (0 : ℝ), ∀ x : Space3, ‖x‖ = 1 →
      ‖iteratedFDeriv ℝ i (angularTermCoefficient j) x‖ ≤ C := by
    have hc := ((angularTermCoefficient_smooth j).continuous_iteratedFDeriv (m := i) (by simp)).norm
    obtain ⟨C, hC⟩ := ((isCompact_sphere (0 : Space3) 1).image hc).bddAbove
    exact ⟨max C 0, le_max_right _ _, fun x hx =>
      (hC ⟨x, mem_sphere_zero_iff_norm.mpr hx, rfl⟩).trans (le_max_left _ _)⟩
  choose C hC hBound using h
  exact ⟨C, hC, hBound⟩

/-- The actual ambient spherical operator costs at most two powers of
the frequency scale in any fixed jet on the unit sphere. -/
private theorem angularLaplace_jet_bound (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {f : Function3}, ContDiff ℝ ∞ f → ∀ {x : Space3}, ‖x‖ = 1 →
      ∀ {S B : ℝ}, 1 ≤ S → 0 ≤ B → ∀ d : ℕ,
        (∀ i ≤ n+2, ‖iteratedFDeriv ℝ i f x‖ ≤ B * S ^ (i+d)) →
        ‖iteratedFDeriv ℝ n (angularLaplace f) x‖ ≤ C * B * S ^ (n+2+d) := by
  obtain ⟨C, hC, hCoeff⟩ := angularCoefficient_jet_bound
  let K (j : AngularTerm) := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * C j i
  have hK (j : AngularTerm) : 0 ≤ K j :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hC j i)
  refine ⟨∑ j : AngularTerm, K j, Finset.sum_nonneg fun j _ => hK j, ?_⟩
  intro f hf x hx S B hS hB d hJet
  have hSmall (i : ℕ) (hi : i ≤ n+2) :
      ‖iteratedFDeriv ℝ i f x‖ ≤ B * S ^ (n+2+d) :=
    (hJet i hi).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS (by omega)) hB)
  have hField (j : AngularTerm) (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i (angularTermField f j) x‖ ≤ B * S ^ (n+2+d) := by
    rcases j with ⟨a,b⟩ | a
    · exact (angularPartial_jet_bound (angularPartial_smooth hf a) b i x).trans
        ((angularPartial_jet_bound hf a (i+1) x).trans (hSmall _ (by omega)))
    · exact (angularPartial_jet_bound hf a i x).trans (hSmall _ (by omega))
  have hSmooth (j : AngularTerm) :
      ContDiff ℝ ∞ (fun y => angularTermCoefficient j y * angularTermField f j y) :=
    (angularTermCoefficient_smooth j).mul (angularTermField_smooth hf j)
  rw [angularLaplace_terms, iteratedFDeriv_fun_sum_apply
    (fun j _ => (hSmooth j).contDiffAt.of_le (by simp)), Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (norm_iteratedFDeriv_mul_le (angularTermCoefficient_smooth j) (angularTermField_smooth hf j)
    x (by simp : (n : ℕ∞ω) ≤ ∞)).trans ?_
  dsimp only [K]
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ (n.choose i : ℝ) * C j i * (B * S ^ (n+2+d)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hCoeff j i x hx) (Nat.cast_nonneg _))
        (hField j (n-i) (Nat.sub_le _ _)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (hC j i))
    _ = _ := by ring

private theorem angularLaplace_iterate_jet_bound (p n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {f : Function3}, ContDiff ℝ ∞ f → ∀ {x : Space3}, ‖x‖ = 1 →
      ∀ {S : ℝ}, 1 ≤ S →
        (∀ i ≤ n+2*p, ‖iteratedFDeriv ℝ i f x‖ ≤ S ^ i) →
        ‖iteratedFDeriv ℝ n ((angularLaplace^[p]) f) x‖ ≤ C * S ^ (n+2*p) := by
  induction p generalizing n with
  | zero =>
    refine ⟨1, zero_le_one, ?_⟩
    intro f hf x hx S hS hb
    simpa using hb n (by simp)
  | succ p ih =>
    obtain ⟨A, hA, hOp⟩ := angularLaplace_jet_bound n
    choose C hC hIter using ih
    let B := ∑ i ∈ Finset.range (n+3), C i
    have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hC i
    refine ⟨A*B, mul_nonneg hA hB, ?_⟩
    intro f hf x hx S hS h
    rw [Function.iterate_succ_apply', show n + 2 * (p + 1) = n+2+2*p by omega]
    refine hOp (angularLaplace_iterate_smooth hf p) hx hS hB (2*p) (fun i hi => ?_)
    have hb : C i ≤ B :=
      Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_range.mpr (by omega))
    exact (hIter i hf hx hS fun j hj => h j (by omega)).trans
      (mul_le_mul_of_nonneg_right hb (pow_nonneg (zero_le_one.trans hS) _))

private theorem spatialPlanePhase_jet_bound (p : ℕ) (w x : Space3) {S : ℝ} (hS : 1 ≤ S)
    (hw : ‖w‖ ≤ S) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hG : ∀ i x, ‖iteratedDeriv i g x‖ ≤ 1) :
    ‖iteratedFDeriv ℝ p (fun y => g ⟪w, y⟫_ℝ) x‖ ≤ S ^ p := by
  let M := innerSL ℝ w
  rw [show (fun y : Space3 => g ⟪w,y⟫_ℝ) = g ∘ M from rfl,
    M.iteratedFDeriv_comp_right hg x (by simp : (p : ℕ∞ω) ≤ ∞)]
  have hM : ‖M‖ ≤ S := by
    apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hS)
    intro y
    exact (by simpa only [M, innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm w y :
      ‖M y‖ ≤ ‖w‖ * ‖y‖).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  calc
    _ ≤ 1 * ∏ _ : Fin p, ‖M‖ :=
      mul_le_mul_of_nonneg_right (hG p (M x)) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ ≤ S ^ p := by
      rw [one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) hM _

/-- The original ambient realizations of minus the sphere Laplacian to a
fixed power on the plane phase. -/
def physicalTrace_angularPhaseIterate (p : ℕ) (w x : Space3) : ℂ :=
  (((angularLaplace^[p]) (fun y => Real.cos ⟪w,y⟫_ℝ) x : ℝ) : ℂ) +
    Complex.I * (((angularLaplace^[p]) (fun y => Real.sin ⟪w,y⟫_ℝ) x : ℝ) : ℂ)

theorem physicalTrace_angularPhaseIterate_zero (w x : Space3) :
    physicalTrace_angularPhaseIterate 0 w x = cis ⟪w,x⟫_ℝ := by
  simp only [physicalTrace_angularPhaseIterate, Function.iterate_zero, id_eq, cis]
  rw [mul_comm Complex.I (⟪w, x⟫_ℝ : ℂ), Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  ring

private theorem angularPartial_joint_smooth {F : Space3 × Space3 → ℝ}
    (hF : ContDiff ℝ ∞ F) (i : Axis) :
    ContDiff ℝ ∞ (fun z : Space3 × Space3 => partialD (fun x => F (z.1, x)) i z.2) := by
  have H : ContDiff ℝ ∞ (fun z : Space3 × Space3 => fderiv ℝ F z (0, axis i)) :=
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  convert H using 1
  funext z
  have hd : HasFDerivAt (fun x : Space3 => (z.1, x))
      ((0 : Space3 →L[ℝ] Space3).prod (ContinuousLinearMap.id ℝ Space3)) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have h := (hF.differentiable (by simp) z).hasFDerivAt.comp z.2 hd
  change fderiv ℝ (F ∘ fun x => (z.1, x)) z.2 (axis i) = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply]
  simp

private theorem angularLaplace_joint_smooth {F : Space3 × Space3 → ℝ}
    (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun z : Space3 × Space3 => angularLaplace (fun x => F (z.1, x)) z.2) := by
  simp_rw [angularLaplace_terms]
  apply ContDiff.sum
  intro j _
  refine ((angularTermCoefficient_smooth j).comp contDiff_snd).mul ?_
  rcases j with ⟨i,j⟩ | i
  · exact angularPartial_joint_smooth (angularPartial_joint_smooth hF i) j
  · exact angularPartial_joint_smooth hF i

private theorem angularLaplace_iterate_joint_smooth {F : Space3 × Space3 → ℝ}
    (hF : ContDiff ℝ ∞ F) (p : ℕ) :
    ContDiff ℝ ∞ (fun z : Space3 × Space3 => (angularLaplace^[p]) (fun x => F (z.1,x)) z.2) := by
  induction p with
  | zero => simpa only [Function.iterate_zero, id_eq, Prod.mk.eta] using hF
  | succ p ih =>
    simp only [Function.iterate_succ_apply']
    exact angularLaplace_joint_smooth
      (F := fun z => (angularLaplace^[p]) (fun x => F (z.1,x)) z.2) ih

theorem physicalTrace_angularPhaseIterate_continuous (p : ℕ) :
    Continuous (fun z : Space3 × Space3 => physicalTrace_angularPhaseIterate p z.1 z.2) := by
  have hInner : ContDiff ℝ ∞ (fun z : Space3 × Space3 => ⟪z.1,z.2⟫_ℝ) := contDiff_inner
  have hCos := angularLaplace_iterate_joint_smooth (F := fun z => Real.cos ⟪z.1,z.2⟫_ℝ)
    (Real.contDiff_cos.comp hInner) p
  have hSin := angularLaplace_iterate_joint_smooth (F := fun z => Real.sin ⟪z.1,z.2⟫_ℝ)
    (Real.contDiff_sin.comp hInner) p
  exact (Complex.continuous_ofReal.comp hCos.continuous).add
    (continuous_const.mul (Complex.continuous_ofReal.comp hSin.continuous))

/-- The unit-sphere bound costs precisely twice the Laplacian order. -/
theorem physicalTrace_angularPhaseIterate_norm_le (p : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (w x : Space3), ‖x‖ = 1 → ∀ S : ℝ, 1 ≤ S → ‖w‖ ≤ S →
      ‖physicalTrace_angularPhaseIterate p w x‖ ≤ C * S ^ (2*p) := by
  obtain ⟨C, hC, h⟩ := angularLaplace_iterate_jet_bound p 0
  refine ⟨C+C, add_nonneg hC hC, fun w x hx S hS hw => ?_⟩
  have hs : ContDiff ℝ ∞ (fun y : Space3 => ⟪w,y⟫_ℝ) := (innerSL ℝ w).contDiff
  have hcos := h (Real.contDiff_cos.comp hs) hx hS (fun i _ => spatialPlanePhase_jet_bound i w x hS hw
    Real.contDiff_cos (fun i y => by simpa only [Real.norm_eq_abs] using Real.abs_iteratedDeriv_cos_le_one i y))
  have hsin := h (Real.contDiff_sin.comp hs) hx hS (fun i _ => spatialPlanePhase_jet_bound i w x hS hw
    Real.contDiff_sin (fun i y => by simpa only [Real.norm_eq_abs] using Real.abs_iteratedDeriv_sin_le_one i y))
  rw [norm_iteratedFDeriv_zero, Nat.zero_add] at hcos hsin
  unfold physicalTrace_angularPhaseIterate
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, add_mul]
  exact add_le_add hcos hsin

/-- The installed harmonic multiplier of the iterated phase, with the
original complex coefficient and solid-angle measure. -/
theorem physicalTrace_angularPhaseIterate_coefficient (p : ℕ) (w : Space3) (c : ℂ)
    (i : SolidHarmonicIndex) :
    (∫ x : Angle, (solidHarmonic i x : ℂ) * (c * physicalTrace_angularPhaseIterate p w x.val) ∂solid) =
      (((i.1 : ℂ) * ((i.1 : ℂ)+1)) ^ p) *
        ∫ x : Angle, (solidHarmonic i x : ℂ) * (c * cis ⟪w,x.val⟫_ℝ) ∂solid := by
  induction p with
  | zero => simp [physicalTrace_angularPhaseIterate_zero]
  | succ p ih =>
    have hs : ContDiff ℝ ∞ (fun y : Space3 => ⟪w,y⟫_ℝ) := (innerSL ℝ w).contDiff
    let f (y : Space3) := Real.cos ⟪w,y⟫_ℝ
    let g (y : Space3) := Real.sin ⟪w,y⟫_ℝ
    have hf : ContDiff ℝ ∞ f := Real.contDiff_cos.comp hs
    have hg : ContDiff ℝ ∞ g := Real.contDiff_sin.comp hs
    have he : (∫ x : Angle, (solidHarmonic i x : ℂ) * physicalTrace_angularPhaseIterate (p+1) w x.val ∂solid) =
        ((i.1 : ℂ) * ((i.1 : ℂ)+1)) *
          ∫ x : Angle, (solidHarmonic i x : ℂ) * physicalTrace_angularPhaseIterate p w x.val ∂solid := by
      simpa only [physicalTrace_angularPhaseIterate, Function.iterate_succ_apply', f, g] using
        radialMesh_angular_coefficient _ _ ((angularLaplace_iterate_smooth hf p).of_le (by simp))
          ((angularLaplace_iterate_smooth hg p).of_le (by simp)) i
    simp_rw [mul_left_comm (Complex.ofReal (solidHarmonic i _)) c, integral_const_mul] at ih ⊢
    rw [he, mul_left_comm c, ih, pow_succ']
    ring

end QG.Scalar.Geometry
