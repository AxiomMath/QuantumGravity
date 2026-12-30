import QG.Scalar.Geometry.Dirichlet.RateRealization
import QG.Scalar.Geometry.Dirichlet.AuxInputRecovery
import QG.Geometry.Constraints.CutoffApproximation

/-! Identification of completed derivatives against compact smooth tests. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation QG.Canonical.SmallBranch

set_option synthInstance.maxSize 2048

private theorem inner_of_test (g : Test) (v : RealL2) :
    ⟪scalarL2 g, v⟫_ℝ = ∫ x, g x * v x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [g.coeFn_toLp 2 volume] with x hx
  change ⟪g.toLp 2 volume x, v x⟫_ℝ = g x * v x
  rw [hx, Real.inner_apply, mul_comm]

private theorem rateDerivativeL2_weakStep (u : Rate) (g : Test) (i : Axis)
    (a : List Axis) (ha : (i :: a).length ≤ 2) :
    ⟪scalarL2 g, rateDerivativeL2 (i :: a) ha u⟫_ℝ =
      -⟪scalarL2 (testD i g), rateDerivativeL2 a (by simp only [List.length_cons] at ha; omega) u⟫_ℝ := by
  refine dense_rate.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  rw [rateDerivativeL2_test, rateDerivativeL2_test]
  exact testL2_ibp g (testDerivatives a f) i

theorem classical_test_ibp {f g : Function3}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (i : Axis) :
    (∫ x, g x * partialD f i x) = -(∫ x, partialD g i x * f x) := by
  have hgd : Continuous (partialD g i) :=
    (partialD_smooth (m := 0) (hg.of_le (by norm_num)) i).continuous
  have hfd : Continuous (partialD f i) := (partialD_smooth (m := 0) hf i).continuous
  have hgdc : HasCompactSupport (partialD g i) := hgc.fderiv_apply ℝ (axis i)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := axis i)
    ((hgd.mul hf.continuous).integrable_of_hasCompactSupport hgdc.mul_right)
    ((hg.continuous.mul hfd).integrable_of_hasCompactSupport hgc.mul_right)
    ((hg.continuous.mul hf.continuous).integrable_of_hasCompactSupport hgc.mul_right)
    (fun x _ => hg.differentiable (by norm_num) x)
    (fun x _ => hf.differentiable one_ne_zero x)

/-- A smooth representative of a completed rate has the completed
spatial derivatives through order two, almost everywhere for volume. -/
theorem rateDerivativeL2_of_smooth {u : Rate} {f : Function3}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hu : ⇑(rateValue u) =ᵐ[volume] f)
    (a : List Axis) (ha : a.length ≤ 2) :
    ⇑(rateDerivativeL2 a ha u) =ᵐ[volume] spatialDerivative f a := by
  induction a with
  | nil => exact hu
  | cons i a ih =>
    let v := spatialDerivative f a
    have hv : ContDiff ℝ 1 v := spatial_smooth hf a 1
    have h₀ : a.length ≤ 2 := by simp only [List.length_cons] at ha; omega
    have hloc := (Lp.memLp (rateDerivativeL2 (i :: a) ha u)).locallyIntegrable (by norm_num)
    have hvl : LocallyIntegrable (partialD v i) volume :=
      (partialD_smooth (m := 0) hv i).continuous.locallyIntegrable
    change ⇑(rateDerivativeL2 (i :: a) ha u) =ᵐ[volume] partialD v i
    refine ae_eq_of_integral_contDiff_smul_eq hloc hvl (fun φ hφ hφc => ?_)
    let g : Test := hφc.toSchwartzMap hφ
    have hφ₂ : ContDiff ℝ 2 φ := contDiff_infty.mp hφ 2
    change (∫ x, g x * rateDerivativeL2 (i :: a) ha u x) = ∫ x, g x * partialD v i x
    rw [← inner_of_test, rateDerivativeL2_weakStep, inner_of_test]
    rw [show (∫ x, g x * partialD v i x) = -(∫ x, partialD φ i x * v x) from
      classical_test_ibp hv hφ₂ hφc i]
    congr 1
    exact integral_congr_ae ((ih h₀).mono fun x hx => by
      change partialD φ i x * rateDerivativeL2 a h₀ u x =
        partialD φ i x * spatialDerivative f a x
      rw [hx])

private theorem spatialDerivative_append_singleton (f : Function3) (a : List Axis) (i : Axis) :
    spatialDerivative f (a ++ [i]) = spatialDerivative (partialD f i) a := by
  induction a with
  | nil => rfl
  | cons j a ih =>
    change partialD (spatialDerivative f (a ++ [i])) j =
      partialD (spatialDerivative (partialD f i) a) j
    rw [ih]

/-- For a smooth strong scalar representative, the order-one through
order-three L² slots are its actual ordered spatial derivatives. -/
theorem scalarDerivativeL2_of_smooth (u : ScalarCompletion 2)
    (hu : ∀ n : ℕ, ContDiff ℝ n (fun x => scalarValue x u))
    (a : List Axis) (h₀ : 0 < a.length) (h₃ : a.length ≤ 3) :
    ⇑(scalarDerivativeL2 a h₀ h₃ u) =ᵐ[volume] spatialDerivative (fun x => scalarValue x u) a := by
  rcases a.eq_nil_or_concat' with rfl | ⟨a, i, rfl⟩
  · simp at h₀
  · have ha : a.length ≤ 2 := by
      simp only [List.length_append, List.length_singleton] at h₃
      omega
    rw [← gradientRate_derivative i a ha, spatialDerivative_append_singleton]
    exact rateDerivativeL2_of_smooth (fun n => partialD_smooth (hu (n + 1)) i)
      (gradientRate_ae i u) a ha

theorem strongCoordinates_realizeAux_ae {p : Auxiliary 2}
    (hp : ∀ f ∈ auxFields (realizeAux p), ∀ n : ℕ, ContDiff ℝ n f) (q : AuxCoordinate) :
    ⇑(strongCoordinates p q) =ᵐ[volume] derivative (realizeAux p) q := by
  have hs := hp _ (auxiliarySlot_mem (realizeAux p) (coordinateSlot q.1))
  rw [auxiliarySlot_realizeAux] at hs
  rw [derivative, ← auxiliarySlot_coordinateSlot, auxiliarySlot_realizeAux]
  exact scalarDerivativeL2_of_smooth _ hs (List.ofFn q.2.2) (by simp) (by simp)

theorem memLp_derivative_realizeAux {p : Auxiliary 2}
    (hp : ∀ f ∈ auxFields (realizeAux p), ∀ n : ℕ, ContDiff ℝ n f) (q : AuxCoordinate) :
    MemLp (derivative (realizeAux p) q) 2 volume :=
  (memLp_congr_ae (strongCoordinates_realizeAux_ae hp q)).mp (Lp.memLp (strongCoordinates p q))

theorem auxCoordinates_realizeAux {p : Auxiliary 2}
    (hp : ∀ f ∈ auxFields (realizeAux p), ∀ n : ℕ, ContDiff ℝ n f) :
    auxCoordinates (realizeAux p) = strongCoordinates p := by
  ext q : 1
  have hm := memLp_derivative_realizeAux hp q
  rw [auxCoordinates, dite_eq_left hm]
  exact Lp.ext (hm.coeFn_toLp.trans (strongCoordinates_realizeAux_ae hp q).symm)

theorem smallAux_realizeAux {p : Auxiliary 2} {R : ℝ}
    (hp : ∀ f ∈ auxFields (realizeAux p), ∀ n : ℕ, ContDiff ℝ n f)
    (hsmall : Fintype.card AuxCoordinate * ‖p‖ < R) :
    smallAux R (realizeAux p) :=
  ⟨memLp_derivative_realizeAux hp, (auxNorm_le_of_strongCoordinates (auxCoordinates_realizeAux hp).symm).trans_lt hsmall⟩

end QG.Scalar.Geometry.Dirichlet
