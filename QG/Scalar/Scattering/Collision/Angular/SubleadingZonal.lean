import QG.Scalar.Scattering.Collision.Angular.SubleadingElasticLimit

/-! Descent of the elastic series and the tensor square to one transfer
parameter. Simultaneous spatial isometries preserve every convolution
power. Either orientation of an axis gives the same kernel. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel
open private polarAxis polarAxis_norm polarAxis_dot isometry_of_cosines
  from QG.Scalar.Scattering.Collision.Angular.SubleadingPolar
open private elasticTerm from QG.Scalar.Scattering.Collision.Angular.SubleadingElastic

theorem subleadingAngle_isometry (R : Space3 ≃ₗᵢ[ℝ] Space3) (b a : Angle) :
    subleadingAngle (angleIsometry R b) (angleIsometry R a) = subleadingAngle b a := by
  change (1-⟪R b.val,R a.val⟫_ℝ)/2 = _
  rw [R.inner_map_map]
  rfl

private theorem elastic_isometry (c : Constants) (A : CollisionData) (ξ : ℝ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (b a : Angle) :
    let E := subleadingElasticRow c A ξ
    subleadingElasticSeries E (angleIsometry R b) (angleIsometry R a) =
      subleadingElasticSeries E b a := by
  intro E
  let ρ := angleIsometry R
  have he (u v : Angle) : E (ρ u) (ρ v) = E u v := by
    simp only [E,ρ,subleadingElasticRow,subleadingAngle_isometry]
  have hm : Measurable (Function.uncurry E) := subleadingElasticRow_measurable c A ξ
  have hP (n : ℕ) (u : Angle) : subleadingElasticPower E n (ρ u) (ρ a) =
      subleadingElasticPower E n u a := by
    induction n generalizing u with
    | zero => exact he u a
    | succ n ih =>
      let F (l : Angle) := E (ρ u) l * subleadingElasticPower E n l (ρ a)
      have hF : Measurable F :=
        (hm.comp (measurable_const.prodMk measurable_id)).mul
          ((subleadingElasticPower_measurable hm n).comp (measurable_id.prodMk measurable_const))
      have hpres := angleIsometry_measurePreserving R
      have hi := integral_map (μ := phaseTwo) hpres.measurable.aemeasurable
        (f := F) hF.aestronglyMeasurable
      rw [hpres.map_eq] at hi
      change (∫ l, F l ∂phaseTwo) = ∫ l, E u l * subleadingElasticPower E n l a ∂phaseTwo
      rw [hi]
      exact integral_congr_ae (.of_forall fun l => congrArg₂ (· * ·) (he u l) (ih l))
  exact tsum_congr fun n => congrArg (fun z => (Complex.I^n / ((n+1).factorial : ℂ))*z) (hP n b)

private theorem elastic_antipode (c : Constants) (A : CollisionData) {ξ : ℝ}
    (hξ : 0 < ξ) (b a : Angle) :
    let E := subleadingElasticRow c A ξ
    subleadingElasticSeries E b (angleIsometry (LinearIsometryEquiv.neg ℝ) a) =
      subleadingElasticSeries E b a := by
  intro E
  let a' := angleIsometry (LinearIsometryEquiv.neg ℝ) a
  have h (n : ℕ) (u : Angle) :
      subleadingElasticPower E n u a' = subleadingElasticPower E n u a := by
    induction n generalizing u with
    | zero => exact subleadingElasticRow_antipode_right c A hξ u a
    | succ n ih => simp only [subleadingElasticPower,ih]
  exact tsum_congr fun n => congrArg (fun z => (Complex.I^n / ((n+1).factorial : ℂ))*z) (h n b)

theorem subleadingApproximation_isometry (c : Constants) (A : CollisionData) (ξ : ℝ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (b a : Angle) :
    subleadingApproximation c A ξ (angleIsometry R b) (angleIsometry R a) =
      subleadingApproximation c A ξ b a := by
  unfold subleadingApproximation
  rw [subleadingAngle_isometry,elastic_isometry]

private theorem subleadingApproximation_antipode (c : Constants) (A : CollisionData)
    {ξ : ℝ} (hξ : 0 < ξ) (b a : Angle) :
    subleadingApproximation c A ξ b (angleIsometry (LinearIsometryEquiv.neg ℝ) a) =
      subleadingApproximation c A ξ b a := by
  have h : subleadingAngle b (angleIsometry (LinearIsometryEquiv.neg ℝ) a) =
      1-subleadingAngle b a := by
    change (1-⟪b.val,-a.val⟫_ℝ)/2 = 1-(1-⟪b.val,a.val⟫_ℝ)/2
    rw [inner_neg_right]
    ring
  have ht (r : ℝ) : subleadingTensorSquare (1-r) = subleadingTensorSquare r := by
    simp only [subleadingTensorSquare,sub_sub_cancel]
    ring
  unfold subleadingApproximation
  rw [h,ht,elastic_antipode c A hξ]

theorem subleadingAngle_realize {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ b a : Angle, subleadingAngle b a = r := by
  have hx : |1-2*r| ≤ 1 := abs_le.mpr ⟨by linarith [hr.2],by linarith [hr.1]⟩
  let b : Angle := ⟨axis 2,by simp [axis]⟩
  let a : Angle := ⟨polarAxis (1-2*r) 0,by
    rw [Metric.mem_sphere,dist_zero_right]; exact polarAxis_norm hx 0⟩
  refine ⟨b,a,?_⟩
  change (1-⟪axis 2,polarAxis (1-2*r) 0⟫_ℝ)/2 = _
  rw [polarAxis_dot]
  change (1-(1-2*r))/2 = r
  ring

theorem subleadingApproximation_transfer (c : Constants) (A : CollisionData)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ F : ℝ → ℂ, (∀ b a : Angle, F (subleadingAngle b a) = subleadingApproximation c A ξ b a) ∧
      ∀ r ∈ Ioo (0:ℝ) 1, F r = F (1-r) := by
  classical
  have hx (r : ℝ) : ∃ b a : Angle, r ∈ Icc (0:ℝ) 1 → subleadingAngle b a = r := by
    by_cases h : r ∈ Icc (0:ℝ) 1
    · obtain ⟨b,a,ha⟩ := subleadingAngle_realize h
      exact ⟨b,a,fun _ => ha⟩
    · let b : Angle := ⟨axis 2,by simp [axis]⟩
      exact ⟨b,b,fun hr => (h hr).elim⟩
  choose b a h using hx
  let F (r : ℝ) := subleadingApproximation c A ξ (b r) (a r)
  have he (u v : Angle) : F (subleadingAngle u v) = subleadingApproximation c A ξ u v := by
    let r := subleadingAngle u v
    have hab : ⟪(b r).val,(a r).val⟫_ℝ = ⟪u.val,v.val⟫_ℝ := by
      have ht := h r (subleadingAngle_mem u v)
      change (1-⟪(b r).val,(a r).val⟫_ℝ)/2 = (1-⟪u.val,v.val⟫_ℝ)/2 at ht
      linarith only [ht]
    obtain ⟨R,hb,ha⟩ := isometry_of_cosines _ _ _ _ (by simp) (by simp) hab
    have h₁ : angleIsometry R (b r) = u := Subtype.ext hb
    have h₂ : angleIsometry R (a r) = v := Subtype.ext ha
    have hh := subleadingApproximation_isometry c A ξ R (b r) (a r)
    rw [h₁,h₂] at hh
    exact hh.symm
  refine ⟨F,he,fun r hr => ?_⟩
  obtain ⟨u,v,hv⟩ := subleadingAngle_realize (Ioo_subset_Icc_self hr)
  have hm : subleadingAngle u (angleIsometry (LinearIsometryEquiv.neg ℝ) v) = 1-r := by
    change (1-⟪u.val,-v.val⟫_ℝ)/2 = _
    rw [inner_neg_right,← hv,subleadingAngle]
    ring
  conv_lhs => rw [← hv,he]
  rw [← hm,he,subleadingApproximation_antipode c A hξ]

end QG.Scalar.Scattering
