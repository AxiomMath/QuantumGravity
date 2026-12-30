import QG.Scalar.Fields.Occupation.SpatialPair
import QG.Scalar.Scattering.Radial.RadialMotion

/-! Distance-form comparison on the ordered sectors and the scalar sign. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH QG.Scalar.Binding Fields Scattering
open private shellTwoLegs_eq shellTwoLegs_congr_ae from QG.Scalar.Fields.Occupation.SpatialPair

set_option autoImplicit false

variable {n : ℕ}

private def lineDistance_density (u : Sector n) (k : Shell n) : ℝ :=
  ∑ l, ‖u k l‖ ^ 2

private def lineDistance_pairWave (c : Constants) (i t : Fin n) (a b : ℕ)
    (u : Sector n) : Sector n :=
  fun k l => Guard.twoLegs c i t a b u k l

private theorem lineDistance_twoLegs_congr (c : Constants) (i t : Fin n) (hit : i ≠ t) (a b : ℕ)
    {v w : Sector n} (h : v =ᵐ[volume] w) :
    lineDistance_pairWave c i t a b v =ᵐ[volume] lineDistance_pairWave c i t a b w := by
  refine (ae_all_iff.mpr fun l : Spins n => ?_).mono fun k hk => funext hk
  have hc := shellTwoLegs_congr_ae c i t hit a b (h.mono fun k hk => congrFun hk l)
  exact hc.mono fun k hk =>
    (shellTwoLegs_eq c i t hit a b v l k).symm.trans
      (hk.trans (shellTwoLegs_eq c i t hit a b w l k))

private theorem lineDistance_form_eq (c : Constants) (j : ℕ) {u v : Sector n}
    (hout : (∫ k, Guard.outside c j k * lineDistance_density u k) =
      ∫ k, Guard.outside c j k * lineDistance_density v k)
    (hpair : ∀ (i t : Fin n), i ≠ t → ∀ a b : ℕ,
      (∫ k in guardPairPositionRegion c j i t, lineDistance_density
        (lineDistance_pairWave c i t a b u) k) =
      ∫ k in guardPairPositionRegion c j i t, lineDistance_density
        (lineDistance_pairWave c i t a b v) k) :
    Guard.distanceForm c j u = Guard.distanceForm c j v := by
  unfold Guard.distanceForm
  refine congrArg₂ (· + ·) hout ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
  by_cases hit : i ≠ t
  · simp only [ite_eq_left hit]
    apply tsum_congr
    intro p
    simp only [Guard.cellPair]
    split
    · exact congrArg (_ * ·) (hpair i t hit p.1 p.2)
    · rfl
  · simp only [ite_eq_right hit]

private theorem lineDistance_setIntegral (D : Set (Shell n)) (hD : MeasurableSet D)
    (e : Shell n ≃ᵐ Shell n) (he : MeasurePreserving e volume volume)
    (hcut : ∀ k, e k ∈ D ↔ k ∈ D) {f g : Shell n → ℝ}
    (h : f =ᵐ[volume] g ∘ e) : (∫ k in D, f k) = ∫ k in D, g k := by
  rw [← integral_indicator hD, ← integral_indicator hD, ← he.integral_comp' (D.indicator g)]
  apply integral_congr_ae
  filter_upwards [h] with k hk
  by_cases hkD : k ∈ D
  · rw [indicator_of_mem hkD, indicator_of_mem ((hcut k).mpr hkD)]
    exact hk
  · have heD : e k ∉ D := fun hmem => hkD ((hcut k).mp hmem)
    rw [indicator_of_notMem hkD, indicator_of_notMem heD]

private theorem lineDistance_leg_isometry (c : Constants) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (k : Space3) : Guard.leg c (R k) = Guard.leg c k :=
  congrArg (fun t : ℝ => rounded (c.length * t)) (R.norm_map k)

private theorem lineDistance_outside_isometry (c : Constants) (j : ℕ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell n) :
    Guard.outside c j (R ∘ k) = Guard.outside c j k := by
  simp only [Guard.outside, Function.comp_apply, lineDistance_leg_isometry]

private theorem lineDistance_sign_norm (l : Spins n) : ‖RowSign.weight l‖ = 1 := by
  rw [RowSign.weight, norm_prod]
  have h (i : Fin n) : ‖(if l i = sc then (-1 : ℂ) else 1)‖ = 1 := by
    split <;> simp
  simp only [h, Finset.prod_const_one]

private theorem lineDistance_twoLegs_mul (c : Constants) (i t : Fin n) (a b : ℕ)
    (d : Spins n → ℂ) (u : Sector n) (k : Shell n) (l : Spins n) :
    Guard.twoLegs c i t a b (fun q l => d l * u q l) k l =
      d l * Guard.twoLegs c i t a b u k l := by
  unfold Guard.twoLegs
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 1
  apply integral_congr_ae (ae_of_all _ fun p => ?_)
  split <;> simp [mul_left_comm]

/-- Scalar sign leaves the installed spatial distance form invariant in each sector. -/
theorem lineDistance_sign {c : Constants} (x : Realized c) (j n : ℕ) (v : x.H.E) :
    Guard.distanceForm c j (x.F.wave n (RadialMotion.sign.act x v)) =
      Guard.distanceForm c j (x.F.wave n v) := by
  let u := x.F.wave n v
  let w := x.F.wave n (RadialMotion.sign.act x v)
  let g : Sector n := fun k l => RowSign.weight l * u k l
  have hw : w =ᵐ[volume] g :=
    (RowSign.wave_sign x.θ.boundary.symmetry n v).mono fun k hk => funext hk
  apply lineDistance_form_eq (u := w) (v := u)
  · apply integral_congr_ae
    filter_upwards [hw] with k hk
    simp only [lineDistance_density, hk, g, norm_mul, lineDistance_sign_norm, one_mul]
  · intro i t hit a b
    apply setIntegral_congr_ae (guardPairPositionRegion_measurable c j i t)
    filter_upwards [lineDistance_twoLegs_congr c i t hit a b hw] with k hk _
    rw [lineDistance_density, hk]
    simp only [lineDistance_density, lineDistance_pairWave, g, lineDistance_twoLegs_mul,
      norm_mul, lineDistance_sign_norm, one_mul]

end QG.Scalar.Integration.RegisteredClockBlocks
