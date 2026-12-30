import QG.Scalar.Integration.ClockCoordinates.RegisteredLineDistanceMate
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation

/-! The ordered distance form is invariant under a rest-fixing rotation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate ENNReal

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH QG.Scalar.Binding Fields Scattering BindingSourceRotation BindingInternalRotation
open private lineDistance_density lineDistance_pairWave lineDistance_form_eq lineDistance_setIntegral
  lineDistance_leg_isometry lineDistance_outside_isometry from QG.Scalar.Integration.ClockCoordinates.RegisteredLineDistanceSign
open private lineDistance_kernel from QG.Scalar.Integration.ClockCoordinates.RegisteredLineDistanceMate
open private spin_inner from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation

set_option autoImplicit false

variable {n : ℕ}

private theorem lineDistance_spin_norm (G : VacancySO3) (u : Spins n → ℂ) :
    (∑ σ, ‖spinMix (spatial G) u σ‖ ^ 2) = ∑ σ, ‖u σ‖ ^ 2 := by
  have h := spin_inner G u u
  change (∑ σ, ⟪spinMix (spatial G) u σ, spinMix (spatial G) u σ⟫_ℂ) =
    ∑ σ, ⟪u σ, u σ⟫_ℂ at h
  simpa only [Complex.re_sum, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re] using congrArg Complex.re h

private theorem lineDistance_rotate_replace (R : Space3 ≃ₗᵢ[ℝ] Space3) (i t : Fin n)
    (k : Shell n) (p : Space3 × Space3) :
    vacancyShellIsometry R n (Function.update (Function.update k i p.1) t p.2) =
      Function.update (Function.update (vacancyShellIsometry R n k) i (R p.1)) t (R p.2) := by
  funext l
  by_cases ht : l = t
  · subst l
    simp only [vacancyShellIsometry_apply, Function.update_self]
  by_cases hi : l = i
  · subst l
    simp only [vacancyShellIsometry_apply, Function.update_of_ne ht, Function.update_self]
  · simp only [vacancyShellIsometry_apply, Function.update_of_ne ht, Function.update_of_ne hi]

private theorem lineDistance_twoLegs_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (c : Constants) (i t : Fin n) (a b : ℕ) (u : Sector n) (k : Shell n) (l : Spins n) :
    Guard.twoLegs c i t a b (fun q => u (vacancyShellIsometry R n q)) k l =
      Guard.twoLegs c i t a b u (vacancyShellIsometry R n k) l := by
  let e := R.toHomeomorph.toMeasurableEquiv.prodCongr R.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e volume volume := R.measurePreserving.prod R.measurePreserving
  let f := lineDistance_kernel c i t a b u (vacancyShellIsometry R n k) l
  have hk : lineDistance_kernel c i t a b (fun q => u (vacancyShellIsometry R n q)) k l = f ∘ e := by
    funext p
    have he₁ : (e p).1 = R p.1 := rfl
    have he₂ : (e p).2 = R p.2 := rfl
    simp only [f, Function.comp_apply, lineDistance_kernel, he₁, he₂,
      lineDistance_leg_isometry, vacancyShellIsometry_apply R k, R.inner_map_map,
      lineDistance_rotate_replace]
  change (∫ p, lineDistance_kernel c i t a b (fun q => u (vacancyShellIsometry R n q)) k l p) /
      (2 * Real.pi)^3 = (∫ p, f p) / (2 * Real.pi)^3
  rw [hk]
  exact congrArg (fun z : ℂ => z / (2 * Real.pi)^3) (he.integral_comp' f)

private theorem lineDistance_twoLegs_mix (c : Constants) (i t : Fin n) (hit : i ≠ t)
    (a b : ℕ) (R : Space3 ≃ₗᵢ[ℝ] Space3) {u w : Sector n}
    (hu : ∀ l, MemLp (fun k => u k l) 2 volume)
    (hw : ∀ l, MemLp (fun k => w k l) 2 volume)
    (hmix : w =ᵐ[volume] fun k => spinMix R (u k)) :
    lineDistance_pairWave c i t a b w =ᵐ[volume]
      fun k => spinMix R (lineDistance_pairWave c i t a b u k) := by
  refine (ae_all_iff.mpr fun σ : Spins n => ?_).mono fun k hk => funext hk
  let T := guardTwoLegsOp c i t hit a b
  let U (l : Spins n) := (hu l).toLp (fun k => u k l)
  let W := (hw σ).toLp (fun k => w k σ)
  let coef (l : Spins n) := spinWeight R σ l
  have hU (l : Spins n) : ((coef l • U l : GuardShellL2 n) : Shell n → ℂ) =ᵐ[volume]
      fun k => coef l * u k l :=
    (Lp.coeFn_smul (coef l) (U l)).trans
      ((hu l).coeFn_toLp.mono fun k hk => congrArg (coef l * ·) hk)
  have hW : W = ∑ l, coef l • U l := by
    apply Lp.ext
    filter_upwards [(hw σ).coeFn_toLp, Lp.coeFn_finsetSum Finset.univ (fun l => coef l • U l),
      ae_all_iff.mpr hU, hmix] with k hw' hsum hu' hm
    rw [hw', hm, hsum]
    simp only [spinMix, Finset.sum_apply, hu', coef]
  have hMap : T W = ∑ l, coef l • T (U l) := by rw [hW, map_sum]; simp only [map_smul]
  have hTU (l : Spins n) : ((coef l • T (U l) : GuardShellL2 n) : Shell n → ℂ) =ᵐ[volume]
      fun k => coef l * Guard.twoLegs c i t a b u k l :=
    (Lp.coeFn_smul (coef l) (T (U l))).trans
      ((guardTwoLegsOp_apply_toLp_ae c i t hit a b u l (hu l)).mono
        fun k hk => congrArg (coef l * ·) hk)
  filter_upwards [guardTwoLegsOp_apply_toLp_ae c i t hit a b w σ (hw σ),
    Lp.coeFn_finsetSum Finset.univ (fun l => coef l • T (U l)), ae_all_iff.mpr hTU]
    with k hTw hsum hu'
  change Guard.twoLegs c i t a b w k σ = spinMix R (fun l => Guard.twoLegs c i t a b u k l) σ
  change T W k = Guard.twoLegs c i t a b w k σ at hTw
  rw [← hTw, hMap, hsum]
  simp only [spinMix, Finset.sum_apply, hu', coef]

/-- A rest-fixing Lorentz rotation preserves the actual distance form,
including the spin sum after both tagged Fourier transforms. -/
theorem lineDistance_rotation {c : Constants} (x : Realized c) (A : Lorentz)
    (hA : A.L (1,0) = (1,0)) (j n : ℕ) (v : x.H.E) :
    Guard.distanceForm c j (x.F.wave n ((RadialMotion.rotate A hA).act x v)) =
      Guard.distanceForm c j (x.F.wave n v) := by
  let G := vacancySpatialRotationMatrix (vacancyLorentzRotation A hA)
  let R := (vacancyLorentzRotation A hA).val
  let e := (vacancyShellIsometry R.symm n).toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e volume volume := vacancyShellIsometry_measurePreserving R.symm n
  let u := x.F.wave n v
  let w := x.F.wave n ((RadialMotion.rotate A hA).act x v)
  let u' : Sector n := u ∘ e
  have hR : spatial G = R := spatial_rotationMatrix _
  have hw : w =ᵐ[volume] fun k => spinMix R (u' k) :=
    (wave_boost_rest x.F A hA n v).mono fun k hk => funext hk
  have hNorm (f : Spins n → ℂ) : (∑ l, ‖spinMix R f l‖ ^ 2) = ∑ l, ‖f l‖ ^ 2 := by
    rw [← hR]
    exact lineDistance_spin_norm G f
  apply lineDistance_form_eq (u := w) (v := u)
  · let f (k : Shell n) := Guard.outside c j k * lineDistance_density u k
    change (∫ k, Guard.outside c j k * lineDistance_density w k) = ∫ k, f k
    rw [← he.integral_comp' f]
    apply integral_congr_ae
    filter_upwards [hw] with k hk
    have hout : Guard.outside c j (e k) = Guard.outside c j k :=
      lineDistance_outside_isometry c j R.symm k
    simp only [lineDistance_density, hk, hNorm, f, u', hout, Function.comp_apply]
  · intro i t hit a b
    have hu' (l : Spins n) : MemLp (fun k => u' k l) 2 volume :=
      ((x.F.valid n v).1 l).comp_measurePreserving he
    have heq := lineDistance_twoLegs_mix c i t hit a b R hu'
      (x.F.valid n ((RadialMotion.rotate A hA).act x v)).1 hw
    apply lineDistance_setIntegral _ (guardPairPositionRegion_measurable c j i t) e he
    · intro k
      change c.length * (r j)^(5/4 : ℝ) < ‖R.symm (k i) - R.symm (k t)‖ ↔
        c.length * (r j)^(5/4 : ℝ) < ‖k i - k t‖
      rw [← R.symm.map_sub, R.symm.norm_map]
    · filter_upwards [heq] with k hk
      change lineDistance_density (lineDistance_pairWave c i t a b w) k =
        lineDistance_density (lineDistance_pairWave c i t a b u) (e k)
      rw [lineDistance_density, hk, hNorm]
      simp only [lineDistance_density, lineDistance_pairWave]
      exact Finset.sum_congr rfl fun l _ => congrArg (fun z : ℂ => ‖z‖ ^ 2)
        (lineDistance_twoLegs_rotate R.symm c i t a b u k l)

end QG.Scalar.Integration.RegisteredClockBlocks
