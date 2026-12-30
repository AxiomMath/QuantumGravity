import QG.Scalar.Integration.ClockCoordinates.RegisteredLineDistanceMate
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight

/-! A spatial character shifts the two tagged positions by the same vector. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Recognition QG.Scalar.Binding Fields Scattering
open private lineDistance_density lineDistance_pairWave lineDistance_twoLegs_congr
  lineDistance_form_eq lineDistance_setIntegral from QG.Scalar.Integration.ClockCoordinates.RegisteredLineDistanceSign
open private lineDistance_taggedEquiv lineDistance_taggedLeg lineDistance_tagged_apply
  lineDistance_tagged_measure lineDistance_kernel from QG.Scalar.Integration.ClockCoordinates.RegisteredLineDistanceMate
open private wave_bounded from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight

set_option autoImplicit false

variable {n : ℕ}

private def lineDistance_shift (i t : Fin n) (y : Space3) : Shell n ≃ᵐ Shell n :=
  lineDistance_taggedEquiv i t (MeasurableEquiv.addRight (-y)) (MeasurableEquiv.refl _)

private theorem lineDistance_shift_tag (i t : Fin n) (y : Space3) (k : Shell n) :
    lineDistance_shift i t y k i = k i - y ∧ lineDistance_shift i t y k t = k t - y := by
  simp [lineDistance_shift, lineDistance_tagged_apply, lineDistance_taggedLeg, sub_eq_add_neg]

private def lineDistance_replace (i t : Fin n) (k : Shell n) (p : Space3 × Space3) : Shell n :=
  Function.update (Function.update k i p.1) t p.2

private theorem lineDistance_shift_replace (i t : Fin n) (y : Space3) (k : Shell n)
    (p : Space3 × Space3) :
    lineDistance_replace i t (lineDistance_shift i t y k) p = lineDistance_replace i t k p := by
  funext l
  by_cases ht : l = t
  · subst l
    simp [lineDistance_replace]
  by_cases hi : l = i
  · subst l
    simp [lineDistance_replace, Function.update_of_ne ht]
  · simp [lineDistance_replace, lineDistance_shift, lineDistance_tagged_apply, lineDistance_taggedLeg, hi, ht]

private theorem lineDistance_replace_sum (i t : Fin n) (hit : i ≠ t) (k : Shell n)
    (p : Space3 × Space3) :
    (∑ l, lineDistance_replace i t k p l) =
      (∑ l, lineDistance_replace i t k (0, 0) l) + p.1 + p.2 := by
  have hl (l : Fin n) : lineDistance_replace i t k p l =
      lineDistance_replace i t k (0, 0) l + (if l = i then p.1 else 0) +
        (if l = t then p.2 else 0) := by
    by_cases ht : l = t
    · subst l
      simp [lineDistance_replace, hit.symm]
    by_cases hi : l = i
    · subst l
      simp [lineDistance_replace, ht]
    · simp [lineDistance_replace, hi, ht]
  simp only [hl, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private def lineDistance_phase (y : Space3) (k : Shell n) : ℂ :=
  cis (-⟪y, ∑ l, k l⟫_ℝ)

private theorem lineDistance_character (c : Constants) (y : Space3) (k : Shell n) :
    character c.hbar (0, y) (freeTotal c.hbar k) = lineDistance_phase y k := by
  rw [character, freeTotal_space, zero_mul, zero_sub, ← Finset.smul_sum,
    real_inner_smul_right, ← mul_neg, mul_div_cancel_left₀ _ c.quantum.ne']
  rfl

private theorem lineDistance_cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem lineDistance_twoLegs_spatial (c : Constants) (i t : Fin n) (hit : i ≠ t)
    (a b : ℕ) (y : Space3) (u : Sector n) (k : Shell n) (l : Spins n) :
    Guard.twoLegs c i t a b (fun q l => lineDistance_phase y q * u q l) k l =
      lineDistance_phase y (lineDistance_replace i t k (0, 0)) *
        Guard.twoLegs c i t a b u (lineDistance_shift i t y k) l := by
  let e := lineDistance_shift i t y
  let z := lineDistance_phase y (lineDistance_replace i t k (0, 0))
  have he : lineDistance_kernel c i t a b (fun q l => lineDistance_phase y q * u q l) k l =
      fun p => z * lineDistance_kernel c i t a b u (e k) l p := by
    funext p
    unfold lineDistance_kernel
    split
    · change cis (⟪p.1, k i⟫_ℝ + ⟪p.2, k t⟫_ℝ) *
          (lineDistance_phase y (lineDistance_replace i t k p) * u (lineDistance_replace i t k p) l) =
        z * (cis (⟪p.1, e k i⟫_ℝ + ⟪p.2, e k t⟫_ℝ) * u (lineDistance_replace i t (e k) p) l)
      have ⟨hi, ht⟩ := lineDistance_shift_tag i t y k
      rw [show e k i = k i - y from hi, show e k t = k t - y from ht,
        lineDistance_shift_replace i t y, ← mul_assoc, ← mul_assoc]
      congr 1
      unfold z lineDistance_phase
      rw [← lineDistance_cis_add, ← lineDistance_cis_add, lineDistance_replace_sum i t hit]
      congr 1
      rw [inner_add_right, inner_add_right, inner_sub_right, inner_sub_right,
        real_inner_comm y p.1, real_inner_comm y p.2]
      ring
    · simp
  change (∫ p, lineDistance_kernel c i t a b (fun q l => lineDistance_phase y q * u q l) k l p) /
      (2 * Real.pi)^3 = z * ((∫ p, lineDistance_kernel c i t a b u (e k) l p) / (2 * Real.pi)^3)
  rw [he, integral_const_mul, mul_div_assoc]

private theorem lineDistance_phase_norm (y : Space3) (k : Shell n) : ‖lineDistance_phase y k‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

/-- Spatial translation preserves the ordered distance form. The tagged
positions both move by `-y` and the spectator character has modulus one. -/
theorem lineDistance_spatial {c : Constants} (x : Realized c) (y : Space3) (j n : ℕ) (v : x.H.E) :
    Guard.distanceForm c j (x.F.wave n ((RadialMotion.spatial y).act x v)) =
      Guard.distanceForm c j (x.F.wave n v) := by
  let u := x.F.wave n v
  let w := x.F.wave n ((RadialMotion.spatial y).act x v)
  let g : Sector n := fun k l => lineDistance_phase y k * u k l
  have hw : w =ᵐ[volume] g := by
    filter_upwards [wave_bounded x (charBB c.hbar (0,y)) n v] with k hk
    exact hk.trans (by rw [lineDistance_character]; rfl)
  apply lineDistance_form_eq (u := w) (v := u)
  · apply integral_congr_ae
    filter_upwards [hw] with k hk
    simp only [lineDistance_density, hk, g, norm_mul, lineDistance_phase_norm, one_mul]
  · intro i t hit a b
    let e := lineDistance_shift i t y
    have he : MeasurePreserving e volume volume :=
      lineDistance_tagged_measure i t _ _ (measurePreserving_add_right volume (-y))
        (MeasurePreserving.id volume)
    apply lineDistance_setIntegral _ (guardPairPositionRegion_measurable c j i t) e he
    · intro k
      have ⟨hi, ht⟩ := lineDistance_shift_tag i t y k
      change c.length * (r j)^(5/4 : ℝ) < ‖e k i - e k t‖ ↔
        c.length * (r j)^(5/4 : ℝ) < ‖k i - k t‖
      rw [show e k i = k i - y from hi, show e k t = k t - y from ht, sub_sub_sub_cancel_right]
    · filter_upwards [lineDistance_twoLegs_congr c i t hit a b hw] with k hk
      change lineDistance_density (lineDistance_pairWave c i t a b w) k =
        lineDistance_density (lineDistance_pairWave c i t a b u) (e k)
      rw [lineDistance_density, hk]
      simp only [lineDistance_density, lineDistance_pairWave, g, e, lineDistance_twoLegs_spatial c i t hit,
        norm_mul, lineDistance_phase_norm, one_mul]

end QG.Scalar.Integration.RegisteredClockBlocks
