import QG.Scalar.Integration.ClockCoordinates.RegisteredLineDistanceSign
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate

/-! Conjugate reflection of the ordered distance form. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH QG.Scalar.Binding Fields Scattering
open private lineDistance_density lineDistance_pairWave lineDistance_twoLegs_congr
  lineDistance_form_eq lineDistance_setIntegral lineDistance_leg_isometry
  lineDistance_outside_isometry from QG.Scalar.Integration.ClockCoordinates.RegisteredLineDistanceSign
open private shell_neg_measurePreserving from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate

set_option autoImplicit false

variable {n : ℕ}

private def lineDistance_taggedLeg (i t : Fin n) (A B : Space3 ≃ᵐ Space3) (l : Fin n) :
    Space3 ≃ᵐ Space3 :=
  if l = i ∨ l = t then A else B

private def lineDistance_taggedEquiv (i t : Fin n) (A B : Space3 ≃ᵐ Space3) :
    Shell n ≃ᵐ Shell n where
  toEquiv := Equiv.piCongrRight fun l => (lineDistance_taggedLeg i t A B l).toEquiv
  measurable_toFun := Measurable.of_eval fun l =>
    (lineDistance_taggedLeg i t A B l).measurable.comp (measurable_pi_apply l)
  measurable_invFun := Measurable.of_eval fun l =>
    (lineDistance_taggedLeg i t A B l).symm.measurable.comp (measurable_pi_apply l)

private theorem lineDistance_tagged_apply (i t : Fin n) (A B : Space3 ≃ᵐ Space3)
    (k : Shell n) (l : Fin n) :
    lineDistance_taggedEquiv i t A B k l = lineDistance_taggedLeg i t A B l (k l) := rfl

private theorem lineDistance_tagged_measure (i t : Fin n) (A B : Space3 ≃ᵐ Space3)
    (hA : MeasurePreserving A volume volume) (hB : MeasurePreserving B volume volume) :
    MeasurePreserving (lineDistance_taggedEquiv i t A B) volume volume := by
  change MeasurePreserving (fun (k : Shell n) l => lineDistance_taggedLeg i t A B l (k l))
    volume volume
  apply volume_preserving_pi
  intro l
  unfold lineDistance_taggedLeg
  split
  · exact hA
  · exact hB

private def lineDistance_kernel (c : Constants) (i t : Fin n) (a b : ℕ)
    (u : Sector n) (k : Shell n) (l : Spins n) (p : Space3 × Space3) : ℂ :=
  if Guard.leg c p.1 = Guard.cellEnergy a ∧ Guard.leg c p.2 = Guard.cellEnergy b then
    cis (⟪p.1, k i⟫_ℝ + ⟪p.2, k t⟫_ℝ) * u (Function.update (Function.update k i p.1) t p.2) l
  else 0

private def lineDistance_mateEquiv (i t : Fin n) : Shell n ≃ᵐ Shell n :=
  lineDistance_taggedEquiv i t (MeasurableEquiv.refl _) (MeasurableEquiv.neg _)

private theorem lineDistance_mate_tag (i t : Fin n) (k : Shell n) :
    lineDistance_mateEquiv i t k i = k i ∧ lineDistance_mateEquiv i t k t = k t := by
  simp [lineDistance_mateEquiv, lineDistance_tagged_apply, lineDistance_taggedLeg]

private theorem lineDistance_mate_replace (i t : Fin n) (k : Shell n) (p : Space3 × Space3) :
    -(Function.update (Function.update k i p.1) t p.2) =
      Function.update (Function.update (lineDistance_mateEquiv i t k) i (-p.1)) t (-p.2) := by
  funext l
  by_cases ht : l = t
  · subst l
    simp
  by_cases hi : l = i
  · subst l
    simp [Function.update_of_ne ht]
  · simp [lineDistance_mateEquiv, lineDistance_tagged_apply, lineDistance_taggedLeg, hi, ht]

private theorem lineDistance_cis_conj (q : ℝ) : conj (cis (-q)) = cis q := by
  simp [cis, ← Complex.exp_conj, Complex.ofReal_neg, mul_neg, neg_mul]

private theorem lineDistance_twoLegs_mate (c : Constants) (i t : Fin n) (a b : ℕ)
    (u : Sector n) (k : Shell n) (l : Spins n) :
    Guard.twoLegs c i t a b (fun q l => conj (u (-q) l)) k l =
      conj (Guard.twoLegs c i t a b u (lineDistance_mateEquiv i t k) l) := by
  let e := (MeasurableEquiv.neg Space3).prodCongr (MeasurableEquiv.neg Space3)
  have he : MeasurePreserving e volume volume :=
    (Measure.measurePreserving_neg (volume : Measure Space3)).prod
      (Measure.measurePreserving_neg (volume : Measure Space3))
  let f := lineDistance_kernel c i t a b u (lineDistance_mateEquiv i t k) l
  have hk : lineDistance_kernel c i t a b (fun q l => conj (u (-q) l)) k l =
      fun p => conj (f (e p)) := by
    funext p
    have hleg (q : Space3) : Guard.leg c (-q) = Guard.leg c q :=
      lineDistance_leg_isometry c (LinearIsometryEquiv.neg ℝ) q
    have ⟨hi, ht⟩ := lineDistance_mate_tag i t k
    have he₁ : (e p).1 = -p.1 := rfl
    have he₂ : (e p).2 = -p.2 := rfl
    simp only [f, lineDistance_kernel, he₁, he₂, hleg, hi, ht]
    split
    · rw [map_mul, inner_neg_left, inner_neg_left, ← neg_add,
        lineDistance_cis_conj, lineDistance_mate_replace]
    · exact (map_zero _).symm
  change (∫ p, lineDistance_kernel c i t a b (fun q l => conj (u (-q) l)) k l p) /
      (2 * Real.pi)^3 = conj ((∫ p, f p) / (2 * Real.pi)^3)
  rw [hk, integral_conj, he.integral_comp' f, map_div₀]
  simp only [map_pow, map_mul, map_ofNat, Complex.conj_ofReal]

/-- The Fock mate preserves the distance form, reflecting the spectator
momenta while leaving both tagged positions fixed in the position cut. -/
theorem lineDistance_mate {c : Constants} (x : Realized c) (j n : ℕ) (v : x.H.E) :
    Guard.distanceForm c j (x.F.wave n (RadialMotion.mate.act x v)) =
      Guard.distanceForm c j (x.F.wave n v) := by
  let u := x.F.wave n v
  let w := x.F.wave n (RadialMotion.mate.act x v)
  let g : Sector n := fun k l => conj (u (-k) l)
  have hw : w =ᵐ[volume] g := vacancyFock_wave_mate x.F x.θ.boundary.symmetry v n
  apply lineDistance_form_eq (u := w) (v := u)
  · let e := MeasurableEquiv.neg (Shell n)
    have he : MeasurePreserving e volume volume := shell_neg_measurePreserving n
    let f (k : Shell n) := Guard.outside c j k * lineDistance_density u k
    change (∫ k, Guard.outside c j k * lineDistance_density w k) = ∫ k, f k
    rw [← he.integral_comp' f]
    apply integral_congr_ae
    filter_upwards [hw] with k hk
    have hout : Guard.outside c j (-k) = Guard.outside c j k :=
      lineDistance_outside_isometry c j (LinearIsometryEquiv.neg ℝ) k
    change Guard.outside c j k * lineDistance_density w k = f (-k)
    simp only [lineDistance_density, hk, g, f, hout, Complex.norm_conj]
  · intro i t hit a b
    let e := lineDistance_mateEquiv i t
    have he : MeasurePreserving e volume volume :=
      lineDistance_tagged_measure i t _ _ (MeasurePreserving.id volume)
        (Measure.measurePreserving_neg volume)
    apply lineDistance_setIntegral _ (guardPairPositionRegion_measurable c j i t) e he
    · intro k
      have ⟨hi, ht⟩ := lineDistance_mate_tag i t k
      change c.length * (r j)^(5/4 : ℝ) < ‖e k i - e k t‖ ↔
        c.length * (r j)^(5/4 : ℝ) < ‖k i - k t‖
      exact (congrArg₂ (fun q p : Space3 => c.length * (r j)^(5/4 : ℝ) < ‖q - p‖) hi ht).to_iff
    · filter_upwards [lineDistance_twoLegs_congr c i t hit a b hw] with k hk
      change lineDistance_density (lineDistance_pairWave c i t a b w) k =
        lineDistance_density (lineDistance_pairWave c i t a b u) (e k)
      rw [lineDistance_density, hk]
      simp only [lineDistance_density, lineDistance_pairWave, g, e, lineDistance_twoLegs_mate,
        Complex.norm_conj]

end QG.Scalar.Integration.RegisteredClockBlocks
