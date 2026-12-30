import QG.Scalar.Geometry.Radial.Regularity.RadialHigherTaperComm

/-! No-loss cutoff commutator for the literal frozen coefficients at any
fixed order of the physical ADM rows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open private spatialDerivative_append_word from QG.Scalar.Geometry.MassVariation.MassRayEntranceSpatialJets

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private def physicalTaperInput (w : Amp) (c : Component) (b : Option Axis)
    (l : List Axis) : Function3 :=
  match b with
  | none => spatialDerivative (velocity w c) l
  | some a => spatialDerivative (partialD (position w c) a) l

private theorem physical_taper_input_jets {w : Amp} (hw : SmoothEnergy w)
    (c : Component) (b : Option Axis) (l : List Axis) :
    SpatialLpJets 2 3 (physicalTaperInput w c b l) := by
  cases b with
  | none =>
    refine ⟨spatial_smooth (velocity_smooth_order hw c) l, fun v hv => ?_⟩
    change MemLp (spatialDerivative (spatialDerivative (velocity w c) l) v) 2 volume
    rw [spatialDerivative_append_word]
    exact (radial_velocity_word_l2 (m := l.length+3) (v ++ l)
      (by simp only [List.length_append]; omega) hw c).1
  | some a =>
    refine ⟨spatial_smooth (fun n => partialD_smooth (position_smooth_order hw c (n+1)) a) l,
      fun v hv => ?_⟩
    change MemLp (spatialDerivative (spatialDerivative (partialD (position w c) a) l) v) 2 volume
    rw [spatialDerivative_append_word]
    simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using
      (radial_position_word_l2 (m := l.length+3) (v ++ l ++ [a])
        (by simp only [List.length_append, List.length_singleton]; omega)
        (by simp only [List.length_append, List.length_singleton]; omega) hw c).1

private theorem physical_taper_input_norm {w : Amp} (hw : SmoothEnergy w)
    (c : Component) (b : Option Axis) (l : List Axis) {m : ℕ} (hl : l.length ≤ m) :
    lpNorm (physicalTaperInput w c b l) 2 volume ≤ 2 * xNorm m w := by
  cases b with
  | none => exact (radial_velocity_word_l2 l hl hw c).2
  | some a =>
    simpa only [physicalTaperInput, spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]
      using (radial_position_word_l2 (m := m) (l ++ [a]) (by simp) (by simpa using hl) hw c).2

/-- The spatial taper and multiplication by the physical row weight
commute on the full frozen row up to a uniform error at the input
order. The arbitrary word changes only the free profiles and their
norm bound. The coefficients are those of the original ADM row. -/
theorem radial_tapered_physical_row_commutator (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) :
    ∃ N ≥ (0 : ℝ), ∀ t ∈ K, ∀ χ : Space3 → ℝ, ∀ (hχM : Measurable χ)
      (hχ : ∀ k, χ k ∈ Icc 0 1), (∀ k, χ (-k) = χ k) →
      (∀ k l : Space3, ‖k‖ * |χ k - χ l| ≤ C * ‖k-l‖ ∧
        ‖l‖ * |χ k - χ l| ≤ C * ‖k-l‖) →
      ∀ {m : ℕ} {w : Amp}, SmoothEnergy w →
      ∀ (c : Component) (b : Option Axis) (l : List Axis), l.length ≤ m →
      ∀ (F R : PhysicalL2), ‖R‖ ≤ B * xNorm m w →
      (⇑F =ᵐ[volume] fun x => R x + (match b with
        | none => ∑ k, ((A.a t).2.2 k x *
              partialD (spatialDerivative (velocity w c) l) k x +
            radialPrincipalWeight A t x c (some k) *
              partialD (spatialDerivative (partialD (position w c) k) l) k x)
        | some a => radialPrincipalWeight A t x c none *
              partialD (spatialDerivative (velocity w c) l) a x +
            ∑ k, (A.a t).2.2 k x *
              partialD (spatialDerivative (partialD (position w c) a) l) k x)) →
      ∀ (hW : AEStronglyMeasurable (fun x => radialPrincipalWeight A t x c b) volume) {D : ℝ}
        (hD : ∀ᵐ x ∂volume, ‖radialPrincipalWeight A t x c b‖ ≤ D),
      let Q := radialPhysicalTaper hχM hχ
      let H := radialSpatialWeight hW hD
      ‖(Q ∘L H - H ∘L Q) F‖ ≤ (1 + D) * N * xNorm m w := by
  obtain ⟨D₀,hD₀,hJets⟩ := radial_principal_coefficient_jets_on_compact A hK
  obtain ⟨D₁,hD₁,hSpectrum⟩ := radial_principal_weight_hermitian_spectra_on_compact A hK
  let I := (Fintype.card (Bool × Axis) : ℝ)
  let G := ‖(radialAngularFactor : ℂ)‖ * C * D₁
  let N := 2*B + I * ((G+2) * (2*D₀))
  refine ⟨N, by dsimp only [N,I,G]; positivity, fun t ht χ hχM hχ hEven hSymbol
    m w hw c b l hl F R hR hF hW D hD => ?_⟩
  obtain ⟨d,hd,hd₁,hdS,hdRep,hdP,hdB⟩ := hSpectrum t ht c b
  have hSpec : ∀ᵐ x ∂volume, radialPrincipalWeight A t x c b = 1 + inverseReal d x :=
    .of_forall fun x => by linarith only [congrFun hdRep x]
  let p (j : Bool × Axis) : Function3 :=
    if j.1 then (A.a t).2.2 j.2
    else match b with
      | none => fun x => radialPrincipalWeight A t x c (some j.2)
      | some a => if j.2 = a then (fun x => radialPrincipalWeight A t x c none) else 0
  let q (j : Bool × Axis) := if j.1 then b else if b.isNone then some j.2 else none
  let u (j : Bool × Axis) := physicalTaperInput w c (q j) l
  have hp (j : Bool × Axis) : RadialCoefficientJets D₀ (p j) := by
    obtain ⟨d,k⟩ := j
    cases d with
    | true => exact (hJets t ht).1 k
    | false =>
      cases b with
      | none => exact (hJets t ht).2 c (some k)
      | some a =>
        by_cases h : k = a
        · simpa only [p, Bool.false_eq_true, ite_false, h, ite_true] using (hJets t ht).2 c none
        · simpa only [p, Bool.false_eq_true, ite_false, h] using
            (show RadialCoefficientJets D₀ (0 : Function3) from
              ⟨fun _ => contDiff_const, fun _ _ _ => by simpa [spatialDerivative_zero] using hD₀⟩)
  have hu (j : Bool × Axis) : SpatialLpJets 2 3 (u j) := physical_taper_input_jets hw c (q j) l
  have hU (j : Bool × Axis) : ‖(hu j).value.toLp (u j)‖ ≤ 2 * xNorm m w := by
    rw [Lp.norm_toLp]
    exact physical_taper_input_norm hw c (q j) l hl
  have hEq : ⇑F =ᵐ[volume] fun x => R x + ∑ j : Bool × Axis, p j x * partialD (u j) j.2 x := by
    filter_upwards [hF] with x hx
    rw [hx]
    congr 1
    cases b with
    | none =>
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, p, u, q, ite_true, Bool.false_eq_true,
        ite_false, Option.isNone_none, physicalTaperInput, Finset.sum_add_distrib, add_comm]
    | some a =>
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, p, u, q, ite_true, Bool.false_eq_true,
        ite_false, Option.isNone_some, physicalTaperInput, Pi.zero_apply, ite_apply, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a), add_comm]
  have hComm := radial_taper_commutator_finite_row hχM hχ hEven hC hSymbol hW hD
    hd hd₁ hdS hdP hSpec F R Prod.snd p u hD₀ hp hu hU hEq
  obtain ⟨x,hx⟩ := hD.exists
  have hDn : 0 ≤ D := (norm_nonneg _).trans hx
  let J := ‖(radialAngularFactor : ℂ)‖ * C
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hSpectral : J * lpNorm (fun k => ‖k‖ * ‖d k‖) 1 volume + 2*D ≤ (1+D) * (G+2) := by
    refine (add_le_add (mul_le_mul_of_nonneg_left hdB hJ) le_rfl).trans ?_
    change G + 2*D ≤ (1+D) * (G+2)
    nlinarith only [mul_nonneg hDn hG]
  refine hComm.trans ?_
  calc
    _ ≤ (2*D) * (B*xNorm m w) + I * ((1+D) * (G+2) * (D₀ * (2*xNorm m w))) :=
      add_le_add (mul_le_mul_of_nonneg_left hR (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSpectral
          (by positivity [xNorm_nonneg m w])) (by dsimp only [I]; positivity))
    _ ≤ (2*(1+D)) * (B*xNorm m w) + I * ((1+D) * (G+2) * (D₀ * (2*xNorm m w))) := by
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [])
        (mul_nonneg hB (xNorm_nonneg m w))) le_rfl
    _ = _ := by dsimp only [N]; ring

end QG.Scalar.Geometry.Dirichlet
