import QG.Scalar.Geometry.Radial.Evolution.RadialLinearNativeRow
import QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorPrices
import QG.Scalar.Geometry.Radial.Evolution.RadialPrincipalConjugation

/-! The two selected scalar generator rows in the order-six principal
matrix, conditional on their uncommuted phase-rate identification. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open private rawRadialProfileSix from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private def scalarField (y : Amp) (a : Option Axis) : Function3 :=
  match a with
  | none => velocity y sc
  | some k => partialD (position y sc) k

private def scalarPrincipal (t : ℝ) (a : Option Axis) (j : Axis × Option Axis) : Function3 :=
  fun x => if a = j.2 then (A.a t).2.2 j.1 x
    else if (a = none ∧ j.2 = some j.1) ∨ (j.2 = none ∧ a = some j.1) then
      radialPrincipalWeight A t x sc j.2 else 0

private theorem scalar_principal_row (t : ℝ) (y : Amp) (a : Option Axis)
    (l : RadialSpatialWordSix) (x : Space3) :
    (∑ k, ∑ j, radialRawPrincipalSix A t k x ((l, sc), a) j *
      partialD (rawRadialProfileSix y j) k x) =
    ∑ j : Axis × Option Axis, scalarPrincipal (A := A) t a j x *
      partialD (spatialDerivative (scalarField y j.2) (List.ofFn l.2)) j.1 x := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (l, sc)]
  · simp [radialRawPrincipalSix, scalarPrincipal, rawRadialProfileSix, scalarField]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro o _
    simp [radialRawPrincipalSix, Ne.symm hj]
  · simp

private def scalarGenerator (r : SelectedScalarDirection A K C) (a : Option Axis)
    (s : ℝ) : Function3 :=
  match a with
  | none => fun x => (r.gen s x).pi
  | some k => partialD (fun x => (r.gen s x).phi) k

private theorem scalar_selected_rate (hK : IsCompact K) (hC : 0 ≤ C) (a : Option Axis) :
    ∃ D ≥ (0 : ℝ), ∀ r : SelectedScalarDirection A K C, ∃ d : Function3,
      RadialRateJets (D * r.weight) d ∧
      ∀ x, HasDerivAt (fun s => scalarGenerator r a s x)
        (d x + ∑ j : Axis × Option Axis,
          scalarPrincipal (A := A) r.t a j x * partialD (scalarField r.w j.2) j.1 x) 0 := by
  cases a with
  | none =>
    obtain ⟨D, hD, d, hd⟩ := SelectedScalarDirection.gen_scalar_momentum_priced (A := A) hK hC
    refine ⟨D, hD, fun r => ⟨d r, (hd r).1, fun x => ?_⟩⟩
    have he (k : Axis) : (∑ j : Option Axis,
        scalarPrincipal (A := A) r.t none (k,j) x * partialD (scalarField r.w j) k x) =
        radialPrincipalWeight A r.t x sc (some k) *
          partialD (partialD (position r.w sc) k) k x + (A.a r.t).2.2 k x *
          partialD (velocity r.w sc) k x := by
      rw [Fintype.sum_option, Finset.sum_eq_single k]
      · simp [scalarPrincipal, scalarField, add_comm]
      · intro i _ hi
        simp [scalarPrincipal, hi]
      · simp
    simpa only [scalarGenerator, Fintype.sum_prod_type, he] using (hd r).2 x
  | some a =>
    obtain ⟨D, hD, d, hd⟩ := SelectedScalarDirection.gen_scalar_config_priced (A := A) hK hC a
    refine ⟨D, hD, fun r => ⟨d r, (hd r).1, fun x => ?_⟩⟩
    have he (k : Axis) : (∑ j : Option Axis,
        scalarPrincipal (A := A) r.t (some a) (k,j) x * partialD (scalarField r.w j) k x) =
        ((if k = a then radialPrincipalWeight A r.t x sc none *
          partialD (velocity r.w sc) a x else 0) + (A.a r.t).2.2 k x *
          partialD (partialD (position r.w sc) a) k x) := by
      rw [Fintype.sum_option, Finset.sum_eq_single a]
      · by_cases hk : k = a
        · subst k
          simp [scalarPrincipal, scalarField]
        · simp [scalarPrincipal, scalarField, hk, Ne.symm hk]
      · intro i _ hi
        simp [scalarPrincipal, Ne.symm hi]
      · simp
    rw [Fintype.sum_prod_type]
    simp_rw [he, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a), ← add_assoc]
    exact (hd r).2 x

/-- The complete native scalar derivative, when identified at order zero,
gives a relative scalar remainder for every word on the same ray. -/
theorem radial_linear_scalar_raw_price (hK : IsCompact K) (hC : 0 ≤ C) (a : Option Axis) :
    ∃ B ≥ (0 : ℝ), ∀ (r : SelectedScalarDirection A K C) (F : Phase),
      (∀ (N : Function3) (hN : MemLp N 2 volume),
        (∀ x, HasDerivAt (fun s => scalarGenerator r a s x) (N x) 0) →
        radialLinearWord F sc a [] (by simp) = hN.toLp N) →
      ∀ (l : RadialSpatialWordSix), ∃ R : RadialLinearL2, ‖R‖ ≤ B * r.weight ∧
        ⇑(radialLinearWord F sc a (List.ofFn l.2)
          (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ l.1.isLt)) =ᵐ[volume] fun x =>
          R x + ∑ k, ∑ j, radialRawPrincipalSix A r.t k x ((l, sc), a) j *
            partialD (rawRadialProfileSix r.w j) k x := by
  obtain ⟨B, hB, hCoef⟩ := radial_principal_coefficient_jets_on_compact A hK
  obtain ⟨D, hD, hRate⟩ := scalar_selected_rate (A := A) hK hC a
  refine ⟨D + (Fintype.card (Axis × Option Axis) : ℝ) * (128 * B), by positivity,
    fun r F hZero l => ?_⟩
  obtain ⟨d, hd, hd'⟩ := hRate r
  have hc (j : Axis × Option Axis) : RadialCoefficientJets B (scalarPrincipal (A := A) r.t a j) := by
    by_cases h : a = j.2
    · rw [show scalarPrincipal (A := A) r.t a j = (A.a r.t).2.2 j.1 from
        funext fun x => by simp [scalarPrincipal, h]]
      exact (hCoef r.t r.ht).1 j.1
    by_cases h' : (a = none ∧ j.2 = some j.1) ∨ (j.2 = none ∧ a = some j.1)
    · rw [show scalarPrincipal (A := A) r.t a j =
          (fun x => radialPrincipalWeight A r.t x sc j.2) from
        funext fun x => by simp [scalarPrincipal, h, h']]
      exact (hCoef r.t r.ht).2 sc j.2
    · rw [show scalarPrincipal (A := A) r.t a j = 0 from
        funext fun x => by simp [scalarPrincipal, h, h']]
      exact ⟨fun _ => contDiff_const, fun w _ x => by
        simpa only [spatialDerivative_zero, Pi.zero_apply, norm_zero] using hB⟩
  have hField (m : ℕ) (b : Option Axis) (w : List Axis) (hw : w.length ≤ m) :
      MemLp (spatialDerivative (scalarField r.w b) w) 2 volume ∧
      lpNorm (spatialDerivative (scalarField r.w b) w) 2 volume ≤ 2 * xNorm m r.w := by
    cases b with
    | none => exact radial_velocity_word_l2 w hw r.hw sc
    | some b =>
      simpa only [scalarField, spatialDerivative, List.foldr_append, List.foldr_cons,
        List.foldr_nil] using radial_position_word_l2 (m := m) (w ++ [b]) (by simp)
          (by simpa only [List.length_append, List.length_singleton, Nat.add_le_add_iff_right] using hw)
          r.hw sc
  have hu (j : Axis × Option Axis) : RadialRateJets (2 * r.weight) (scalarField r.w j.2) := by
    refine ⟨?_, hField 6 j.2⟩
    cases j.2 with
    | none => exact velocity_smooth_order r.hw sc
    | some b => exact fun n => partialD_smooth (position_smooth_order r.hw sc (n + 1)) b
  have hl : (List.ofFn l.2).length ≤ 6 := by
    simpa only [List.length_ofFn] using Nat.le_of_lt_succ l.1.isLt
  obtain ⟨R, hR, hRow⟩ := radial_linear_native_row_price F sc a d
    (scalarPrincipal (A := A) r.t a) (fun (j : Axis × Option Axis) => scalarField r.w j.2)
    Prod.fst hB r.weight_nonneg hd hc hu (fun j w hw => (hField 7 j.2 w hw).1)
    (fun h => hZero _ h (fun x => by
      simpa only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply] using hd' x)) _ hl
  exact ⟨R, hR, hRow.trans (.of_forall fun x => congrArg (R x + ·)
    (scalar_principal_row (A := A) r.t r.w a l x).symm)⟩

end QG.Scalar.Geometry.Dirichlet
