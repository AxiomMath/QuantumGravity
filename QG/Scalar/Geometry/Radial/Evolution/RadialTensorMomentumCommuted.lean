import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumPrices
import QG.Scalar.Geometry.Radial.Evolution.RadialPrincipalLeibniz
import QG.Scalar.Geometry.Radial.Evolution.RadialConjugationBudget

/-! Exact principal reduction and order-six price of the complete
unprojected variation of the native tensor momentum generator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet.SelectedScalarDirection
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private radial_word_add from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice
open private radial_word_sum from QG.Scalar.Geometry.Radial.Evolution.RadialFlatJetPrice
open private finite_slot_price from QG.Scalar.Geometry.Radial.Evolution.RadialConjugationBudget

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private def momentumTerm
    (r : SelectedScalarDirection A K C) (i j : Axis) (advection : Bool) (k : Axis) :
    Function3 × Function3 :=
  if advection then ((A.a r.t).2.2 k, velocity r.w (tt i j))
  else (fun x => radialPrincipalWeight A r.t x (tt i j) (some k),
    partialD (position r.w (tt i j)) k)

private theorem momentumTerm_input_price (r : SelectedScalarDirection A K C)
    (i j : Axis) (advection : Bool) (k : Axis) :
    RadialRateJets (2 * r.weight) (momentumTerm r i j advection k).2 := by
  cases advection
  · refine ⟨fun n => partialD_smooth (position_smooth_order r.hw (tt i j) (n+1)) k,
      fun l hl => ?_⟩
    have h := radial_position_word_l2 (m := 6) (l ++ [k]) (by simp)
      (by simp only [List.length_append, List.length_singleton]; omega) r.hw (tt i j)
    simpa only [momentumTerm, Bool.false_eq_true, ite_false, spatialDerivative, List.foldr_append,
      List.foldr_cons, List.foldr_nil, weight] using h
  · exact ⟨velocity_smooth_order r.hw _, fun l hl =>
      radial_velocity_word_l2 (m := 6) l hl r.hw (tt i j)⟩

/-- On every actual selected ray the full stress plus transport variation
has precisely the displayed wave and advection principal terms. After
any ordered word through six, the unprojected remainder costs only the
order-six energy norm. The compact-date constant is independent of the
direction and word. -/
theorem tensor_momentum_commuted_price (hK : IsCompact K) (hC : 0 ≤ C) (i j : Axis) :
    ∃ B ≥ (0 : ℝ), ∃ X : SelectedScalarDirection A K C → Function3, ∀ r,
      (∀ x, HasDerivAt (fun s => units.kappa * (r.gen s x).momentum i j) (X r x) 0) ∧
      (∀ n : ℕ, ContDiff ℝ n (X r)) ∧
      ∀ l : List Axis, l.length ≤ 6 →
        let R : Function3 := fun x => spatialDerivative (X r) l x - ∑ k,
          ((A.a r.t).2.2 k x * spatialDerivative (partialD (velocity r.w (tt i j)) k) l x +
          radialPrincipalWeight A r.t x (tt i j) (some k) *
            spatialDerivative (partialD (partialD (position r.w (tt i j)) k) k) l x)
        MemLp R 2 volume ∧ lpNorm R 2 volume ≤ B * r.weight := by
  obtain ⟨D, hD, d, hd⟩ := gen_tensor_momentum_priced (A := A) hK hC i j
  obtain ⟨M, hM, hMcoeff⟩ := radial_principal_coefficient_jets_on_compact A hK
  let f (r : SelectedScalarDirection A K C) (b : Bool) (k : Axis) :=
    (momentumTerm r i j b k).1 * partialD (momentumTerm r i j b k).2 k
  let X (r : SelectedScalarDirection A K C) : Function3 :=
    d r + (∑ k, f r true k) + (∑ k, f r false k)
  have hCost (r : SelectedScalarDirection A K C) (b : Bool) (k : Axis) :
      RadialCoefficientJets M (momentumTerm r i j b k).1 := by
    cases b
    · exact (hMcoeff r.t r.ht).2 (tt i j) (some k)
    · exact (hMcoeff r.t r.ht).1 k
  have hSm (r : SelectedScalarDirection A K C) (b : Bool) (k : Axis) (n : ℕ) :
      ContDiff ℝ n (f r b k) :=
    ((hCost r b k).smooth n).mul (partialD_smooth
      ((momentumTerm_input_price r i j b k).smooth (n+1)) k)
  have hSumSmooth (r : SelectedScalarDirection A K C) (b : Bool) (n : ℕ) :
      ContDiff ℝ n (∑ k, f r b k) := by
    rw [show (∑ k, f r b k) = (fun x => ∑ k, f r b k x) from
      funext fun x => Finset.sum_apply x _ _]
    exact ContDiff.sum fun k _ => hSm r b k n
  refine ⟨D + 2 * (Fintype.card Axis : ℝ) * (128 * M), by positivity, X, fun r => ⟨?_, ?_, ?_⟩⟩
  · intro x
    apply ((hd r).2 x).congr_deriv
    have hEq (k : Axis) (x : Space3) :
        radialPrincipalWeight A r.t x (tt i j) (some k) =
          radialPrincipalWeight A r.t x (tt i j) (some i) := rfl
    simp only [X, f, momentumTerm, Bool.false_eq_true, ite_true, ite_false,
      Pi.add_apply, Finset.sum_apply, Pi.mul_apply, hEq, ← Finset.mul_sum]
    rfl
  · intro n
    exact (((hd r).1.smooth n).add (hSumSmooth r true n)).add (hSumSmooth r false n)
  · intro l hl R
    let e (b : Bool) (k : Axis) : Function3 := fun x => spatialDerivative (f r b k) l x -
      (momentumTerm r i j b k).1 x * spatialDerivative (partialD (momentumTerm r i j b k).2 k) l x
    have hE (b : Bool) (k : Axis) :
        MemLp (e b k) 2 volume ∧ lpNorm (e b k) 2 volume ≤ 128 * M * r.weight := by
      have h := radial_principal_leibniz_remainder (hCost r b k)
        (momentumTerm_input_price r i j b k) hM (by positivity [r.weight_nonneg]) k l hl
      exact ⟨h.1, h.2.trans_eq (by ring)⟩
    have hSplit : R = (spatialDerivative (d r) l + fun x => ∑ k, e true k x) +
        fun x => ∑ k, e false k x := by
      dsimp only [R, X]
      have hAdd := radial_word_add (f := d r + ∑ k, f r true k) (g := ∑ k, f r false k)
        (fun n => ((hd r).1.smooth n).add (hSumSmooth r true n)) (hSumSmooth r false) l
      rw [hAdd, radial_word_add (f := d r) (g := ∑ k, f r true k) (hd r).1.smooth
        (hSumSmooth r true) l, radial_word_sum _ (fun k _ => hSm r true k),
        radial_word_sum _ (fun k _ => hSm r false k)]
      funext x
      simp only [Pi.add_apply, Finset.sum_apply, e, momentumTerm,
        Bool.false_eq_true, ite_true, ite_false, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    obtain ⟨hdMem, hdNorm⟩ := (hd r).1.bound l hl
    obtain ⟨ha, hna⟩ := finite_slot_price (hE true)
    obtain ⟨hw, hnw⟩ := finite_slot_price (hE false)
    rw [hSplit]
    refine ⟨(hdMem.add ha).add hw, ?_⟩
    refine (lpNorm_add_le (hdMem.add ha) (g := fun x => ∑ k, e false k x) (by norm_num)).trans ?_
    refine (add_le_add ((lpNorm_add_le hdMem (g := fun x => ∑ k, e true k x)
      (by norm_num)).trans (add_le_add hdNorm hna)) hnw).trans_eq ?_
    ring

end QG.Scalar.Geometry.Dirichlet.SelectedScalarDirection
