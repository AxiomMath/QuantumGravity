import QG.Scalar.Measurements.Stations.AngularModes.StationAngularLower
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularUpper
import QG.Scalar.Measurements.Stations.AngularModes.StationOddMomentBound
import QG.Scalar.Measurements.Stations.AngularModes.StationOddNormalize

/-! Coercivity and the angular energy moment from local differential
estimates on the raw, scaled potential. -/

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.StationRows
open scoped ContDiff Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 750000

/-- For the scaled potential, a lower bound on just the axial derivative
and upper bounds at orders zero and six suffice. -/
theorem stationAngularSynthesisBounds {ι : Type} [Fintype ι]
    {g : ι → Function3} (hg : ∀ i, ContDiff ℝ ∞ (g i)) (a : ι → ℝ)
    {N X Y Z : ℝ} (hN : 0 < N) (hX : 0 < X) (hY : 0 < Y)
    (ht : 2 ≤ Y/(2*X)*N^2)
    (h : let f := stationPotentialSum g a
         let q := ∑ i, (a i)^2
         (∫ n : Angle, (f n.val)^2 ∂solid) ≤ X/N^4*q ∧
         Y/N^2*q ≤ ∫ n : Angle, (n.val 0 * partialD f 1 n.val -
           n.val 1 * partialD f 0 n.val)^2 ∂solid ∧
         (∫ n : Angle, (((QG.Scalar.Laboratory.angularLaplace^[3]) f) n.val)^2 ∂solid) ≤ Z*N^8*q) :
    Y^2/(4*X) * (∑ i, (a i)^2) ≤ ∑ i, a i * (stationAngularGram g).mulVec a i ∧
      stationOddMoment Polynomial.X (stationPotentialSum g a) ≤ (X+Z)*N^2 * ∑ i, (a i)^2 := by
  let f := stationPotentialSum g a
  let q := ∑ i, (a i)^2
  let t := Y/(2*X)*N^2
  have hf : ContDiff ℝ ∞ f := ContDiff.sum (fun i _ => contDiff_const.mul (hg i))
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have ht₁ : 1 ≤ t := (by norm_num : (1:ℝ) ≤ 2).trans ht
  obtain ⟨h₀,h₁,h₃⟩ := h
  constructor
  · have hEq : (∫ n : Angle, f n.val * QG.Scalar.Laboratory.applyAngularPoly QG.Scalar.Laboratory.angularFactorPoly f n.val ∂solid) =
        ∑ i, a i * (stationAngularGram g).mulVec a i := by
      have hs := stationOddMoment_hasSum g hg a 1
      simp only [Polynomial.eval_one, one_mul, stationOddMoment] at hs
      exact hs.unique (stationAngularGram_form g hg a)
    rw [← hEq]
    apply le_trans _ (stationAngularLower hf ht₁)
    have hd : t ≤ 2*(t-1) := by change 2 ≤ t at ht; linarith
    calc
      Y^2/(4*X) * q = t*(Y/N^2*q) - t^2*(X/N^4*q) := by
        dsimp only [t]
        field_simp
        ring
      _ ≤ _ := sub_le_sub
        (mul_le_mul hd h₁ (by positivity) (by linarith)) (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _))
  · have hu := stationAngularUpper hf 1 (pow_pos hN 6)
    rw [pow_one] at hu
    refine hu.trans ?_
    calc
      _ ≤ N^6 * (X/N^4*q) + (N^6)⁻¹ * (Z*N^8*q) := add_le_add
        (mul_le_mul_of_nonneg_left h₀ (by positivity)) (mul_le_mul_of_nonneg_left h₃ (by positivity))
      _ = (X+Z)*N^2*q := by field_simp

/-- One common angular choice, retaining every entry estimate between
different bands and the first angular moment for every radial synthesis.
The three local inequalities concern the potential before any mixing. -/
theorem stationOddMenu_of_differential {N : ℕ} {k : Scale N} {O : Fin 5 → Disk}
    (hO : Pairwise fun i j => Disjoint (O i).region (O j).region)
    (g : Fin 5 → Fin k.cols × Fin k.s → Function3)
    (hg : ∀ d i, ContDiff ℝ ∞ (g d i) ∧ HasCompactSupport (g d i) ∧
      tsupport (g d i) ⊆ (O d).region)
    {X Y Z ε : ℝ} (hN : 0 < N) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 ≤ Z)
    (ht : 2 ≤ Y/(2*X)*(N:ℝ)^2)
    (h : ∀ d a, let f := stationPotentialSum (g d) a
                 let q := ∑ i, (a i)^2
                 (∫ n : Angle, (f n.val)^2 ∂solid) ≤ X/(N:ℝ)^4*q ∧
                 Y/(N:ℝ)^2*q ≤ (∫ n : Angle, (n.val 0 * partialD f 1 n.val -
                   n.val 1 * partialD f 0 n.val)^2 ∂solid) ∧
                 (∫ n : Angle, (((QG.Scalar.Laboratory.angularLaplace^[3]) f) n.val)^2 ∂solid) ≤ Z*(N:ℝ)^8*q)
    (he : 0 ≤ ε) (hE : ∀ d i j, i.2 ≠ j.2 → |stationAngularGram (g d) i j| ≤ ε)
    (hSmall : ((Real.sqrt (Y^2/(4*X)))⁻¹)^2 * (((k.cols:ℝ)*k.s)^2 * ε) ≤ 1/16) :
    let D := (Real.sqrt (Y^2/(4*X)))⁻¹
    ∃ (M : StationOddMenu k O) (R : Fin 5 → Matrix (Fin k.cols × Fin k.s)
        (Fin k.cols × Fin k.s) ℝ),
      (∀ d, M.test d = stationAngularMix (g d) (R d) ∧ ‖R d‖ ≤ 2*D ∧
        ∀ δ ≥ (0:ℝ), (∀ i j, i.2 ≠ j.2 → |stationAngularGram (g d) i j| ≤ δ) →
          ∀ i j, i.2 ≠ j.2 → |R d i j| ≤ 2*D^3 * (((k.cols:ℝ)*k.s)^2 * δ)) ∧
      ∀ (A : Layout k) (a : A.Ports → Bool → ℝ),
        (∑' m, angular m * M.modeMass A a m) ≤
          (X+Z)*(2*D)^2*(N:ℝ)^2 * ∑ i, ∑ s, (a i s)^2 := by
  intro D
  have hBound (d a) := stationAngularSynthesisBounds (fun i => (hg d i).1) a
    (Nat.cast_pos.mpr hN) hX hY ht (h d a)
  obtain ⟨M,R,hR⟩ := stationOddMenu_normalize g hg (by positivity : 0 < Y^2/(4*X))
    he (fun d a => (hBound d a).1) hE hSmall
  refine ⟨M,R,fun d => ⟨(hR d).1,(hR d).2.2⟩,fun A a => ?_⟩
  have hMoment := M.moment_bound hO (fun d => (hR d).1)
    (by positivity : 0 ≤ (X+Z)*(N:ℝ)^2) (fun d => (hR d).2.2.1)
    Polynomial.X (fun d v => (hBound d v).2) A a
  simp only [Polynomial.eval_X] at hMoment
  exact hMoment.trans_eq (by dsimp only [D]; ring)

end QG.Scalar.Measurements.Stations
