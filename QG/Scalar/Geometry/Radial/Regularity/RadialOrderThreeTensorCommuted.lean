import QG.Scalar.Geometry.Radial.Regularity.RadialNoLossTensorCommuted
import QG.Scalar.Geometry.Radial.Regularity.RadialOrderThreeTensorRemainder
import QG.Scalar.Geometry.Radial.Regularity.RadialHighTensorMomentumRates

/-! The native momentum remainder with the frozen coefficients
outside each ordered spatial derivative. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Scalar.Geometry.Dirichlet.HighScalar (CoefficientJets RateJets)

open private radial_memLp_mul_of_sup radial_productLists_length from QG.Scalar.Geometry.Radial.Evolution.RadialOrderedProduct
open private radial_diff_word_concat from QG.Scalar.Geometry.Radial.Evolution.RadialReciprocalJets
open private radial_unsplit_product_sum from QG.Scalar.Geometry.Radial.Evolution.RadialPrincipalLeibniz
open private radial_word_add from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice
open private radial_word_sum from QG.Scalar.Geometry.Radial.Evolution.RadialFlatJetPrice
open private finite_slot_price from QG.Scalar.Geometry.Radial.Evolution.RadialConjugationBudget

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private def momentumTerm
    (r : SelectedScalarDirection A K C) (i j : Axis) (advection : Bool) (k : Axis) :
    Function3 × Function3 :=
  if advection then ((A.a r.t).2.2 k, velocity r.w (tt i j))
  else (fun x => radialPrincipalWeight A r.t x (tt i j) (some k),
    partialD (position r.w (tt i j)) k)

private theorem momentumTerm_input_price (m : ℕ) (r : SelectedScalarDirection A K C)
    (i j : Axis) (advection : Bool) (k : Axis) :
    RateJets m (2 * weight m r) (momentumTerm r i j advection k).2 := by
  cases advection
  · refine ⟨fun n => partialD_smooth (position_smooth_order r.hw (tt i j) (n+1)) k,
      fun l hl => ?_⟩
    have h := radial_position_word_l2 (m := m) (l ++ [k]) (by simp)
      (by simp only [List.length_append, List.length_singleton]; omega) r.hw (tt i j)
    simpa only [momentumTerm, Bool.false_eq_true, ite_false, spatialDerivative, List.foldr_append,
      List.foldr_cons, List.foldr_nil, weight] using h
  · exact ⟨velocity_smooth_order r.hw _, fun l hl =>
      radial_velocity_word_l2 (m := m) l hl r.hw (tt i j)⟩

private theorem momentum_coefficient_jets (hK : IsCompact K) (hC : 0 ≤ C)
    {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (i j : Axis) :
    ∃ B ≥ 0, ∀ r : SelectedScalarDirection A K C,
      (∀ k, CoefficientJets m B ((A.a r.t).2.2 k)) ∧
      (∀ k, CoefficientJets m B (fun x => radialPrincipalWeight A r.t x (tt i j) (some k))) := by
  obtain ⟨D,hD,hShift⟩ := continuation_centre_auxiliary_spatialDerivative_norms_on_compact A hK m
  have hRay := (lapse_value_ray (A := A) hK hC hm).mul (weight_nonneg m)
    (volume_inverse_ray (A := A) hK hC hm)
  obtain ⟨E,hE,_,hWave⟩ := hRay
  refine ⟨max D E,hD.trans (le_max_left _ _),fun r => ⟨fun k => ?_, fun k => ?_⟩⟩
  · refine ⟨((A.lift r.t).2.2.2.2.2.1.regular _ (auxiliarySlot_mem _ (true,some k))).1, fun l hl x => ?_⟩
    exact ((hShift r.t r.ht (true,some k) l hl).1 x).trans (le_max_left _ _)
  · have he : (fun x => r.lapse 0 x * (Real.sqrt (r.metric 0 x).det)⁻¹) =
        fun x => radialPrincipalWeight A r.t x (tt i j) (some k) := by
      funext x
      rw [r.volume_zero hK]
      have hN := congrArg (fun u : Aux => 1 + u.2.1 x) (r.stationary hK).1
      change r.lapse 0 x = 1 + (A.a r.t).2.1 x at hN
      rw [hN]
      rfl
    exact he ▸ (hWave r).2.1.mono (le_max_right _ _)

/-- On every actual selected ray the full stress plus transport variation
has precisely the displayed wave and advection principal terms. After
any ordered word through `m`, the unprojected remainder costs only the
order-`m` energy norm. The compact-date constant is independent of the
direction and word. -/

theorem tensor_momentum_commuted_price (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (i j : Axis) :
    ∃ B ≥ (0 : ℝ), ∃ X : SelectedScalarDirection A K C → Function3, ∀ r,
      (∀ x, HasDerivAt (fun s => units.kappa * (r.gen s x).momentum i j) (X r x) 0) ∧
      (∀ n : ℕ, ContDiff ℝ n (X r)) ∧
      ∀ l : List Axis, l.length ≤ m →
        let R : Function3 := fun x => spatialDerivative (X r) l x - ∑ k,
          ((A.a r.t).2.2 k x * spatialDerivative (partialD (velocity r.w (tt i j)) k) l x +
          radialPrincipalWeight A r.t x (tt i j) (some k) *
            spatialDerivative (partialD (partialD (position r.w (tt i j)) k) k) l x)
        MemLp R 2 volume ∧ lpNorm R 2 volume ≤ B * weight m r := by
  obtain ⟨D, hD, d, hd⟩ := gen_tensor_momentum_priced (A := A) hK hC hm i j
  obtain ⟨M, hM, hMcoeff⟩ := momentum_coefficient_jets (A := A) hK hC hm i j
  let f (r : SelectedScalarDirection A K C) (b : Bool) (k : Axis) :=
    (momentumTerm r i j b k).1 * partialD (momentumTerm r i j b k).2 k
  let X (r : SelectedScalarDirection A K C) : Function3 :=
    d r + (∑ k, f r true k) + (∑ k, f r false k)
  have hCost (r : SelectedScalarDirection A K C) (b : Bool) (k : Axis) :
      CoefficientJets m M (momentumTerm r i j b k).1 := by
    cases b
    · exact (hMcoeff r).2 k
    · exact (hMcoeff r).1 k
  have hSm (r : SelectedScalarDirection A K C) (b : Bool) (k : Axis) (n : ℕ) :
      ContDiff ℝ n (f r b k) :=
    ((hCost r b k).smooth n).mul (partialD_smooth
      ((momentumTerm_input_price m r i j b k).smooth (n+1)) k)
  have hSumSmooth (r : SelectedScalarDirection A K C) (b : Bool) (n : ℕ) :
      ContDiff ℝ n (∑ k, f r b k) := by
    rw [show (∑ k, f r b k) = (fun x => ∑ k, f r b k x) from
      funext fun x => Finset.sum_apply x _ _]
    exact ContDiff.sum fun k _ => hSm r b k n
  refine ⟨D + 2 * (Fintype.card Axis : ℝ) * ((2 ^ m * 2) * M), by positivity, X, fun r => ⟨?_, ?_, ?_⟩⟩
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
        MemLp (e b k) 2 volume ∧ lpNorm (e b k) 2 volume ≤ (2 ^ m * 2) * M * weight m r := by
      have h := HighScalar.NoLoss.radial_principal_leibniz_remainder (hCost r b k)
        (momentumTerm_input_price m r i j b k) hM (by positivity [weight_nonneg m r]) k l hl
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


/-- For every compact set of dates and fixed `m ≥ 6`, all entries of
the derivative of the literal affine momentum row have the same bound
on their unprojected, commuted remainder in physical Lebesgue L². -/
theorem radial_affine_tensor_momentum_commuted_price (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) (m : ℕ) (hm : 2 ≤ m ∧ m ≤ 3) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∃ X : RadialTensorIndex → Function3,
        (∀ a (n : ℕ), ContDiff ℝ n (X a)) ∧
        (∀ i j x, HasDerivAt (fun s : ℝ => units.kappa *
          (radialAffineGenerator A t w s x).momentum i j) (X (i,j) x) 0) ∧
        ∀ i j (l : List Axis), l.length ≤ m →
          let R : Function3 := fun x => spatialDerivative (X (i,j)) l x - ∑ k,
            ((A.a t).2.2 k x * spatialDerivative (partialD (velocity w (tt i j)) k) l x +
            radialPrincipalWeight A t x (tt i j) (some k) *
              spatialDerivative (partialD (partialD (position w (tt i j)) k) k) l x)
          MemLp R 2 volume ∧ lpNorm R 2 volume ≤ B * xNorm m w := by
  obtain ⟨C,hC,hDirection⟩ := radial_selected_direction_on_compact A hK
  choose B hB X hX using fun a : RadialTensorIndex =>
    tensor_momentum_commuted_price (A := A) hK hC hm a.1 a.2
  refine ⟨∑ a, B a, Finset.sum_nonneg (fun a _ => hB a), fun t ht w hw => ?_⟩
  obtain ⟨r,hr,hw'⟩ := hDirection t ht w hw
  refine ⟨fun a => X a r, fun a => (hX a r).2.1, fun i j x => ?_, fun i j l hl => ?_⟩
  · rw [← hr, ← hw']
    exact (hX (i,j) r).1 x
  · obtain ⟨hMem,hPrice⟩ := (hX (i,j) r).2.2 l hl
    have hB' := Finset.single_le_sum (fun a _ => hB a) (Finset.mem_univ (i,j))
    rw [← hr, ← hw']
    exact ⟨hMem, hPrice.trans (mul_le_mul_of_nonneg_right hB' (weight_nonneg m r))⟩

end QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree
