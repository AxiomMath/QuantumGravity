import QG.Scalar.Geometry.Radial.Regularity.RadialNoLossTensorRemainder
import QG.Scalar.Geometry.Radial.Regularity.RadialHighTensorMomentumRates

/-! The native momentum remainder with the frozen coefficients
outside each ordered spatial derivative. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet.HighScalar.NoLoss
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

/-- After removing the coefficient times the highest free derivative,
the entire fixed-order Leibniz difference has fixed-order cost. Each term
with one derivative on the coefficient pays at most `m` derivatives
of the original free L² slot, including the displayed principal
derivative. -/
theorem radial_principal_leibniz_remainder {m : ℕ} {f g : Function3} {B G : ℝ}
    (hf : CoefficientJets m B f) (hg : RateJets m G g)
    (hB : 0 ≤ B) (hG : 0 ≤ G) (i : Axis) (l : List Axis) (hl : l.length ≤ m) :
    let e := spatialDerivative (f * partialD g i) l -
      f * spatialDerivative (partialD g i) l
    MemLp e 2 volume ∧ lpNorm e 2 volume ≤ (2 ^ m) * (B * G) := by
  let v := partialD g i
  let Q := productLists l
  let R (p : List Axis × List Axis) : Function3 :=
    if p.1 = [] then 0 else spatialDerivative f p.1 * spatialDerivative v p.2
  let U (j : Fin Q.length) := R Q[j]
  have hR (p : List Axis × List Axis) (hp : p ∈ Q) :
      MemLp (R p) 2 volume ∧ lpNorm (R p) 2 volume ≤ B * G := by
    by_cases h : p.1 = []
    · rw [show R p = 0 from ite_eq_left h, lpNorm_zero]
      exact ⟨MemLp.zero, mul_nonneg hB hG⟩
    have hPos : 0 < p.1.length := Nat.pos_of_ne_zero (fun he => h (List.length_eq_zero_iff.mp he))
    obtain ⟨h₁, _, hLen⟩ := productLists_spec hp
    have hFit : (p.2 ++ [i]).length ≤ m := by simp only [List.length_append, List.length_singleton]; omega
    rw [show R p = spatialDerivative f p.1 * spatialDerivative v p.2 from ite_eq_right h]
    change MemLp (spatialDerivative f p.1 * spatialDerivative (partialD g i) p.2) 2 volume ∧ _
    rw [radial_diff_word_concat]
    obtain ⟨hMem, hNorm⟩ := hg.bound (p.2 ++ [i]) hFit
    exact radial_memLp_mul_of_sup (spatial_smooth hf.smooth p.1 0).continuous hMem hB
      (hf.bound p.1 (h₁.length_le.trans hl)) hNorm
  have he : spatialDerivative (f * v) l - f * spatialDerivative v l = ∑ j, U j := by
    have hv (n : ℕ) := partialD_smooth (hg.smooth (n+1)) i
    rw [show (f * v) = (fun x => f x * v x) from rfl, spatial_product hf.smooth hv]
    funext x
    simp only [Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, U]
    rw [← sum_map_eq_finset Q (fun p => R p x)]
    have hSplit : (Q.map (fun p => spatialDerivative f p.1 x * spatialDerivative v p.2 x)).sum =
        (Q.map (fun p => if p.1 = [] then f x * spatialDerivative v p.2 x else 0)).sum +
          (Q.map (fun p => R p x)).sum := by
      rw [← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro p _
      by_cases h : p.1 = []
      · simp [R, h, spatialDerivative]
      · simp [R, h]
    change (Q.map (fun p => spatialDerivative f p.1 x * spatialDerivative v p.2 x)).sum -
      f x * spatialDerivative v l x = _
    rw [hSplit, show (Q.map (fun p => if p.1 = [] then f x * spatialDerivative v p.2 x else 0)).sum =
      f x * spatialDerivative v l x from radial_unsplit_product_sum l (fun a => f x * spatialDerivative v a x), add_sub_cancel_left]
  have hU (j : Fin Q.length) := hR Q[j] (List.getElem_mem j.isLt)
  change MemLp (spatialDerivative (f * v) l - f * spatialDerivative v l) 2 volume ∧ _
  rw [he]
  have hMem : MemLp (∑ j, U j) 2 volume := by
    rw [show (∑ j, U j) = (fun x => ∑ j, U j x) from funext fun x => Finset.sum_apply x _ _]
    exact memLp_finsetSum Finset.univ (fun j _ => (hU j).1)
  refine ⟨hMem,
    (lpNorm_sum_le (s := Finset.univ) (fun j _ => (hU j).1) (by norm_num)).trans ?_⟩
  calc
    _ ≤ ∑ _ : Fin Q.length, B * G := Finset.sum_le_sum (fun j _ => (hU j).2)
    _ = (Q.length : ℝ) * (B * G) := by simp
    _ ≤ (2 ^ m) * (B * G) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hB hG)
      change ((productLists l).length : ℝ) ≤ (2 ^ m)
      rw [radial_productLists_length]
      exact_mod_cast (show 2 ^ l.length ≤ (2 ^ m) from pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hl)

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
    {m : ℕ} (hm : 6 ≤ m) (i j : Axis) :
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
theorem tensor_momentum_commuted_price (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) (i j : Axis) :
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
      have h := radial_principal_leibniz_remainder (hCost r b k)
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
    {K : Set ℝ} (hK : IsCompact K) (m : ℕ) (hm : 6 ≤ m) :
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

end QG.Scalar.Geometry.Dirichlet.HighScalar.NoLoss
