import QG.Scalar.Fields.Transfers.MovingOrderedWaitOccupation
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCountShift

/-! The occupation conjugation defects sum over the dyadic shells. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition Scattering Canonical.CellRegion Canonical.RadialDelay
open MeasureTheory
open private collisionScale_ge_one collisionSoftCap_nonneg
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionPhysicalSum

private theorem trial_sum_orientations {ι K : Type*} [AddCommMonoid K] (s : Finset ι)
    (f : ι × Bool → K) :
    ∑ p ∈ s.product Finset.univ, f p = ∑ k ∈ s, (f (k,false) + f (k,true)) := by
  calc
    _ = ∑ k ∈ s, ∑ b : Bool, f (k,b) := Finset.sum_product s Finset.univ f
    _ = _ := by simp only [Fintype.sum_bool,add_comm]

/-- The original exterior projection puts each installed collision
orientation in the common occupation floor, with its signed defect
given by the difference of the two changed counts. -/
theorem movingOrderedWait_tapered_collision_number_defect {c : Constants} {M : UpperMesh}
    (x : Realized c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (D : Design c M)
    (F : Profiles) {a : ℝ} (ha : 0 ≤ a) (start : ℝ) (i : ℕ)
    (hStage : ∀ r > (0 : ℝ), 3 ≤ D.windows.stage r)
    {j : ℕ} (A : MixedCollisionRow j) {V : Set Space3} (hV : MeasurableSet V)
    {r Q : ℝ} (hSoft : V ⊆ movingOrderedWait_softBand (c.hbar/c.mass) r)
    (hr : 1 ≤ r) (hQ : 0 ≤ Q) {χ : ℝ → ℝ} (hχ : Measurable χ) {C : ℝ}
    (hχC : ∀ e, |χ e| ≤ C)
    (hSmall : |(A.m : ℝ)-A.n| / (1+trialOccupationFloor D.windows a i) ≤ 1) (m : ℕ) :
    let N := x.F.number
    let b := trialOccupationFloor D.windows a i
    let T := movingOrderedWait_collisionSandwich x D F a start i χ
      (A.separatedCountRow x.F hV hSoft hr hQ)
    ∃ B : Op x.H, T * graphInverse N m = graphInverse N m * B ∧
      ‖B-T‖ ≤ ((2 : ℝ)^m-1)*‖T‖*(|(A.m : ℝ)-A.n| / (1+b)) := by
  intro N b T
  let d : ℤ := (A.m : ℤ) - A.n
  let P := N.P (Ici b)
  have hb : 0 ≤ b := by dsimp [b,trialOccupationFloor]; positivity
  have hd : (d : ℝ) = (A.m : ℝ)-A.n := by push_cast [d]; rfl
  have hShift (u : ℝ) : N.P (Iic (u+(d : ℝ))) * T = T * N.P (Iic u) := by
    rw [hd]
    exact movingOrderedWait_tapered_collision_count_shift x D F a start i A hV hSoft hr hQ hχ hχC u
  have hSupport : T * P = T := by
    have hh := (movingOrderedWait_collisionProjection_occupation_support x D F a start i hStage).2
    let Q₀ := movingOrderedWait_collisionProjection x D F a start i
    let Z := x.F.energy.bounded (fun e => (χ (e / scale i) : ℂ))
    change ((Q₀*Z) * (A.separatedCountRow x.F hV hSoft hr hQ) * (Z*Q₀)) * P = _
    have hQP : Q₀*P = Q₀ := hh
    simp only [mul_assoc,hQP]
    rfl
  let R := (d : ℂ) • (P * graphInverse N 1)
  refine ⟨T*(1+R)^m,?_ ,?_⟩
  · have hh (F₀ : Fock x.H c.hbar) (hEq : F₀ = S.fock c.hbar)
        (h₁ : ∀ u, F₀.number.P (Iic (u+(d : ℝ))) * T = T * F₀.number.P (Iic u))
        (h₂ : T * F₀.number.P (Ici b) = T) :
        T * graphInverse F₀.number m = graphInverse F₀.number m *
          (T*(1+(d : ℂ) • (F₀.number.P (Ici b) * graphInverse F₀.number 1))^m) := by
      subst F₀
      exact (trial_shift_number_conjugation S c.hbar T d h₁ hb h₂ m).1
    exact hh x.F hF hShift hSupport
  · have hh (F₀ : Fock x.H c.hbar) (hEq : F₀ = S.fock c.hbar)
        (h₁ : ∀ u, F₀.number.P (Iic (u+(d : ℝ))) * T = T * F₀.number.P (Iic u))
        (h₂ : T * F₀.number.P (Ici b) = T) :
        ‖T*(1+(d : ℂ) • (F₀.number.P (Ici b) * graphInverse F₀.number 1))^m-T‖ ≤
          ((2 : ℝ)^m-1)*‖T‖*(|(d : ℝ)| / (1+b)) := by
      subst F₀
      exact trial_shift_number_defect S c.hbar T d h₁ hb h₂ (by rwa [hd]) m
    rw [← hd]
    exact hh x.F hF hShift hSupport

/-- Finite signed rows can be conjugated at every occupation order.
The eventual upper bound on their total norm is paid before summing the
defects. The same count floor is used for every row of a shell. -/
theorem trial_summable_number_defects {H : Hilbert} (S : Sectors H) (h : ℝ)
    (W : Windows) {a : ℝ} (ha : 0 < a) (hStage : ∀ r > (0 : ℝ), 3 ≤ W.stage r)
    {ι : Type*} (s : ℕ → Finset ι) (T : ℕ → ι → Op H) (d : ℕ → ι → ℤ)
    (hT : ∀ i k, k ∈ s i → ∀ b, (S.fock h).number.P (Iic (b+(d i k : ℝ))) * T i k =
      T i k * (S.fock h).number.P (Iic b))
    (hSupport : ∀ i k, k ∈ s i → T i k * (S.fock h).number.P (Ici (trialOccupationFloor W a i)) = T i k)
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i) (hWidth : ∀ i k, k ∈ s i → |(d i k : ℝ)| ≤ δ i)
    {q C K : ℝ} (hq : 0 ≤ q) (hq₂ : q < 2)
    (hGrow : ∀ᶠ i : ℕ in atTop, δ i ≤ C*q^i)
    (hPrice : ∀ᶠ i : ℕ in atTop, ∑ k ∈ s i, ‖T i k‖ ≤ K*scale i) (m : ℕ) :
    let N := (S.fock h).number
    let A (i : ℕ) := ∑ k ∈ s i, T i k
    ∃ B : ℕ → Op H, (∀ i, A i * graphInverse N m = graphInverse N m * B i) ∧
      Summable fun i => ‖B i-A i‖ := by
  intro N A
  let P (i : ℕ) := N.P (Ici (trialOccupationFloor W a i))
  let G := graphInverse N
  let R (i : ℕ) (k : ι) := (d i k : ℂ) • (P i * G 1)
  let M (i : ℕ) (k : ι) := T i k * (1+R i k)^m
  let B (i : ℕ) := ∑ k ∈ s i, M i k
  have hf (i : ℕ) : 0 ≤ trialOccupationFloor W a i := by unfold trialOccupationFloor; positivity
  let p (i : ℕ) := δ i / (1+trialOccupationFloor W a i)
  let g (i : ℕ) := scale i * p i
  have hg : Summable g := by
    have hh : ∀ᶠ i : ℕ in atTop, |δ i| ≤ C*q^i :=
      hGrow.mono fun i hi => by simpa only [abs_of_nonneg (hδ i)] using hi
    simpa only [g,p,abs_of_nonneg (hδ _),mul_div_assoc] using
      (trialOccupation_summable_count_envelope W ha hq hq₂ hStage δ hh)
  have hSmall : ∀ᶠ i : ℕ in atTop, p i ≤ 1 := by
    filter_upwards [hg.tendsto_atTop_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with i hi
    have hr : 1 ≤ scale i := one_le_pow₀ (by norm_num)
    exact (le_mul_of_one_le_left (div_nonneg (hδ i) (by positivity [hf i])) hr).trans hi
  refine ⟨B,?_ ,?_⟩
  · intro i
    simp only [A,B,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    exact (trial_shift_number_conjugation S h (T i k) (d i k) (hT i k hk) (hf i)
      (hSupport i k hk) m).1
  · let c : ℝ := (2 : ℝ)^m-1
    have hc : 0 ≤ c := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    apply (hg.mul_left (c*K)).of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hPrice,hSmall] with i hi hsi
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    change ‖(∑ k ∈ s i, M i k)-(∑ k ∈ s i, T i k)‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    have hp : 0 ≤ p i := div_nonneg (hδ i) (by positivity [hf i])
    calc
      _ ≤ ∑ k ∈ s i, ‖M i k-T i k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ s i, c*‖T i k‖*p i := by
        apply Finset.sum_le_sum
        intro k hk
        have hWidth' : |(d i k : ℝ)| / (1+trialOccupationFloor W a i) ≤ p i :=
          div_le_div_of_nonneg_right (hWidth i k hk) (by positivity [hf i])
        have h := trial_shift_number_defect S h (T i k) (d i k) (hT i k hk)
          (hf i) (hSupport i k hk) (hWidth'.trans hsi) m
        exact h.trans (mul_le_mul_of_nonneg_left hWidth' (mul_nonneg hc (norm_nonneg _)))
      _ = c*(∑ k ∈ s i, ‖T i k‖)*p i := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ c*(K*scale i)*p i := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hc) hp
      _ = (c*K)*g i := by unfold g; ring

/-- Absolute summability for the original physical collision sum,
with both of its literal measured orientations and both exterior
multipliers. The loss price counts only the changed lists. -/
theorem movingOrderedWait_physical_collision_summable_count_defects {c : Constants} {M : UpperMesh}
    (x : Realized c) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (D : Design c M)
    (F : Profiles) {a : ℝ} (ha : 0 < a) (start : ℝ)
    (hStage : ∀ r > (0 : ℝ), 3 ≤ D.windows.stage r)
    (V : ℕ → Set Space3) (hV : ∀ i, MeasurableSet (V i))
    (hSoft : ∀ i, V i ⊆ movingOrderedWait_softBand (c.hbar/c.mass) (scale i))
    {L : ℝ} (hL : 0 < L) {ι : Type*} (s : ℕ → Finset ι)
    (rows : ∀ i, ι → MixedCollisionRow (D.windows.stage (scale i)))
    {χ : ℝ → ℝ} (hχ : Measurable χ) {C : ℝ} (hC : 0 ≤ C) (hχC : ∀ e, |χ e| ≤ C)
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i)
    (hWidth : ∀ i k, k ∈ s i → |((rows i k).m : ℝ)-(rows i k).n| ≤ δ i)
    {q A K : ℝ} (hq : 0 ≤ q) (hq₂ : q < 2) (hGrow : ∀ᶠ i in atTop, δ i ≤ A*q^i)
    (hPrice : ∀ᶠ i in atTop,
      C^2*(∑ k ∈ s i,
        (trialAnnularRowPrice (2*a/L) ((rows i k).m+2-(rows i k).outputHard.card)
          ((rows i k).n+2-(rows i k).inputHard.card) (rows i k).price +
        trialAnnularRowPrice (2*a/L) ((rows i k).reverse.m+2-(rows i k).reverse.outputHard.card)
          ((rows i k).reverse.n+2-(rows i k).reverse.inputHard.card) (rows i k).reverse.price)) ≤ K*scale i)
    (m : ℕ) :
    let G := graphInverse x.F.number m
    let T (i : ℕ) := movingOrderedWait_physicalPairedCollision x D F a start i
      (hV i) (hSoft i) hL ha.le (s i) (rows i) χ
    ∃ B : ℕ → Op x.H, (∀ i, T i * G = G * B i) ∧ Summable fun i => ‖B i-T i‖ := by
  classical
  intro G T
  let R (i : ℕ) (p : ι × Bool) := if p.2 then (rows i p.1).reverse else rows i p.1
  let s' (i : ℕ) := (s i).product (Finset.univ : Finset Bool)
  let U (i : ℕ) (p : ι × Bool) := (R i p).separatedCountRow x.F (hV i) (hSoft i)
    (collisionScale_ge_one i) (collisionSoftCap_nonneg a hL ha.le)
  let Z (i : ℕ) (p : ι × Bool) := movingOrderedWait_collisionSandwich x D F a start i χ (U i p)
  let w (i : ℕ) (p : ι × Bool) : ℤ := ((R i p).m : ℤ)-(R i p).n
  have hShift (i : ℕ) (p : ι × Bool) (_hp : p ∈ s' i) (u : ℝ) :
      (S.fock c.hbar).number.P (Iic (u+(w i p : ℝ))) * Z i p =
        Z i p * (S.fock c.hbar).number.P (Iic u) := by
    rw [← hF]
    push_cast [w]
    exact movingOrderedWait_tapered_collision_count_shift x D F a start i (R i p) (hV i)
      (hSoft i) (collisionScale_ge_one i) (collisionSoftCap_nonneg a hL ha.le) hχ hχC u
  have hGuard (i : ℕ) (p : ι × Bool) (_hp : p ∈ s' i) :
      Z i p * (S.fock c.hbar).number.P (Ici (trialOccupationFloor D.windows a i)) = Z i p := by
    rw [← hF]
    have h := (movingOrderedWait_collisionProjection_occupation_support x D F a start i hStage).2
    simp only [Z,movingOrderedWait_collisionSandwich,mul_assoc,h]
  have hw (i : ℕ) (p : ι × Bool) (hp : p ∈ s' i) : |(w i p : ℝ)| ≤ δ i := by
    have hp₁ := (Finset.mem_product.mp hp).1
    rcases p with ⟨k,b⟩
    cases b
    · simpa only [w,R,Bool.false_eq_true,ite_false,Int.cast_sub,Int.cast_natCast] using hWidth i k hp₁
    · simpa only [w,R,ite_true,MixedCollisionRow.reverse,Int.cast_sub,Int.cast_natCast,abs_sub_comm]
        using hWidth i k hp₁
  let price (i : ℕ) (A₀ : MixedCollisionRow (D.windows.stage (scale i))) :=
    trialAnnularRowPrice (2*a/L) (A₀.m+2-A₀.outputHard.card) (A₀.n+2-A₀.inputHard.card) A₀.price
  have hZn (i : ℕ) (p : ι × Bool) : ‖Z i p‖ ≤ C^2 * price i (R i p) :=
    (movingOrderedWait_collisionSandwich_norm x D F a start i hχ hC hχC (U i p)).trans
      (mul_le_mul_of_nonneg_left ((R i p).separatedCountRow_norm x.F (hV i) (hSoft i)
        (collisionScale_ge_one i) (collisionSoftCap_nonneg a hL ha.le)) (sq_nonneg _))
  have hNorm : ∀ᶠ i in atTop, ∑ p ∈ s' i, ‖Z i p‖ ≤ K*scale i := by
    filter_upwards [hPrice] with i hi
    apply le_trans (Finset.sum_le_sum fun p (_ : p ∈ s' i) => hZn i p)
    dsimp only [s']
    rw [trial_sum_orientations (s i) (fun p => C^2 * price i (R i p))]
    have hRF (k : ι) : R i (k,false) = rows i k := rfl
    have hRT (k : ι) : R i (k,true) = (rows i k).reverse := rfl
    simp only [hRF,hRT]
    simpa only [Finset.mul_sum,mul_add,price] using hi
  obtain ⟨B,hB,hBn⟩ := trial_summable_number_defects S c.hbar D.windows ha hStage
    s' Z w hShift hGuard δ hδ hw hq hq₂ hGrow hNorm m
  have hT (i : ℕ) : ∑ p ∈ s' i, Z i p = T i := by
    dsimp only [s']
    rw [trial_sum_orientations (s i) (Z i)]
    simp only [T,movingOrderedWait_physicalPairedCollision,movingOrderedWait_separatedCollisionPaired,
      movingOrderedWait_separatedCollisionSum,Z,U,R,
      Bool.false_eq_true,ite_false,ite_true,movingOrderedWait_collisionSandwich,
      Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,mul_add,add_mul]
  refine ⟨B,fun i => ?_,?_⟩
  · have h := hB i
    change (∑ p ∈ s' i, Z i p) * graphInverse (S.fock c.hbar).number m = _ at h
    rw [hT i,← hF] at h
    exact h
  · change Summable fun i => ‖B i-(∑ p ∈ s' i, Z i p)‖ at hBn
    simpa only [hT] using hBn

end QG.Scalar.Fields
