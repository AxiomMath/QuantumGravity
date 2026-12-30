import QG.Scalar.BlackHoles.Records.Histories.ThermalContactCovariance
import QG.Scalar.BlackHoles.Records.Histories.HistoryEventMarginal
import QG.Scalar.BlackHoles.Records.Histories.ThermalRound

/-! Finite covariance of the centered contact increments of an actual round. -/

noncomputable section

open Filter
open scoped Classical Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- One-step finite conditioning under the full path law. The factor f
has to be determined before this port. -/
theorem pathProbability_contact_expectation (hR : 0 < R) (u : t.Port)
    (f : Path t → ℝ)
    (hf : ∀ π π' : Path t, (∀ j : t.Port, j.val < u.val → π j = π' j) → f π = f π')
    (G : ℕ → Fin (s₀ + 1) → ℝ) :
    (∑ π : Path t, Driven.probability t π * (f π * G (prior t π u.val) (π u))) =
      ∑ π : Path t, Driven.probability t π *
        (f π * ∑ k : Fin (s₀ + 1), contactLaw t u (prior t π u.val) k.val * G (prior t π u.val) k) := by
  let left (π : Path t) := f π * G (prior t π u.val) (π u)
  let right (π : Path t) :=
    f π * ∑ k : Fin (s₀ + 1), contactLaw t u (prior t π u.val) k.val * G (prior t π u.val) k
  change (∑ π, Driven.probability t π * left π) = ∑ π, Driven.probability t π * right π
  rw [fullProbability_prefix_expectation t hR (Nat.succ_le_of_lt u.isLt) left (by
      intro π π' h
      have h' (j : t.Port) (hj : j.val < u.val) := h j (Nat.lt_succ_of_lt hj)
      dsimp only [left]
      rw [hf _ _ h', prior_eq_of_prefix_agrees t h', h u (Nat.lt_succ_self _)]),
    fullProbability_prefix_expectation t hR u.isLt.le right (by
      intro π π' h
      dsimp only [right]
      rw [hf _ _ h, prior_eq_of_prefix_agrees t h])]
  let L (π : Path t) := pathLaw t π (u.val + 1) * left π
  let P (π : Path t) := pathLaw t π u.val
  have hpos (m : ℕ) : 0 < continuationCount t m := by unfold continuationCount; positivity
  have hc : continuationCount t u.val = (s₀ + 1) * continuationCount t (u.val + 1) := by
    have he : t.slots * t.rounds - u.val = t.slots * t.rounds - (u.val + 1) + 1 := by
      have := u.isLt
      omega
    rw [continuationCount, continuationCount, he, pow_succ, mul_comm]
  apply (div_eq_div_iff (hpos _).ne' (hpos _).ne').mpr
  change (∑ π, L π) * continuationCount t u.val =
    (∑ π, P π * right π) * continuationCount t (u.val + 1)
  have hrec (π : Path t) : pathLaw t π (u.val + 1) =
      P π * contactLaw t u (prior t π u.val) (π u).val :=
    historyWeight_succ t (fun i s k => contactLaw t i s k.val) π u
  let shift (k : Fin (s₀ + 1)) : Path t ≃ Path t := Equiv.addRight (Pi.single u k)
  have hshift (π : Path t) (k : Fin (s₀ + 1)) :
      L (shift k π) = (P π * f π) *
        (contactLaw t u (prior t π u.val) (π u + k).val * G (prior t π u.val) (π u + k)) := by
    have hsame (j : t.Port) (hj : j.val < u.val) : (shift k π) j = π j := by
      change π j + (Pi.single u k : Path t) j = π j
      rw [Pi.single_eq_of_ne (ne_of_lt (show j < u from hj)), add_zero]
    have hPu : P (shift k π) = P π := by
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j.val < u.val
      · have hp := prior_eq_of_prefix_agrees t (fun i hi => hsame i (hi.trans hj))
        simp only [ite_eq_left hj, hp, hsame j hj]
      · simp only [ite_eq_right hj]
    have hlast : (shift k π) u = π u + k := by
      change π u + (Pi.single u k : Path t) u = _
      rw [Pi.single_eq_same]
    dsimp only [L, left]
    rw [hrec, hPu, hf _ _ hsame, prior_eq_of_prefix_agrees t hsame, hlast]
    ring
  have hsum : (s₀ + 1 : ℝ) * (∑ π, L π) = ∑ π, P π * right π := by
    calc
      _ = ∑ _ : Fin (s₀ + 1), ∑ π, L π := by simp
      _ = ∑ k : Fin (s₀ + 1), ∑ π, L (shift k π) :=
        Finset.sum_congr rfl fun k _ => ((shift k).sum_comp L).symm
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro π _
        simp only [hshift, ← Finset.mul_sum]
        have hsum := Equiv.sum_comp (Equiv.addLeft (π u))
          (fun k => contactLaw t u (prior t π u.val) k.val * G (prior t π u.val) k)
        change (∑ k, contactLaw t u (prior t π u.val) (π u + k).val *
          G (prior t π u.val) (π u + k)) = _ at hsum
        rw [hsum]
        simp only [right, mul_assoc]
  rw [hc, ← hsum]
  ring


/-- A centered projected contact increment, retained by a test of its
incoming level and port. A level floor implements stopping because the
remaining level is nonincreasing. -/
def thermalRoundCenteredContact (A B : ℝ) (live : t.Port → ℕ → Prop)
    (r : Fin t.rounds) (i : Fin t.slots) (π : Path t) : ℝ :=
  let u := thermalRoundPort t r i
  let s := prior t π u.val
  if live u s then contactCentered t (contactCovarianceIncrement t A B) u s (π u) else 0

/-- The projected martingale sum for the selected slots of an actual round. -/
def thermalRoundCenteredProjection (A B : ℝ) (live : t.Port → ℕ → Prop)
    (r : Fin t.rounds) (slots : Finset (Fin t.slots)) (π : Path t) : ℝ :=
  ∑ i ∈ slots, thermalRoundCenteredContact t A B live r i π

private theorem thermalRoundCenteredContact_congr (A B : ℝ) (live : t.Port → ℕ → Prop)
    (r : Fin t.rounds) (i : Fin t.slots) {π π' : Path t}
    (h : ∀ j : t.Port, j.val ≤ (thermalRoundPort t r i).val → π j = π' j) :
    thermalRoundCenteredContact t A B live r i π = thermalRoundCenteredContact t A B live r i π' := by
  have hp := prior_eq_of_prefix_agrees t (fun j hj => h j (Nat.le_of_lt hj))
  simp only [thermalRoundCenteredContact, hp, h _ le_rfl]

private theorem thermalRoundCenteredContact_test_zero (hR : 0 < R) (A B : ℝ)
    (live : t.Port → ℕ → Prop) (r : Fin t.rounds) (i : Fin t.slots) (f : Path t → ℝ)
    (hf : ∀ π π' : Path t,
      (∀ j : t.Port, j.val < (thermalRoundPort t r i).val → π j = π' j) → f π = f π') :
    (∑ π : Path t, probability t π * (f π * thermalRoundCenteredContact t A B live r i π)) = 0 := by
  let u := thermalRoundPort t r i
  let G (s : ℕ) (k : Fin (s₀ + 1)) :=
    if live u s then contactCentered t (contactCovarianceIncrement t A B) u s k else 0
  rw [show (∑ π : Path t, probability t π * (f π * thermalRoundCenteredContact t A B live r i π)) =
      ∑ π : Path t, probability t π * (f π * G (prior t π u.val) (π u)) from rfl,
    pathProbability_contact_expectation t hR u f hf G]
  have hzero (π : Path t) : (∑ k : Fin (s₀ + 1), contactLaw t u (prior t π u.val) k.val *
      G (prior t π u.val) k) = 0 := by
    by_cases hl : live u (prior t π u.val)
    · simpa only [G, ite_eq_left hl] using
        contactCentered_mean_zero t hR (contactCovarianceIncrement t A B) u
          (show prior t π u.val ≤ s₀ from Nat.sub_le _ _)
    · simp only [G, ite_eq_right hl, mul_zero, Finset.sum_const_zero]
  simp only [hzero, mul_zero, Finset.sum_const_zero]

private theorem thermalRoundCenteredContact_test_square (hR : 0 < R) (A B : ℝ)
    (live : t.Port → ℕ → Prop) (r : Fin t.rounds) (i : Fin t.slots) (f : Path t → ℝ)
    (hf : ∀ π π' : Path t,
      (∀ j : t.Port, j.val < (thermalRoundPort t r i).val → π j = π' j) → f π = f π') :
    (∑ π : Path t, probability t π * (f π * thermalRoundCenteredContact t A B live r i π ^ 2)) =
      ∑ π : Path t, probability t π * (f π *
        (let u := thermalRoundPort t r i
         let s := prior t π u.val
         if live u s then contactProjectedVariance t A B u s else 0)) := by
  let u := thermalRoundPort t r i
  let G (s : ℕ) (k : Fin (s₀ + 1)) :=
    (if live u s then contactCentered t (contactCovarianceIncrement t A B) u s k else 0) ^ 2
  rw [show (∑ π : Path t, probability t π * (f π * thermalRoundCenteredContact t A B live r i π ^ 2)) =
      ∑ π : Path t, probability t π * (f π * G (prior t π u.val) (π u)) from rfl,
    pathProbability_contact_expectation t hR u f hf G]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hl : live u (prior t π u.val)
  · simp only [G, u] at hl ⊢
    simp only [ite_eq_left hl, contactProjectedVariance]
  · simp only [G, u] at hl ⊢
    simp only [ite_eq_right hl, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, Finset.sum_const_zero]

private theorem thermalRound_start_le_port (r : Fin t.rounds) (i : Fin t.slots) :
    t.slots * r.val ≤ (thermalRoundPort t r i).val := by
  rw [thermalRoundPort_val]
  exact Nat.le_add_left _ _

/-- The selected martingale sum is centered conditionally on the starting
prefix. The weight can be the indicator of any such prefix event. -/
theorem thermalRoundCenteredProjection_weighted_mean_zero (hR : 0 < R) (A B : ℝ)
    (live : t.Port → ℕ → Prop) (r : Fin t.rounds) (slots : Finset (Fin t.slots)) (w : Path t → ℝ)
    (hw : ∀ π π' : Path t, (∀ j : t.Port, j.val < t.slots * r.val → π j = π' j) → w π = w π') :
    (∑ π : Path t, probability t π * (w π * thermalRoundCenteredProjection t A B live r slots π)) = 0 := by
  simp only [thermalRoundCenteredProjection, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => thermalRoundCenteredContact_test_zero t hR A B live r i w
    (fun π π' h => hw π π' fun j hj => h j (hj.trans_le (thermalRound_start_le_port t r i)))

/-- The second moment of the projected martingale sum is the sum of the actual
conditional contact variances, averaged under any test of the round-start
prefix. The selected slots can be the full round or a frequency tail. -/
theorem thermalRoundCenteredProjection_weighted_secondMoment (hR : 0 < R) (A B : ℝ)
    (live : t.Port → ℕ → Prop) (r : Fin t.rounds) (slots : Finset (Fin t.slots)) (w : Path t → ℝ)
    (hw : ∀ π π' : Path t, (∀ j : t.Port, j.val < t.slots * r.val → π j = π' j) → w π = w π') :
    (∑ π : Path t, probability t π * (w π * thermalRoundCenteredProjection t A B live r slots π ^ 2)) =
      ∑ i ∈ slots, ∑ π : Path t, probability t π * (w π *
        (let u := thermalRoundPort t r i
         let s := prior t π u.val
         if live u s then contactProjectedVariance t A B u s else 0)) := by
  let X (i : Fin t.slots) (π : Path t) := thermalRoundCenteredContact t A B live r i π
  have hcross (i j : Fin t.slots) (hij : i < j) :
      (∑ π : Path t, probability t π * (w π * (X i π * X j π))) = 0 := by
    have hi : (thermalRoundPort t r i).val < (thermalRoundPort t r j).val := by
      simp only [thermalRoundPort_val, add_lt_add_iff_right]
      exact hij
    have hf (π π' : Path t) (h : ∀ u : t.Port,
        u.val < (thermalRoundPort t r j).val → π u = π' u) : w π * X i π = w π' * X i π' := by
      dsimp only [X]
      rw [hw π π' (fun u hu => h u (hu.trans_le (thermalRound_start_le_port t r j))),
        thermalRoundCenteredContact_congr t A B live r i (fun u hu => h u (hu.trans_lt hi))]
    simpa only [mul_assoc, X] using
      thermalRoundCenteredContact_test_zero t hR A B live r j (fun π => w π * X i π) hf
  calc
    _ = ∑ i ∈ slots, ∑ j ∈ slots, ∑ π : Path t, probability t π * (w π * (X i π * X j π)) := by
      simp only [thermalRoundCenteredProjection, X, pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun π _ => ?_
      rw [mul_comm (thermalRoundCenteredContact t A B live r j π)
        (thermalRoundCenteredContact t A B live r i π)]
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single_of_mem i hi]
      · simpa only [X, pow_two] using thermalRoundCenteredContact_test_square t hR A B live r i w
          (fun π π' h => hw π π' fun j hj => h j (hj.trans_le (thermalRound_start_le_port t r i)))
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with hji | hij
        · simpa only [mul_comm (X i _) (X j _)] using hcross j i hji
        · exact hcross i j hij


private theorem contactCentered_covariance_eq (A B : ℝ) (u : t.Port) (s : ℕ)
    (k : Fin (s₀ + 1)) :
    contactCentered t (contactCovarianceIncrement t A B) u s k =
      A * contactCentered t (contactLevelIncrement t d.δ) u s k +
        B * contactCentered t (contactSurprisalIncrement t) u s k := by
  simp only [contactCentered, contactCovarianceIncrement, mul_add, Finset.sum_add_distrib,
    mul_left_comm (contactLaw t u s _) A, mul_left_comm (contactLaw t u s _) B, ← Finset.mul_sum]
  ring

/-- Both coordinates of the actual projected covariance have a common
exponential frequency bound at fixed mesh spacing and a positive rate times
mass floor. -/
theorem contactProjectedVariance_decay_uniform (d : Mesh) {q : ℝ} (hq : 0 < q) (A B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀), 0 < R →
      ∀ (u : t.Port) (s : ℕ), s ≤ s₀ → s ≠ 0 → ¬ exception t u s →
      q ≤ d.rate * massLevel d R s / R →
      contactProjectedVariance t A B u s ≤ C * Real.exp (-(q / 2) * (d.δ * (t.freq u : ℝ))) := by
  obtain ⟨C₁, hC₁, h₁⟩ :=
    contactLevelCentered_secondExp_decay_uniform (d := d) hq (le_refl (0 : ℝ)) (by positivity)
  obtain ⟨C₂, hC₂, h₂⟩ :=
    contactSurprisalCentered_secondExp_decay_uniform (d := d) hq (le_refl (0 : ℝ)) (by norm_num)
  refine ⟨2 * A ^ 2 * C₁ + 2 * B ^ 2 * C₂, by positivity, ?_⟩
  intro F R s₀ t hR u s hs hspos he hmass
  let X := contactCentered t (contactLevelIncrement t d.δ) u s
  let Y := contactCentered t (contactSurprisalIncrement t) u s
  let p (k : Fin (s₀ + 1)) := contactLaw t u s k.val
  let e := Real.exp (-(q / 2) * (d.δ * (t.freq u : ℝ)))
  have hX : (∑ k, p k * X k ^ 2) ≤ C₁ * e := by
    simpa only [p, X, e, zero_mul, Real.exp_zero, mul_one] using h₁ t hR u s hs hspos he hmass
  have hY : (∑ k, p k * Y k ^ 2) ≤ C₂ * e := by
    simpa only [p, Y, e, zero_mul, Real.exp_zero, mul_one] using h₂ t hR u s hs hspos he hmass
  unfold contactProjectedVariance
  calc
    _ ≤ ∑ k, (2 * A ^ 2 * (p k * X k ^ 2) + 2 * B ^ 2 * (p k * Y k ^ 2)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [contactCentered_covariance_eq]
      change p k * (A * X k + B * Y k) ^ 2 ≤ _
      calc
        _ ≤ p k * (2 * (A * X k) ^ 2 + 2 * (B * Y k) ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (A * X k - B * Y k)])
            (contactLaw_nonneg t hR u s k.val)
        _ = _ := by ring
    _ ≤ 2 * A ^ 2 * (C₁ * e) + 2 * B ^ 2 * (C₂ * e) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hX (by positivity))
        (mul_le_mul_of_nonneg_left hY (by positivity))
    _ = _ := by change _ = (2 * A ^ 2 * C₁ + 2 * B ^ 2 * C₂) * e; ring

/-- The high-frequency portion of an actual round has a uniformly small
conditional second moment. The bound is proportional to the mass of the
round-start test and decays geometrically in the frequency index cutoff. -/
theorem thermalRoundCenteredProjection_tail_bound (d : Mesh) {q : ℝ} (hq : 0 < q) (A B : ℝ) :
    ∃ C ≥ 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ {F : Barrier} {R : ℝ} {s₀ : ℕ}
      (t : Schedule F d R s₀), 0 < R → ∀ (r : Fin t.rounds) (J : ℕ)
      (live : t.Port → ℕ → Prop),
      (∀ u s, live u s → s ≠ 0 ∧ ¬ exception t u s ∧ q ≤ d.rate * massLevel d R s / R) →
      ∀ (w : Path t → ℝ), (∀ π, 0 ≤ w π) →
      (∀ π π' : Path t, (∀ j : t.Port, j.val < t.slots * r.val → π j = π' j) → w π = w π') →
      let slots := Finset.univ.filter (fun i : Fin t.slots => J ≤ t.j i - 1)
      (∑ π : Path t, probability t π * (w π * thermalRoundCenteredProjection t A B live r slots π ^ 2)) ≤
        C * ρ ^ J * ∑ π : Path t, probability t π * w π := by
  obtain ⟨D, hD, hdecay⟩ := contactProjectedVariance_decay_uniform d hq A B
  let ρ := Real.exp (-(q / 4) * d.δ)
  have hρ : 0 < ρ := Real.exp_pos _
  have hρ₁ : ρ < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hq (by norm_num))) d.positive.2.1)
  let C := (d.list.card : ℝ) * D * ρ * (1 - ρ)⁻¹
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) hρ.le) (inv_nonneg.mpr (sub_nonneg.mpr hρ₁.le))
  refine ⟨C, hC, ρ, ⟨hρ, hρ₁⟩, ?_⟩
  intro F R s₀ t hR r J live hLive w hw₀ hw
  let slots := Finset.univ.filter (fun i : Fin t.slots => J ≤ t.j i - 1)
  let E := ∑ π : Path t, probability t π * w π
  let M (j : ℕ) := (D * ρ ^ J * ρ) * ρ ^ j
  have hE : 0 ≤ E := Finset.sum_nonneg fun π _ => mul_nonneg (path_probability_nonneg t hR π) (hw₀ π)
  have hM₀ (j : ℕ) : 0 ≤ M j := by dsimp only [M]; positivity
  have hM := (hasSum_geometric_of_lt_one hρ.le hρ₁).mul_left (D * ρ ^ J * ρ)
  have hloc (i : Fin t.slots) (hi : i ∈ slots) (π : Path t) :
      let u := thermalRoundPort t r i
      let s := prior t π u.val
      (if live u s then contactProjectedVariance t A B u s else 0) ≤ M (t.j i - 1) := by
    let u := thermalRoundPort t r i
    let s := prior t π u.val
    change (if live u s then contactProjectedVariance t A B u s else 0) ≤ _
    by_cases hl : live u s
    · obtain ⟨hspos, he, hmass⟩ := hLive u s hl
      have hJ := (Finset.mem_filter.mp hi).2
      have hj : 1 ≤ t.j i := (t.whole.mapsTo (Set.mem_univ i)).2.1
      have hpow : ρ ^ (t.j i) ≤ ρ ^ J := pow_le_pow_of_le_one hρ.le hρ₁.le
        (hJ.trans (Nat.sub_le _ _))
      have hbase : Real.exp (-(q / 2) * (d.δ * (t.freq u : ℝ))) = ρ ^ (t.j i) * ρ ^ (t.j i) := by
        dsimp only [u, ρ]
        rw [Schedule.freq, thermalRoundPort_index, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      rw [ite_eq_left hl]
      calc
        _ ≤ D * Real.exp (-(q / 2) * (d.δ * (t.freq u : ℝ))) :=
          hdecay t hR u s (Nat.sub_le _ _) hspos he hmass
        _ ≤ D * (ρ ^ J * ρ ^ t.j i) := by
          rw [hbase]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) hD
        _ = M (t.j i - 1) := by
          dsimp only [M]
          nth_rw 1 [← Nat.sub_add_cancel hj]
          rw [pow_succ']
          ring
    · simpa only [ite_eq_right hl] using hM₀ (t.j i - 1)
  change (∑ π : Path t, probability t π * (w π * thermalRoundCenteredProjection t A B live r slots π ^ 2)) ≤
    C * ρ ^ J * E
  rw [thermalRoundCenteredProjection_weighted_secondMoment t hR A B live r slots w hw]
  calc
    _ ≤ ∑ i ∈ slots, E * M (t.j i - 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [E, Finset.sum_mul, ← mul_assoc]
      exact Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hloc i hi π)
        (mul_nonneg (path_probability_nonneg t hR π) (hw₀ π))
    _ ≤ E * ((d.list.card : ℝ) * ∑' j, M j) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun i _ _ => hM₀ (t.j i - 1))).trans ?_) hE
      exact thermalSlots_sum_le t M hM.summable hM₀
    _ = _ := by
      rw [hM.tsum_eq]
      dsimp only [C]
      ring

end QG.Scalar.Records
