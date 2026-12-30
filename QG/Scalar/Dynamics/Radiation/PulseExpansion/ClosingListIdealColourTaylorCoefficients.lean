import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTaylorAlgebra

/-! Taylor coefficients with literal supports and uniform norm majorants. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private idealColourTaylorLabels idealColourTaylorLp idealColourTaylorPolar
  idealColourTaylorPolar_norm from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTaylorAlgebra
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert}

private theorem idealColourTaylor_coefficients (S : Sectors H) (c : Constants) (A : Op H)
    {K D : ℝ} (hA : (3/c.hbar)*‖A‖ ≤ K) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (m : ℕ) (I : ℕ → Set Space3) (hI : ∀ i j, i ≤ j → j ≤ m → I i ⊆ I j)
    (hMeas : ∀ j ≤ m, MeasurableSet (I j))
    (hStep : ∀ j < m, ∀ {u v : Amp} (hu : Amplitude u) (hv : Amplitude v),
      (∀ k ∉ I j, u k = 0) → (∀ k ∉ I j, v k = 0) →
      ∀ᵐ k ∂volume, k ∉ I (j+1) → idealColourVelocityPolar S c A hu hv k = 0)
    {X₀ : Amp} (hX₀ : Amplitude X₀) (hSupp : ∀ k ∉ I 0, X₀ k = 0) (hX : normAmp X₀ ≤ D) :
    ∃ f : ℕ → idealColourTaylorLabels, (f 0 : Amp) = X₀ ∧
      (∀ j ≤ m, ∀ k ∉ I j, (f j : Amp) k = 0) ∧
      (∀ j ≤ m, normAmp (f j) ≤ D*(K*D)^j) ∧
      ∀ j < m, ((j : ℝ)+1) • idealColourTaylorLp (f (j+1)) =
        ∑ i ∈ Finset.range (j+1), idealColourTaylorPolar S c A (f i) (f (j-i)) := by
  induction m with
  | zero =>
    refine ⟨fun _ => ⟨X₀, hX₀⟩, rfl, ?_, ?_, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    · intro j hj
      simpa only [Nat.eq_zero_of_le_zero hj] using hSupp
    · intro j hj
      simpa only [Nat.eq_zero_of_le_zero hj, pow_zero, mul_one] using hX
  | succ n ih =>
    obtain ⟨f, h₀, hSuppF, hNorm, hRec⟩ := ih
      (fun i j hij hj => hI i j hij (hj.trans (Nat.le_succ n)))
      (fun j hj => hMeas j (hj.trans (Nat.le_succ n)))
      (fun j hj => hStep j (hj.trans (Nat.lt_succ_self n)))
    let B := idealColourTaylorPolar S c A
    let q := K*D
    let inv : ℝ := 1/((n : ℝ)+1)
    let clip (i : ℕ) : idealColourTaylorLabels :=
      let hi := idealColourVelocityPolar_amplitude S c A (f i).property (f (n-i)).property
      ⟨(I (n+1)).indicator (idealColourVelocityPolar S c A (f i).property (f (n-i)).property),
        amplitude_indicator hi (hMeas (n+1) le_rfl)⟩
    have hClip (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
        idealColourTaylorLp (clip i) = B (f i) (f (n-i)) := by
      have h₁ : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h₂ : n-i ≤ n := Nat.sub_le _ _
      have hI₁ (k : Space3) (hk : k ∉ I n) : (f i : Amp) k = 0 :=
        hSuppF i h₁ k (fun hm => hk (hI i n h₁ (Nat.le_succ n) hm))
      have hI₂ (k : Space3) (hk : k ∉ I n) : (f (n-i) : Amp) k = 0 :=
        hSuppF (n-i) h₂ k (fun hm => hk (hI (n-i) n h₂ (Nat.le_succ n) hm))
      have hAE := hStep n (Nat.lt_succ_self n) (f i).property (f (n-i)).property hI₁ hI₂
      apply ampLp_congr (clip i).property (idealColourVelocityPolar_amplitude S c A _ _)
      filter_upwards [hAE] with k hk
      change (I (n+1)).indicator _ k = _
      by_cases hm : k ∈ I (n+1)
      · rw [indicator_of_mem hm]
      · rw [indicator_of_notMem hm, hk hm]
    let new : idealColourTaylorLabels := inv • ∑ i ∈ Finset.range (n+1), clip i
    have hNewSupp : ∀ k ∉ I (n+1), (new : Amp) k = 0 := by
      intro k hk
      change inv • (idealColourTaylorLabels.subtype (∑ i ∈ Finset.range (n+1), clip i)) k = 0
      rw [map_sum, Finset.sum_apply]
      simp only [clip, Submodule.subtype_apply, indicator_of_notMem hk, Finset.sum_const_zero, smul_zero]
    have hNewLp : idealColourTaylorLp new = inv • ∑ i ∈ Finset.range (n+1), B (f i) (f (n-i)) := by
      dsimp only [new]
      rw [map_smul, map_sum]
      congr 1
      exact Finset.sum_congr rfl hClip
    have hSize : 0 < (n : ℝ)+1 := by positivity
    have hNewNorm : normAmp (new : Amp) ≤ D*q^(n+1) := by
      have hTerm (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
          ‖B (f i) (f (n-i))‖ ≤ K*D^2*q^n := by
        have h₁ : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h₂ : n-i ≤ n := Nat.sub_le _ _
        calc
          _ ≤ K * normAmp (f i) * normAmp (f (n-i)) := idealColourTaylorPolar_norm S c A hA _ _
          _ ≤ K*(D*q^i)*(D*q^(n-i)) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hNorm i h₁) hK) (hNorm _ h₂)
              (Real.sqrt_nonneg _) (by dsimp only [q]; positivity)
          _ = K*D^2*(q^i*q^(n-i)) := by ring
          _ = K*D^2*q^n := by rw [← pow_add, Nat.add_sub_of_le h₁]
      have hSum : ‖∑ i ∈ Finset.range (n+1), B (f i) (f (n-i))‖ ≤ ((n : ℝ)+1)*(K*D^2*q^n) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hTerm).trans_eq ?_)
        simp
      rw [← ampLp_norm new.property, show ampLp (new : Amp) = idealColourTaylorLp new from rfl, hNewLp,
        norm_smul, Real.norm_of_nonneg (by dsimp only [inv]; positivity)]
      calc
        _ ≤ inv * (((n : ℝ)+1)*(K*D^2*q^n)) :=
          mul_le_mul_of_nonneg_left hSum (by dsimp only [inv]; positivity)
        _ = _ := by rw [← mul_assoc, one_div_mul_cancel hSize.ne', one_mul, pow_succ]; dsimp only [q]; ring
    let g := Function.update f (n+1) new
    have hg (j : ℕ) (hj : j ≤ n) : g j = f j := Function.update_of_ne (by omega) _ _
    have hgNew : g (n+1) = new := Function.update_self _ _ _
    refine ⟨g, by rw [hg 0 (Nat.zero_le n)]; exact h₀, ?_, ?_, ?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le hj with he | hl
      · rw [he, hgNew]
        exact hNewSupp
      · rw [hg j (Nat.lt_succ_iff.mp hl)]
        exact hSuppF j (Nat.lt_succ_iff.mp hl)
    · intro j hj
      rcases Nat.eq_or_lt_of_le hj with he | hl
      · rw [he, hgNew]
        exact hNewNorm
      · rw [hg j (Nat.lt_succ_iff.mp hl)]
        exact hNorm j (Nat.lt_succ_iff.mp hl)
    · intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp hj
      have hSum : (∑ i ∈ Finset.range (j+1), B (g i) (g (j-i))) =
          ∑ i ∈ Finset.range (j+1), B (f i) (f (j-i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hg i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hjn),
          hg (j-i) ((Nat.sub_le _ _).trans hjn)]
      change _ = ∑ i ∈ Finset.range (j+1), B (g i) (g (j-i))
      rw [hSum]
      rcases Nat.eq_or_lt_of_le hjn with he | hl
      · subst j
        rw [hgNew, hNewLp, smul_smul, mul_one_div_cancel hSize.ne', one_smul]
      · rw [hg (j+1) hl]
        exact hRec j hl

end QG.Scalar.Dynamics.Radiation
