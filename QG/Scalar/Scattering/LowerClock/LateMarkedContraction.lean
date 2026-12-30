import QG.Scalar.Scattering.Collision.Angular.LateMarkedRow
import QG.Scalar.Scattering.LowerClock.LowerClockMarkedBlock

/-! Cartesian contraction on the lab-energy cut for both marked angular laws. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands

open private mark_squared_cartesian_left_of_row map_marked_cartesian_left_cyclic
  originalDistance_cyclic hardDistance_cyclic from QG.Scalar.Scattering.LowerClock.LowerClockMarkMarginals
open private spectralJacBound spectralJacBound_ne_top from QG.Scalar.Scattering.Collision.Occupation.AddedMarkCartesian
open private measurable_lowerClock_markEntry from QG.Scalar.Scattering.LowerClock.LowerClockBandMeasurable
open private markEnergyCut markedCartesianBound_of_marginals
  from QG.Scalar.Scattering.LowerClock.LowerClockMarkedContraction
open private MarkedCartesianBound.sum from QG.Scalar.Scattering.LowerClock.LowerClockMarkedBlock

private theorem lateMarkedContraction_added_entry (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) (a : Fin 3) :
    markEntry A c false p q i j a = addedMarkSlot A c p q a i j := by
  unfold markEntry addedMarkSlot
  cases j a <;> rfl

private theorem lateMarkedContraction_entry_cyclic (A : CollisionData) (c : Constants)
    (o : Bool) (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) (a : Fin 3) :
    let σ := markedOutputPermutation a
    markEntry A c o p (q ∘ σ) i (j ∘ σ) 2 = markEntry A c o p q i j a := by
  intro σ
  classical
  have hσ : σ 2 = a := markedOutputPermutation_two a
  cases o
  · rw [lateMarkedContraction_added_entry, lateMarkedContraction_added_entry,
      addedMarkSlot_output_permute, hσ]
  · have hs : (∀ b ≠ (2 : Fin 3), j (σ b) = sc) ↔ (∀ b ≠ a, j b = sc) := by
      constructor
      · intro h b hb
        have hne : σ.symm b ≠ 2 := fun he => hb (by rw [← hσ, ← he, σ.apply_symm_apply])
        simpa only [σ.apply_symm_apply] using h (σ.symm b) hne
      · intro h b hb
        exact h (σ b) (fun he => hb (σ.injective (he.trans hσ.symm)))
    simp only [markEntry, Function.comp_apply, hσ, hs]
    cases j a with
    | inr => rfl
    | inl pol =>
      obtain ⟨u, v⟩ := pol
      have he : originalMark A c p (q ∘ σ) 2 u v = originalMark A c p q a u v :=
        originalMark_cyclic_slot A c p q a u v
      simp only [↓reduceIte, he]

private theorem lateMarkedContraction_distance_cyclic (o : Bool) (p : Shell 2) (q : Shell 3)
    (a : Fin 3) :
    markDistance o p (q ∘ markedOutputPermutation a) 2 = markDistance o p q a := by
  cases o
  · exact hardDistance_cyclic p q a
  · exact originalDistance_cyclic p q a

private theorem lateMarkedContraction_entry_zero (A : CollisionData) (c : Constants)
    (hS : A.Rs ≤ 1/2) (o : Bool) (i : Spins 2) (j : Spins 3) (a : Fin 3) :
    ∀ᵐ z ∂conservingMeasure 2 3, z ∉ pairTripleBranchAt a → markEntry A c o z.1 z.2 i j a = 0 := by
  cases o
  · simpa only [lateMarkedContraction_added_entry] using
      ae_addedMarkSlot_eq_zero_off_branch A c hS a i j
  · cases hj : j a with
    | inr => exact ae_of_all _ fun z _ => by simp only [markEntry, hj]
    | inl pol =>
      obtain ⟨u, v⟩ := pol
      by_cases hs : allScalar i ∧ (∀ b ≠ a, j b = sc)
      · filter_upwards [ae_originalMark_eq_zero_off_pairTripleBranchAt A c a u v] with z hz hn
        simp only [markEntry, hj, ite_eq_left hs, ↓reduceIte, hz hn, Complex.ofReal_zero]
      · exact ae_of_all _ fun z _ => by simp only [markEntry, hj, ite_eq_right hs, ↓reduceIte]

private theorem lateMarkedContraction_branch_last : pairTripleBranchAt 2 = pairTripleBranch := by
  have hσ : markedOutputPermutation 2 = Equiv.refl (Fin 3) := by
    ext b
    fin_cases b <;> rfl
  simp [pairTripleBranchAt, hσ]

set_option maxHeartbeats 650000 in
/-- The lab-energy row bound extends to every cyclic slot and hence to the
full marked contraction, uniformly in the smaller support cutoff. -/
theorem late_marked_contraction {c : Constants} {x : Realized c}
    (p : Packets x) (d : ActiveBands.Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) :
    ∃ E > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ b : ℕ, ∀ B ∈ Ioc 0 E, ∀ D ∈ Ioc (0 : ℝ) B,
      ∀ (o : Bool) (k : ℕ) (i : Spins 2) (j : Spins 3),
        MarkedCartesianBound c (fun z => weightedMark A c o (d.angular k) z.1 z.2 i j) D
          (C * B ^ 3 * (1 + |Real.log B|) ^ b / ((k : ℝ) + 1) ^ 2) := by
  obtain ⟨E, hE, R₀, hR₀, b, hrow⟩ := late_marked_row d A c hA hS
  obtain ⟨T, hT, hright⟩ := exists_marked_chart_all_slot_cartesian_right c
  let H := ENNReal.ofReal (((2 * Real.pi) ^ 4)⁻¹) * R₀ * spectralJacBound c 2
  have hH : H ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR₀) (spectralJacBound_ne_top c 2)
  let C := Real.sqrt H.toReal * Real.sqrt T.toReal
  refine ⟨E, hE, 3 * C, by dsimp only [C]; positivity, b, ?_⟩
  intro B hB D hD o k i j
  have hB₀ : 0 ≤ B := hB.1.le
  let Q := B ^ 3 * (1 + |Real.log B|) ^ b / ((k : ℝ) + 1) ^ 2
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  let R := R₀ * ENNReal.ofReal (Q ^ 2)
  let M := H * ENNReal.ofReal (Q ^ 2)
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top hH ENNReal.ofReal_ne_top
  have hR : R ≠ ⊤ := ENNReal.mul_ne_top hR₀ ENNReal.ofReal_ne_top
  have hcast : ENNReal.ofReal (((2 * Real.pi) ^ 4)⁻¹) * R * spectralJacBound c 2 = M := by
    dsimp only [R, H, M]
    ac_rfl
  let K (a : Fin 3) (s : Spins 3) (z : Shell 2 × Shell 3) :=
    (d.angular k (markDistance o z.1 z.2 a) : ℂ) * markEntry A c o z.1 z.2 i s a
  have hK (a : Fin 3) (s : Spins 3) : Measurable (K a s) := by
    have hd : Measurable (fun z : Shell 2 × Shell 3 => markDistance o z.1 z.2 a) := by
      cases o
      · exact measurable_lowerClock_hardDistance a
      · exact measurable_lowerClock_originalDistance a
    exact (Complex.continuous_ofReal.measurable.comp
      ((d.smooth k 0).continuous.measurable.comp hd)).mul
        (measurable_lowerClock_markEntry A c o a i s)
  have hz (a : Fin 3) (s : Spins 3) :
      ∀ᵐ z ∂conservingMeasure 2 3, z ∉ pairTripleBranchAt a → K a s z = 0 := by
    filter_upwards [lateMarkedContraction_entry_zero A c hS o i s a] with z hz hz'
    simp only [K, hz hz', mul_zero]
  have hslot (a : Fin 3) : MarkedCartesianBound c (K a j) D (C * Q) := by
    let σ := markedOutputPermutation a
    let K₀ := K 2 (j ∘ σ)
    have hz₀ : ∀ᵐ z ∂conservingMeasure 2 3, z ∉ pairTripleBranch → K₀ z = 0 := by
      simpa only [K₀, lateMarkedContraction_branch_last] using hz 2 (j ∘ σ)
    have hlast := mark_squared_cartesian_left_of_row c D K₀ (hK 2 (j ∘ σ)) hz₀ hR
      (fun P hP hPD u => hrow B hB P hP (hPD.trans hD.2) u o k i (j ∘ σ))
    rw [hcast] at hlast
    let w (z : Shell 2 × Shell 3) := ENNReal.ofReal (‖K₀ z‖ ^ 2) * ‖jac c z.1‖ₑ ^ 2
    have hw : Measurable w := ((hK 2 (j ∘ σ)).norm.pow_const 2).ennreal_ofReal.mul
      (by unfold jac; fun_prop)
    have he : (fun z : Shell 2 × Shell 3 => ENNReal.ofReal (‖K a j z‖ ^ 2) * ‖jac c z.1‖ₑ ^ 2) =
        w ∘ (fun z => (z.1, z.2 ∘ σ)) := by
      funext z
      simp only [w, K₀, K, σ, Function.comp_apply, lateMarkedContraction_entry_cyclic,
        lateMarkedContraction_distance_cyclic]
    have hleft : (((conservingMeasure 2 3).restrict (markEnergyCut D)).withDensity
        (fun z => ENNReal.ofReal (‖K a j z‖ ^ 2) * ‖jac c z.1‖ₑ ^ 2)).map
          (fun z => c.hbar⁻¹ • z.1) ≤ M • volume := by
      rw [he]
      unfold markEnergyCut
      rw [map_marked_cartesian_left_cyclic c D a w hw]
      exact hlast
    have h := markedCartesianBound_of_marginals p (K a j) (hK a j) a D (hz a j)
      hM hT hleft (hright a)
    have hrate : Real.sqrt M.toReal * Real.sqrt T.toReal = C * Q := by
      dsimp only [M, C]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
        Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_sq hQ]
      ring
    rwa [hrate] at h
  have h := MarkedCartesianBound.sum Finset.univ (fun a => K a j) D (fun _ => C * Q)
    (fun a _ => hslot a)
  have hsum : (∑ _a : Fin 3, C * Q) =
      (3 * C) * B ^ 3 * (1 + |Real.log B|) ^ b / ((k : ℝ) + 1) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    dsimp only [Q]
    ring
  simpa only [hsum, K, weightedMark] using h

end QG.Scalar.Scattering
