import QG.Scalar.Scattering.LowerClock.LowerClockBandSum
import QG.Scalar.Scattering.LowerClock.LowerClockGatedOrdinarySum
import QG.Scalar.Scattering.LowerClock.LowerClockMarkedLiftBound
import QG.Scalar.Scattering.LowerClock.LowerClockPairLiftBound

/-! Absolute angular summation on the actual finite lower-clock gate. -/

noncomputable section
open Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands LogMass

variable {c : Constants} {x : Realized c}

open private lowerClock_originalHigh lowerClock_otherHigh from QG.Scalar.Scattering.LowerClock.LowerClockBandDomain

open private lowerClock_occupation_sum_le from QG.Scalar.Scattering.LowerClock.LowerClockGatedOrdinarySum
open private hasSum_interleave from QG.Canonical.ActiveBands

private theorem lowerClock_zeroLift (p : Packets x) (ϑ : Cutoff) (w : Option ℝ)
    {r s : ℕ} {K : KernelRS r s} (hK : K = 0) (n : ℕ) (u v : x.H.E) :
    RadialForms.lifted x (RadialForms.active p ϑ w K) n u v = 0 := by
  rw [hK]
  simp [RadialForms.lifted, RadialForms.active, RadialForms.entry, contraction]

private theorem lowerClock_coefficient_nonneg (r s n : ℕ) :
    0 ≤ RadialForms.coefficient r s n := by
  unfold RadialForms.coefficient
  positivity

/-- Both positive band families have a common inverse-square majorant
independent of the finite occupation cutoff. -/
theorem lowerClock_gatedPositiveBand_bound (p : Packets x) (d : Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (ϑ : Cutoff) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∃ C ≥ (0 : ℝ), ∀ N u v (k : ℕ) (o : Bool),
      let U := LowerClock.cut x B N u
      let V := LowerClock.cut x B N v
      let j := if o then 2*k+1 else (2*k+1)+1
      ‖LowerClock.band p A ϑ d j N U V‖ ≤ C * ‖U‖ * ‖V‖ / ((k : ℝ)+1)^2 := by
  obtain ⟨E₀, hE₀, C₀, hC₀, hpair⟩ := lowerClock_pairLift_gated_bound p d A ϑ
  let E := min E₀ (min (c.mass / 4) (c.vertex⁻¹ / 2))
  have hmass := planck_pos c
  have hvertex := vertex_pos c
  refine ⟨E, lt_min hE₀ (lt_min (by positivity) (by positivity)), ?_⟩
  intro B hB
  have hB₀ : B ∈ Ioc 0 E₀ := ⟨hB.1, hB.2.trans (min_le_left _ _)⟩
  have hB₁ : B ∈ Ioo (0 : ℝ) (min (c.mass / 2) c.vertex⁻¹) := by
    refine ⟨hB.1, lt_min ?_ ?_⟩
    · exact ((hB.2.trans (min_le_right _ _)).trans (min_le_left _ _)).trans_lt (by linarith)
    · exact ((hB.2.trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt
        (by linarith [inv_pos.mpr hvertex])
  obtain ⟨C₁, hC₁, hmark⟩ := lowerClock_markedLift_gated_bound p d A hA hS ϑ hB₁
  let P (n : ℕ) := C₀ * RadialForms.coefficient 2 2 n * (Fintype.card (Spins n) : ℝ) *
    gateActiveCap c B n
  let t (o : Bool) (n : ℕ) :=
    if o then gateActiveCap c B n / c.mass else c.vertex * gateActiveCap c B n
  let M (o : Bool) (n : ℕ) :=
    C₁ * RadialForms.coefficient 2 3 n * (Fintype.card (Spins n) : ℝ) * Real.sqrt (t o n ^ 5)
  have hP (n : ℕ) : 0 ≤ P n := by
    dsimp only [P]
    positivity [lowerClock_coefficient_nonneg 2 2 n, (gateActiveCap_pos (c := c) hB.1 n).le]
  have hM (o : Bool) (n : ℕ) : 0 ≤ M o n := by
    dsimp only [M]
    positivity [lowerClock_coefficient_nonneg 2 3 n]
  have hsumP : Summable P := by
    convert (lowerClock_summable_lift_gate c B hB.1 2 2).mul_left C₀ using 1
    funext n
    dsimp only [P]
    ring
  have hsumM (o : Bool) : Summable (M o) := by
    let α := if o then c.mass⁻¹ else c.vertex
    refine ((lowerClock_summable_lift_gate c B hB.1 2 3).mul_left (C₁ * α)).of_nonneg_of_le
      (hM o) fun n => ?_
    have hD : 0 ≤ gateActiveCap c B n := (gateActiveCap_pos hB.1 n).le
    have ht₀ : 0 ≤ t o n := by
      cases o
      · exact mul_nonneg hvertex.le hD
      · exact div_nonneg hD hmass.le
    have ht₁ : t o n ≤ 1 := by
      cases o
      · have hcap := (gateActiveCap_le (c := c) n).trans
          (hB₁.2.trans_le (min_le_right _ _)).le
        change c.vertex * gateActiveCap c B n ≤ 1
        calc
          _ ≤ c.vertex * c.vertex⁻¹ := mul_le_mul_of_nonneg_left hcap hvertex.le
          _ = 1 := mul_inv_cancel₀ hvertex.ne'
      · exact (div_le_one hmass).2
          ((gateActiveCap_le n).trans ((hB₁.2.trans_le (min_le_left _ _)).le.trans (by linarith)))
    have hsqrt : Real.sqrt (t o n ^ 5) ≤ t o n := by
      apply (Real.sqrt_le_iff).2
      refine ⟨ht₀, ?_⟩
      rw [show (5 : ℕ) = 2+3 by decide, pow_add]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ ht₀ ht₁) (sq_nonneg (t o n))
    have ht : t o n = α * gateActiveCap c B n := by
      cases o <;> simp [t, α, div_eq_mul_inv, mul_comm]
    change M o n ≤ C₁ * α * (RadialForms.coefficient 2 3 n *
      (Fintype.card (Spins n) : ℝ) * gateActiveCap c B n)
    calc
      _ ≤ C₁ * RadialForms.coefficient 2 3 n * (Fintype.card (Spins n) : ℝ) * t o n :=
        mul_le_mul_of_nonneg_left hsqrt
          (mul_nonneg (mul_nonneg hC₁ (lowerClock_coefficient_nonneg 2 3 n)) (Nat.cast_nonneg _))
      _ = _ := by rw [ht]; ring
  let F (r : ℕ) : ℝ := if r ≤ 3 then 1 else 0
  let G (n : ℕ) := P n + M true n + M false n
  have hF (r : ℕ) : 0 ≤ F r := by dsimp only [F]; split <;> norm_num
  have hG (n : ℕ) : 0 ≤ G n := add_nonneg (add_nonneg (hP n) (hM true n)) (hM false n)
  have hsumF : Summable F := by
    refine summable_of_ne_finset_zero (s := Finset.range 4) fun r hr => ?_
    simp only [Finset.mem_range] at hr
    simp [F, show ¬r ≤ 3 by omega]
  have hsumG : Summable G := (hsumP.add (hsumM true)).add (hsumM false)
  let C := (∑' r, F r) * (∑' s, F s) * ∑' n, G n
  refine ⟨C, mul_nonneg (mul_nonneg (tsum_nonneg hF) (tsum_nonneg hF)) (tsum_nonneg hG), ?_⟩
  intro N u v k o U V j
  let K₀ := ‖U‖ * ‖V‖ / ((k : ℝ)+1)^2
  have hK₀ : 0 ≤ K₀ := div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _)
  suffices hentry : ∀ (r s n : ℕ), 2 ≤ r → 2 ≤ s →
      let K := block d A c j r s
      ‖RadialForms.lifted x (RadialForms.active p ϑ (some (width d j)) K) n U V‖ ≤
        F r * F s * G n * K₀ by
    unfold LowerClock.band
    calc
      _ ≤ (∑ a ∈ Finset.Icc 2 N, ∑ b ∈ Finset.Icc 2 N, ∑ n ∈ Finset.range (min a b-1),
            F (a-n) * F (b-n) * G n) * K₀ := by
        simp only [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        have hn' := Finset.mem_range.mp hn
        exact hentry (a-n) (b-n) n (by omega) (by omega)
      _ ≤ C * K₀ :=
        mul_le_mul_of_nonneg_right (lowerClock_occupation_sum_le N F F G hF hF hG hsumF hsumF hsumG) hK₀
      _ = _ := by dsimp only [K₀]; ring
  intro r s n hr hs K
  have hp' : P n * K₀ ≤ G n * K₀ :=
    mul_le_mul_of_nonneg_right (by dsimp only [G]; linarith [hM true n, hM false n]) hK₀
  have hm' (q : Bool) : M q n * K₀ ≤ G n * K₀ := by
    cases q <;> exact mul_le_mul_of_nonneg_right (by dsimp only [G]; linarith [hP n, hM true n, hM false n]) hK₀
  have hp'' := ((hpair B hB₀ k n N u v).trans_eq
    (show _ = P n * K₀ by dsimp only [P, U, V, K₀]; ring)).trans hp'
  have hm'' (q : Bool) (w : Option ℝ) (hw : WidthValid w) :=
    hmark q k n N u v w hw
  have hw : WidthValid (some (width d j)) := width_bounds d j
  have hL : ‖RadialForms.lifted x
      (RadialForms.active p ϑ (some (width d j)) (weightedMark A c o (d.angular k))) n U V‖ ≤ G n * K₀ :=
    ((hm'' o _ hw).1.trans_eq (by dsimp only [M, t, U, V, K₀]; ring)).trans (hm' o)
  have hR : ‖RadialForms.lifted x (RadialForms.active p ϑ (some (width d j))
      (fun q p j i => conj (weightedMark A c o (d.angular k) p q i j))) n U V‖ ≤ G n * K₀ :=
    ((hm'' o _ hw).2.trans_eq (by dsimp only [M, t, U, V, K₀]; ring)).trans (hm' o)
  have hz (hK : K = 0) : ‖RadialForms.lifted x
      (RadialForms.active p ϑ (some (width d j)) K) n U V‖ ≤ F r * F s * G n * K₀ := by
    rw [lowerClock_zeroLift p ϑ _ hK, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hF r) (hF s)) (hG n)) hK₀
  cases o
  · have hblock : block d A c j = otherLaw A c (d.angular k) := block_other d A c k
    by_cases h23 : r = 2 ∧ s = 3
    · obtain ⟨rfl, rfl⟩ := h23
      simpa [F, K, hblock, otherLaw] using hL
    by_cases h32 : r = 3 ∧ s = 2
    · obtain ⟨rfl, rfl⟩ := h32
      simpa [F, K, hblock, otherLaw] using hR
    apply hz
    unfold K
    rw [hblock]
    by_cases hhigh : 4 ≤ r ∨ 4 ≤ s
    · exact lowerClock_otherHigh A c _ hr hs hhigh
    · have he : (r = 2 ∧ s = 2) ∨ (r = 3 ∧ s = 3) := by omega
      rcases he with h | h <;> rw [h.1, h.2] <;> rfl
  · have hblock : block d A c j = originalLaw A c (d.angular k) := block_original d A c k
    by_cases h22 : r = 2 ∧ s = 2
    · obtain ⟨rfl, rfl⟩ := h22
      rw [show F 2 = 1 by norm_num [F]]
      simp only [one_mul]
      exact hp''
    by_cases h23 : r = 2 ∧ s = 3
    · obtain ⟨rfl, rfl⟩ := h23
      simpa [F, K, hblock, originalLaw] using hL
    by_cases h32 : r = 3 ∧ s = 2
    · obtain ⟨rfl, rfl⟩ := h32
      simpa [F, K, hblock, originalLaw] using hR
    apply hz
    unfold K
    rw [hblock]
    by_cases hhigh : 4 ≤ r ∨ 4 ≤ s
    · exact lowerClock_originalHigh A c _ hr hs hhigh
    · have he : r = 3 ∧ s = 3 := by omega
      rw [he.1, he.2]
      rfl

private theorem lowerClock_positiveSeries {f : ℕ → ℂ} {D : ℝ}
    (h : ∀ (k : ℕ) (o : Bool), ‖f (if o then 2*k+1 else (2*k+1)+1)‖ ≤ D / ((k : ℝ)+1)^2)
    (o : Bool) :
    let g k := f (if o then 2*k+1 else (2*k+1)+1)
    HasSum g (∑' k, g k) ∧ ‖∑' k, g k‖ ≤ D * ∑' k : ℕ, 1 / ((k : ℝ)+1)^2 := by
  intro g
  let w (k : ℕ) : ℝ := 1 / ((k : ℝ)+1)^2
  have hw : Summable w := by
    have hs := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
    simpa only [w, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hs
  have hmajor := hw.hasSum.mul_left D
  have hbound (k : ℕ) : ‖g k‖ ≤ D * w k := by
    simpa only [w, div_eq_mul_inv, one_mul] using h k o
  have hsum := (Summable.of_norm_bounded hmajor.summable hbound).hasSum
  exact ⟨hsum, hsum.norm_le_of_bounded hmajor hbound⟩

/-- The actual canonical adjusted entry has a Fock norm
bound independent of the finite occupation cutoff. -/
theorem lowerClock_gatedBand_hasSum_bound (p : Packets x) (d : Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A) (ϑ : Cutoff) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∃ C ≥ (0 : ℝ), ∀ N u v,
      let U := LowerClock.cut x B N u
      let V := LowerClock.cut x B N v
      let f j := LowerClock.band p A ϑ d j N U V
      HasSum f (∑' j, f j) ∧ ‖∑' j, f j‖ ≤ C * ‖U‖ * ‖V‖ := by
  obtain ⟨E, hE, hpos⟩ := lowerClock_gatedPositiveBand_bound p d A hA hS ϑ
  refine ⟨E, hE, ?_⟩
  intro B hB
  obtain ⟨C₀, hC₀, hord⟩ := lowerClock_gatedOrdinaryBand_bound p d A hrows ϑ hB.1
  obtain ⟨C₁, hC₁, hpos⟩ := hpos B hB
  let S := ∑' k : ℕ, 1 / ((k : ℝ)+1)^2
  have hCS : 0 ≤ C₁ * S := mul_nonneg hC₁ (tsum_nonneg fun k => div_nonneg zero_le_one (sq_nonneg _))
  refine ⟨C₁ * S + C₁ * S + C₀, add_nonneg (add_nonneg hCS hCS) hC₀, ?_⟩
  intro N u v U V f
  have hf := lowerClock_positiveSeries (f := f) (hpos N u v)
  have hfull := hasSum_interleave (f := f) (hf true).1 (hf false).1
  refine ⟨hfull.summable.hasSum, ?_⟩
  rw [hfull.tsum_eq]
  calc
    _ ≤ (‖∑' k, f (2*k+1)‖ + ‖∑' k, f ((2*k+1)+1)‖) + ‖f 0‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (C₁ * ‖U‖ * ‖V‖) * S + (C₁ * ‖U‖ * ‖V‖) * S + C₀ * ‖U‖ * ‖V‖ :=
      add_le_add (add_le_add (hf true).2 (hf false).2) (hord N u v)
    _ = _ := by ring

theorem lowerClock_gatedBand_hasSum (p : Packets x) (d : Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (ϑ : Cutoff) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ N u v,
      let U := LowerClock.cut x B N u
      let V := LowerClock.cut x B N v
      HasSum (fun j => LowerClock.band p A ϑ d j N U V)
        (∑' j, LowerClock.band p A ϑ d j N U V) := by
  obtain ⟨E, hE, hpos⟩ := lowerClock_gatedPositiveBand_bound p d A hA hS ϑ
  refine ⟨E, hE, ?_⟩
  intro B hB N u v U V
  obtain ⟨C, _, hpos⟩ := hpos B hB
  let f j := LowerClock.band p A ϑ d j N U V
  have hf := lowerClock_positiveSeries (f := f) (hpos N u v)
  exact (hasSum_interleave (f := f) (hf true).1 (hf false).1).summable.hasSum

end QG.Scalar.Scattering
