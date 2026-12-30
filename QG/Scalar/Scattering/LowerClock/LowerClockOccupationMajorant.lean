import QG.Scalar.Scattering.LowerClock.LowerClockGatedSum

/-! Per-lift occupation majorants on the physical lower-clock gate. -/

noncomputable section

open Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands LogMass

variable {c : Constants} {x : Realized c}

open private lowerClock_ordinary_exp_bound from QG.Scalar.Scattering.LowerClock.LowerClockGatedOrdinarySum
open private lowerClock_zeroLift lowerClock_coefficient_nonneg from QG.Scalar.Scattering.LowerClock.LowerClockGatedSum
open private lowerClock_originalHigh lowerClock_otherHigh from QG.Scalar.Scattering.LowerClock.LowerClockBandDomain

private theorem lowerClock_ordinary_occupationMajorant (p : Packets x) (d : Data)
    (A : CollisionData) (hrows : LowerOrdinaryRows p A) (ϑ : Cutoff)
    {B : ℝ} (hB : 0 < B) :
    ∃ f g : ℕ → ℝ, Summable f ∧ Summable g ∧ (∀ i, 0 ≤ f i) ∧ (∀ i, 0 ≤ g i) ∧
      ∀ N u v r s n, 2 ≤ r → 2 ≤ s →
        let U := LowerClock.cut x B N u
        let V := LowerClock.cut x B N v
        ‖RadialForms.lifted x (RadialForms.active p ϑ (some (width d 0)) (block d A c 0 r s))
          n U V‖ ≤ f r * f s * g n * (‖U‖ * ‖V‖) := by
  let F (r : ℕ) := Real.exp (-(r : ℝ))
  let G (n : ℕ) := (2 : ℝ)^n * (Fintype.card (Spins n) : ℝ) * gateActiveCap c B n
  let C := c.vertex * occupationRadialBound ϑ / 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity [vertex_pos c, occupationRadialBound_nonneg ϑ]
  refine ⟨F, fun n => G n * C, Real.summable_exp_neg_nat,
    (lowerClock_summable_gate_weight c B hB).mul_right C, fun _ => Real.exp_nonneg _, fun n => ?_, ?_⟩
  · dsimp only [G]
    positivity [(gateActiveCap_pos (c := c) hB n).le]
  intro N u v r s n hr hs U V
  have hr' : r = 2 + (r - 2) := by omega
  have hs' : s = 2 + (s - 2) := by omega
  let K := C * ‖U‖ * ‖V‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  rw [hr', hs']
  refine (lowerClock_ordinarySections_bound p A hrows ϑ (r-2) (s-2) n N hB u v).2.trans ?_
  have hp := coefficient_le_exp_count (2+(r-2)) (2+(s-2)) n
  have he := lowerClock_ordinary_exp_bound (show 2 ≤ 2+(r-2) by omega) (show 2 ≤ 2+(s-2) by omega)
  have hcap : 0 ≤ (Fintype.card (Spins n) : ℝ) * gateActiveCap c B n :=
    mul_nonneg (Nat.cast_nonneg _) (gateActiveCap_pos (c := c) hB n).le
  calc
    _ = (RadialForms.coefficient (2+(r-2)) (2+(s-2)) n * Real.exp (-↑(2+(r-2)+(2+(s-2)))^3)) *
      ((Fintype.card (Spins n) : ℝ) * gateActiveCap c B n) * K := by dsimp only [K, C, U, V]; ring
    _ ≤ (((2 : ℝ)^(2+(r-2)+(2+(s-2))) * Real.exp (-↑(2+(r-2)+(2+(s-2)))^3)) * (2 : ℝ)^n) *
      ((Fintype.card (Spins n) : ℝ) * gateActiveCap c B n) * K := by
      rw [mul_right_comm ((2 : ℝ)^(2+(r-2)+(2+(s-2)))), ← pow_add]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)) hcap) hK
    _ ≤ _ := by
      have hn : 0 ≤ (2 : ℝ)^n := by positivity
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hn) hcap) hK
      convert h using 1
      dsimp only [F, G, K]
      ring

private theorem lowerClock_positive_occupationMajorant (p : Packets x) (d : Data)
    (A : CollisionData) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (ϑ : Cutoff) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E,
      ∃ f g : ℕ → ℝ, Summable f ∧ Summable g ∧ (∀ i, 0 ≤ f i) ∧ (∀ i, 0 ≤ g i) ∧
      ∀ N u v (k : ℕ) (o : Bool) r s n, 2 ≤ r → 2 ≤ s →
        let U := LowerClock.cut x B N u
        let V := LowerClock.cut x B N v
        let j := if o then 2*k+1 else (2*k+1)+1
        let K := block d A c j r s
        ‖RadialForms.lifted x (RadialForms.active p ϑ (some (width d j)) K) n U V‖ ≤
          f r * f s * g n * (‖U‖ * ‖V‖ / ((k : ℝ)+1)^2) := by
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
  refine ⟨F, G, hsumF, hsumG, hF, hG, ?_⟩
  intro N u v k o r s n hr hs U V j K
  let K₀ := ‖U‖ * ‖V‖ / ((k : ℝ)+1)^2
  have hK₀ : 0 ≤ K₀ := div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _)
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


/-- Each prescribed band has a product of three summable occupation
majorants, uniformly in the finite cutoff used to test a lift. -/
theorem lowerClock_band_occupationMajorant (p : Packets x) (d : Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (ϑ : Cutoff) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ b : ℕ,
      ∃ f g : ℕ → ℝ, Summable f ∧ Summable g ∧ (∀ i, 0 ≤ f i) ∧ (∀ i, 0 ≤ g i) ∧
      ∀ N u v r s n, 2 ≤ r → 2 ≤ s →
        let U := LowerClock.cut x B N u
        let V := LowerClock.cut x B N v
        ‖RadialForms.lifted x (RadialForms.active p ϑ (some (width d b)) (block d A c b r s))
          n U V‖ ≤ f r * f s * g n * (‖U‖ * ‖V‖) := by
  obtain ⟨E, hE, hpositive⟩ := lowerClock_positive_occupationMajorant p d A hA hS ϑ
  refine ⟨E, hE, fun B hB b => ?_⟩
  rcases b with _ | b
  · exact lowerClock_ordinary_occupationMajorant p d A hrows ϑ hB.1
  obtain ⟨f, g, hf, hg, hf₀, hg₀, h⟩ := hpositive B hB
  let k := b/2
  let q := ((k : ℝ)+1)^2
  have hq : 0 ≤ q := sq_nonneg _
  refine ⟨f, fun n => g n / q, hf, hg.div_const q, hf₀, fun n => div_nonneg (hg₀ n) hq, ?_⟩
  intro N u v r s n hr hs U V
  let o := decide (b % 2 = 0)
  have he : (if o then 2*k+1 else (2*k+1)+1) = b+1 := by
    have hdiv := Nat.mod_add_div b 2
    have hmod := Nat.mod_lt b (by decide : 0 < 2)
    by_cases hb : b % 2 = 0
    · simp only [o, hb, decide_true, ↓reduceIte, k]
      omega
    · simp only [o, hb, decide_false, Bool.false_eq_true, ↓reduceIte, k]
      omega
  have H := h N u v k o r s n hr hs
  dsimp only at H
  rw [he] at H
  exact H.trans_eq (by dsimp only [q, U, V]; ring)

end QG.Scalar.Scattering
