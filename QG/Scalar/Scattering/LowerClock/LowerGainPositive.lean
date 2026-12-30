import QG.Scalar.Scattering.LowerClock.LowerGainPair
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialGrowingBand

/-! Almost quadratic lab-energy gain for both positive lower band families. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Fields Canonical ActiveBands LogMass

variable {c : Constants} {x : Realized c}

open private rareReturn_summable_gaussian_fraction rareReturn_gaussian_gate_power
  rareReturn_band_sum_uniform from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialGrowingBand
open private lowerClock_zeroLift lowerClock_coefficient_nonneg
  from QG.Scalar.Scattering.LowerClock.LowerClockGatedSum
open private lowerClock_originalHigh lowerClock_otherHigh
  from QG.Scalar.Scattering.LowerClock.LowerClockBandDomain

/-- Both positive lower band families retain the inverse-square angular
price and any lab-energy power strictly between one and two. -/
theorem lowerGain_positiveBand_uniform (p : Packets x) (d : Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2)
    (ϑ : Cutoff) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∃ E > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {B : ℝ}, B ∈ Ioc 0 E →
      ∀ M (u v : x.H.E) (k : ℕ) (o : Bool),
        let U := LowerClock.cut x B M u
        let V := LowerClock.cut x B M v
        let j := if o then 2*k+1 else (2*k+1)+1
        ‖LowerClock.band p A ϑ d j M U V‖ ≤ C * B^(2-ρ) * ‖U‖ * ‖V‖ / ((k : ℝ)+1)^2 := by
  obtain ⟨E₀, hE₀, C₀, hC₀, hpair⟩ := lowerGain_pairLift_gated_bound p d A ϑ
    (half_pos hρ) (by linarith : ρ/2 < 1)
  obtain ⟨C₁, hC₁, hmark⟩ := rareReturn_lowerClock_markedLift_uniform p d A hA hS ϑ
  let E := min (min E₀ 1) (min (c.mass / 4) (c.vertex⁻¹ / 2))
  have hmass := planck_pos c
  have hvertex := vertex_pos c
  let F (r : ℕ) : ℝ := if r ≤ 3 then 1 else 0
  let α (o : Bool) := if o then c.mass⁻¹ else c.vertex
  let P (n : ℕ) := C₀ * RadialForms.coefficient 2 2 n * (Fintype.card (Spins n) : ℝ)
  let R (o : Bool) (n : ℕ) :=
    C₁ * RadialForms.coefficient 2 3 n * (Fintype.card (Spins n) : ℝ) * (α o)^2
  let H (n : ℕ) := c.mass^(ρ/2) * Real.exp (-(ρ/2) * ((n : ℝ)+2)^2)
  let G (n : ℕ) := (P n + R true n + R false n) * H n
  let A₀ : ℝ := C₀ * (2 : ℝ)^4 + C₁ * (2 : ℝ)^5 * (α true)^2 + C₁ * (2 : ℝ)^5 * (α false)^2
  have hF (r : ℕ) : 0 ≤ F r := by dsimp only [F]; split <;> norm_num
  have hα (o : Bool) : 0 ≤ α o := by cases o <;> simp [α, hmass.le, hvertex.le]
  have hP (n : ℕ) : 0 ≤ P n := by dsimp only [P]; positivity [lowerClock_coefficient_nonneg 2 2 n]
  have hR (o : Bool) (n : ℕ) : 0 ≤ R o n := by
    dsimp only [R]
    positivity [lowerClock_coefficient_nonneg 2 3 n]
  have hH (n : ℕ) : 0 ≤ H n := by dsimp only [H]; positivity
  have hG (n : ℕ) : 0 ≤ G n := mul_nonneg (add_nonneg (add_nonneg (hP n) (hR true n)) (hR false n)) (hH n)
  have hsumG : Summable G := by
    have hbase := (rareReturn_summable_gaussian_fraction (half_pos hρ)).mul_left (A₀ * c.mass^(ρ/2))
    refine hbase.of_nonneg_of_le hG fun n => ?_
    have hc r s := coefficient_le_exp_count r s n
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc 2 2) hC₀.le)
      (Nat.cast_nonneg (Fintype.card (Spins n)))
    have h₂ o := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc 2 3) hC₁.le)
        (Nat.cast_nonneg (Fintype.card (Spins n)))) (sq_nonneg (α o))
    have ht := mul_le_mul_of_nonneg_right (add_le_add (add_le_add h₁ (h₂ true)) (h₂ false)) (hH n)
    refine ht.trans_eq ?_
    simp only [A₀,H,pow_add]
    ring
  have hsumF : Summable F := by
    refine summable_of_ne_finset_zero (s := Finset.range 4) fun r hr => ?_
    simp only [Finset.mem_range] at hr
    simp [F, show ¬r ≤ 3 by omega]
  let C := (∑' r, F r) * (∑' s, F s) * ∑' n, G n
  refine ⟨E, lt_min (lt_min hE₀ zero_lt_one) (lt_min (by positivity) (by positivity)), C,
    mul_nonneg (mul_nonneg (tsum_nonneg hF) (tsum_nonneg hF)) (tsum_nonneg hG), ?_⟩
  intro B hB M u v k o U V j
  have hB₀ : B ∈ Ioc 0 E₀ := ⟨hB.1, (hB.2.trans (min_le_left _ _)).trans (min_le_left _ _)⟩
  have hBone : B ≤ 1 := (hB.2.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hB₁ : B ∈ Ioo (0 : ℝ) (min (c.mass / 2) c.vertex⁻¹) := by
    refine ⟨hB.1, lt_min ?_ ?_⟩
    · exact ((hB.2.trans (min_le_right _ _)).trans (min_le_left _ _)).trans_lt (by linarith)
    · exact ((hB.2.trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt
        (by linarith [inv_pos.mpr hvertex])
  let K₀ := B^(2-ρ) * ‖U‖ * ‖V‖ / ((k : ℝ)+1)^2
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity [hB.1]
  refine (rareReturn_band_sum_uniform p d A ϑ B j M u v F G
    hF hG hsumF hsumG hK₀ ?_).trans_eq (by dsimp only [C, K₀]; ring)
  intro r s n hr hs
  let K := block d A c j r s
  change ‖RadialForms.lifted x (RadialForms.active p ϑ (some (width d j)) K) n U V‖ ≤
    F r * F s * G n * K₀
  have hp' : (P n * H n) * K₀ ≤ G n * K₀ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hR true n, hR false n]) (hH n)) hK₀
  have hm' (q : Bool) : (R q n * H n) * K₀ ≤ G n * K₀ := by
    cases q <;> exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [hP n, hR true n, hR false n]) (hH n)) hK₀
  let D := gateActiveCap c B n
  have hD₀ : 0 < D := gateActiveCap_pos hB.1 n
  have hD : 0 ≤ D := hD₀.le
  have hb : D ≤ B := gateActiveCap_le n
  have hgate : D^(2-ρ/2) ≤ H n * B^(2-ρ) := by
    have hbase : D ≤ H n * B^(1-ρ/2) :=
      rareReturn_gaussian_gate_power (half_pos hρ).le (by linarith) hB.1 n
    calc
      _ = D * D^(1-ρ/2) := by
        rw [show 2-ρ/2 = 1+(1-ρ/2) by ring, Real.rpow_add hD₀, Real.rpow_one]
      _ ≤ (H n * B^(1-ρ/2)) * B^(1-ρ/2) :=
        mul_le_mul hbase (Real.rpow_le_rpow hD hb (by linarith)) (Real.rpow_nonneg hD _)
          (mul_nonneg (hH n) (Real.rpow_nonneg hB.1.le _))
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hB.1, show (1-ρ/2)+(1-ρ/2) = 2-ρ by ring]
  have hgateSq : D^2 ≤ H n * B^(2-ρ) := by
    have hpow : D^(2 : ℝ) ≤ D^(2-ρ/2) :=
      Real.rpow_le_rpow_of_exponent_ge hD₀ (hb.trans hBone) (by linarith)
    rw [Real.rpow_ofNat] at hpow
    exact hpow.trans hgate
  have hsqrt (o : Bool) :
      Real.sqrt ((if o then D / c.mass else c.vertex * D)^5) ≤ (α o)^2 * (H n * B^(2-ρ)) := by
    let t := if o then D / c.mass else c.vertex * D
    have ht : t = α o * D := by cases o <;> simp [t, α, div_eq_mul_inv, mul_comm]
    have ht₀ : 0 ≤ t := by rw [ht]; exact mul_nonneg (hα o) hD
    have ht₁ : t ≤ 1 := by
      cases o
      · change c.vertex * D ≤ 1
        exact (mul_le_mul_of_nonneg_left (hb.trans ((hB₁.2.trans_le (min_le_right _ _)).le))
          hvertex.le).trans_eq (mul_inv_cancel₀ hvertex.ne')
      · exact (div_le_one hmass).mpr (hb.trans ((hB₁.2.trans_le (min_le_left _ _)).le.trans (by linarith)))
    have hle : Real.sqrt (t^5) ≤ t^2 := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨sq_nonneg t, ?_⟩
      rw [← pow_mul, show (2 : ℕ)*2 = 4 by decide, show (5 : ℕ) = 4+1 by decide, pow_add, pow_one]
      exact mul_le_of_le_one_right (pow_nonneg ht₀ _) ht₁
    calc
      _ ≤ t^2 := hle
      _ = (α o)^2 * D^2 := by rw [ht, mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left hgateSq (sq_nonneg _)
  have hp'' := (hpair B hB₀ k n M u v).trans
    (show _ ≤ G n * K₀ by
      refine (?_ : _ ≤ (P n * H n) * K₀).trans hp'
      calc
        _ ≤ C₀ * RadialForms.coefficient 2 2 n * (Fintype.card (Spins n) : ℝ) *
              ((H n * B^(2-ρ)) / ((k : ℝ)+1)^2) * ‖U‖ * ‖V‖ := by
          gcongr
          exact hP n
        _ = _ := by dsimp only [P, K₀]; ring)
  have hw : WidthValid (some (width d j)) := width_bounds d j
  have hm := hmark hB₁ o k n M u v _ hw
  have hprice :
      C₁ * RadialForms.coefficient 2 3 n * (Fintype.card (Spins n) : ℝ) *
        (Real.sqrt ((if o then D / c.mass else c.vertex * D)^5) / ((k : ℝ)+1)^2) * ‖U‖ * ‖V‖ ≤
        G n * K₀ := by
    refine (?_ : _ ≤ R o n * H n * K₀).trans (hm' o)
    calc
      _ ≤ C₁ * RadialForms.coefficient 2 3 n * (Fintype.card (Spins n) : ℝ) *
             ((α o)^2 * (H n * B^(2-ρ)) / ((k : ℝ)+1)^2) * ‖U‖ * ‖V‖ := by
        gcongr
        · exact mul_nonneg (mul_nonneg hC₁ (lowerClock_coefficient_nonneg 2 3 n)) (Nat.cast_nonneg _)
        · exact hsqrt o
      _ = _ := by dsimp only [R, K₀]; ring
  have hL := hm.1.trans hprice
  have hR' := hm.2.trans hprice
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
      simpa [F, K, hblock, otherLaw] using hR'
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
      simpa [F, K, hblock, originalLaw] using hR'
    apply hz
    unfold K
    rw [hblock]
    by_cases hhigh : 4 ≤ r ∨ 4 ≤ s
    · exact lowerClock_originalHigh A c _ hr hs hhigh
    · have he : r = 3 ∧ s = 3 := by omega
      rw [he.1, he.2]
      rfl

end QG.Scalar.Scattering
