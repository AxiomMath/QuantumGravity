import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialMarkedUniform
import QG.Scalar.Scattering.LowerClock.LowerClockGatedSum
import QG.Scalar.Scattering.LowerClock.LowerClockLiftLinearity

/-! Small-threshold prices for the exact gated angular bands at fixed input count. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Scattering Canonical ActiveBands LogMass

variable {c : Constants} {x : Realized c}

open private lowerClock_ordinary_exp_bound lowerClock_occupation_sum_le
  from QG.Scalar.Scattering.LowerClock.LowerClockGatedOrdinarySum
open private lowerClock_zeroLift lowerClock_coefficient_nonneg
  from QG.Scalar.Scattering.LowerClock.LowerClockGatedSum
open private lowerClock_originalHigh lowerClock_otherHigh from QG.Scalar.Scattering.LowerClock.LowerClockBandDomain

private theorem rareReturn_cut_preservesCount (B : ℝ) (M : ℕ) {N : ℕ} {u : x.H.E}
    (hu : finiteCount x N u) : finiteCount x N (LowerClock.cut x B M u) := by
  apply (finiteCount_iff N _).mpr
  intro n hn
  filter_upwards [LowerClock.cut_wave x B M n u, (finiteCount_iff N u).mp hu n hn]
    with k hk hk₀
  simpa only [hk₀, Pi.zero_apply, ite_self] using hk

private theorem rareReturn_band_sum_fixedCount
    (p : Packets x) (d : Data) (A : CollisionData) (ϑ : Cutoff)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    {B : ℝ} (hB : B ∈ Ioo (0 : ℝ) (min (c.mass/2) c.vertex⁻¹))
    (j M N : ℕ) (u v : x.H.E) (hu : finiteCount x N u)
    (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hsf : Summable f) {L : ℝ} (hL : 0 ≤ L)
    (hentry : ∀ r s n : ℕ, 2 ≤ r → 2 ≤ s →
      let U := LowerClock.cut x B M u
      let V := LowerClock.cut x B M v
      let K := block d A c j r s
      ‖RadialForms.lifted x (RadialForms.active p ϑ (some (width d j)) K) n U V‖ ≤
        f r * f s * g n * L) :
    ‖LowerClock.band p A ϑ d j M (LowerClock.cut x B M u) (LowerClock.cut x B M v)‖ ≤
      ((∑' r, f r) * (∑' s, f s) * ∑ n ∈ Finset.range (N+1), g n) * L := by
  let U := LowerClock.cut x B M u
  let V := LowerClock.cut x B M v
  let G (n : ℕ) := if n ∈ Finset.range (N+1) then g n else 0
  have hG (n : ℕ) : 0 ≤ G n := by unfold G; split <;> simp [hg]
  have hsumG : Summable G := summable_of_ne_finset_zero
    (s := Finset.range (N+1)) fun n hn => ite_eq_right hn
  have htsum : ∑' n, G n = ∑ n ∈ Finset.range (N+1), g n := by
    rw [tsum_eq_sum (fun n hn => ite_eq_right hn)]
    exact Finset.sum_congr rfl fun n hn => ite_eq_left hn
  unfold LowerClock.band
  calc
    _ ≤ (∑ a ∈ Finset.Icc 2 M, ∑ b ∈ Finset.Icc 2 M, ∑ n ∈ Finset.range (min a b-1),
          f (a-n) * f (b-n) * G n) * L := by
      simp only [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      have hn' := Finset.mem_range.mp hn
      by_cases hN : n ∈ Finset.range (N+1)
      · simpa only [G, ite_eq_left hN] using hentry (a-n) (b-n) n (by omega) (by omega)
      · have hN' : N < a := by
          rw [Finset.mem_range] at hN
          omega
        have hz := (finiteCount_iff N U).mp (rareReturn_cut_preservesCount B M hu) a hN'
        have he : a-n+n = a := by omega
        have hdomain := lowerClock_allBandDomain p d A hA hS hrows ϑ hB j M u v a ha b hb n hn
        have hzero := lowerClock_lifted_zero_left p (r := a-n) (s := b-n) (by omega)
          (by omega) ϑ (w := some (width d j)) (width_bounds d j) (block d A c j (a-n) (b-n)) n U V
          (he.symm ▸ hz : x.F.wave (a-n+n) U =ᵐ[volume] 0) hdomain
        change ‖RadialForms.lifted x
          (RadialForms.active p ϑ (some (width d j)) (block d A c j (a-n) (b-n))) n U V‖ ≤
          f (a-n) * f (b-n) * G n * L
        rw [hzero, norm_zero, show G n = 0 from ite_eq_right hN, mul_zero, zero_mul]
    _ ≤ _ := by
      rw [← htsum]
      exact mul_le_mul_of_nonneg_right
        (lowerClock_occupation_sum_le M f f G hf hf hG hsf hsf hsumG) hL

/-- The width-one part is linear in the threshold on any prescribed
finite input count, uniformly over the output test count. -/
theorem rareReturn_ordinaryBand_fixedCount (p : Packets x) (d : Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (ϑ : Cutoff) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {B : ℝ}, B ∈ Ioo (0 : ℝ) (min (c.mass/2) c.vertex⁻¹) →
      ∀ M (u v : x.H.E), finiteCount x N u →
        let U := LowerClock.cut x B M u
        let V := LowerClock.cut x B M v
        ‖LowerClock.band p A ϑ d 0 M U V‖ ≤ C * B * ‖U‖ * ‖V‖ := by
  let F (r : ℕ) := Real.exp (-(r : ℝ))
  let G (n : ℕ) := (2 : ℝ)^n * (Fintype.card (Spins n) : ℝ)
  let C := c.vertex * occupationRadialBound ϑ / 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity [vertex_pos c, occupationRadialBound_nonneg ϑ]
  let Q := (∑' r, F r) * (∑' s, F s) * ∑ n ∈ Finset.range (N+1), G n
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    exact mul_nonneg (mul_nonneg (tsum_nonneg (fun _ => Real.exp_nonneg _))
      (tsum_nonneg (fun _ => Real.exp_nonneg _))) (Finset.sum_nonneg fun _ _ => by dsimp only [G]; positivity)
  refine ⟨Q * C, mul_nonneg hQ hC, ?_⟩
  intro B hB M u v hu U V
  let L := C * B * ‖U‖ * ‖V‖
  have hL : 0 ≤ L := by dsimp only [L]; positivity [hB.1]
  refine (rareReturn_band_sum_fixedCount p d A ϑ hA hS hrows hB 0 M N u v hu F G
    (fun _ => Real.exp_nonneg _) (fun _ => by dsimp only [G]; positivity) Real.summable_exp_neg_nat
      hL ?_).trans_eq (by dsimp only [Q, L]; ring)
  intro r s n hr hs
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hs
  refine (lowerClock_ordinarySections_bound p A hrows ϑ a b n M hB.1 u v).2.trans ?_
  have hc := coefficient_le_exp_count (2+a) (2+b) n
  have hrw := lowerClock_ordinary_exp_bound hr hs
  have hD : 0 ≤ gateActiveCap c B n := (gateActiveCap_pos hB.1 n).le
  have hcoef := (mul_le_mul_of_nonneg_right hc (Real.exp_nonneg (-((2+a+(2+b) : ℕ) : ℝ)^3)))
  have hc' : RadialForms.coefficient (2+a) (2+b) n * Real.exp (-((2+a+(2+b) : ℕ) : ℝ)^3) ≤
      F (2+a) * F (2+b) * (2 : ℝ)^n := by
    refine hcoef.trans ?_
    rw [pow_add, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hrw (by positivity)
  let R := C * ‖U‖ * ‖V‖
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  calc
    _ = (RadialForms.coefficient (2+a) (2+b) n * Real.exp (-((2+a+(2+b) : ℕ) : ℝ)^3)) *
          ((Fintype.card (Spins n) : ℝ) * gateActiveCap c B n) * R := by
            dsimp only [R, C, U, V]; ring
    _ ≤ (F (2+a) * F (2+b) * (2 : ℝ)^n) *
          ((Fintype.card (Spins n) : ℝ) * B) * R :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hc' (mul_le_mul_of_nonneg_left (gateActiveCap_le n) (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) hD) (by dsimp only [F]; positivity)) hR
    _ = _ := by dsimp only [R, G, L]; ring

/-- Both positive angular band families have a common linear price at
fixed input count and retain the inverse-square angular summability. -/
theorem rareReturn_positiveBand_fixedCount (p : Packets x) (d : Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (ϑ : Cutoff) (N : ℕ) :
    ∃ E > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {B : ℝ}, B ∈ Ioc 0 E →
      ∀ M (u v : x.H.E) (k : ℕ) (o : Bool), finiteCount x N u →
        let U := LowerClock.cut x B M u
        let V := LowerClock.cut x B M v
        let j := if o then 2*k+1 else (2*k+1)+1
        ‖LowerClock.band p A ϑ d j M U V‖ ≤ C * B * ‖U‖ * ‖V‖ / ((k : ℝ)+1)^2 := by
  obtain ⟨E₀, hE₀, C₀, hC₀, hpair⟩ := lowerClock_pairLift_gated_bound p d A ϑ
  obtain ⟨C₁, hC₁, hmark⟩ := rareReturn_lowerClock_markedLift_uniform p d A hA hS ϑ
  let E := min E₀ (min (c.mass / 4) (c.vertex⁻¹ / 2))
  have hmass := planck_pos c
  have hvertex := vertex_pos c
  let F (r : ℕ) : ℝ := if r ≤ 3 then 1 else 0
  let α (o : Bool) := if o then c.mass⁻¹ else c.vertex
  let P (n : ℕ) := C₀ * RadialForms.coefficient 2 2 n * (Fintype.card (Spins n) : ℝ)
  let R (o : Bool) (n : ℕ) :=
    C₁ * RadialForms.coefficient 2 3 n * (Fintype.card (Spins n) : ℝ) * α o
  let G (n : ℕ) := P n + R true n + R false n
  have hF (r : ℕ) : 0 ≤ F r := by dsimp only [F]; split <;> norm_num
  have hα (o : Bool) : 0 ≤ α o := by cases o <;> simp [α, hmass.le, hvertex.le]
  have hP (n : ℕ) : 0 ≤ P n := by dsimp only [P]; positivity [lowerClock_coefficient_nonneg 2 2 n]
  have hR (o : Bool) (n : ℕ) : 0 ≤ R o n := by
    dsimp only [R]
    positivity [lowerClock_coefficient_nonneg 2 3 n, hα o]
  have hG (n : ℕ) : 0 ≤ G n := add_nonneg (add_nonneg (hP n) (hR true n)) (hR false n)
  have hsumF : Summable F := by
    refine summable_of_ne_finset_zero (s := Finset.range 4) fun r hr => ?_
    simp only [Finset.mem_range] at hr
    simp [F, show ¬r ≤ 3 by omega]
  let C := (∑' r, F r) * (∑' s, F s) * ∑ n ∈ Finset.range (N+1), G n
  refine ⟨E, lt_min hE₀ (lt_min (by positivity) (by positivity)), C,
    mul_nonneg (mul_nonneg (tsum_nonneg hF) (tsum_nonneg hF)) (Finset.sum_nonneg fun i _ => hG i), ?_⟩
  intro B hB M u v k o hu U V j
  have hB₀ : B ∈ Ioc 0 E₀ := ⟨hB.1, hB.2.trans (min_le_left _ _)⟩
  have hB₁ : B ∈ Ioo (0 : ℝ) (min (c.mass / 2) c.vertex⁻¹) := by
    refine ⟨hB.1, lt_min ?_ ?_⟩
    · exact ((hB.2.trans (min_le_right _ _)).trans (min_le_left _ _)).trans_lt (by linarith)
    · exact ((hB.2.trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt
        (by linarith [inv_pos.mpr hvertex])
  let K₀ := B * ‖U‖ * ‖V‖ / ((k : ℝ)+1)^2
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity [hB.1]
  refine (rareReturn_band_sum_fixedCount p d A ϑ hA hS hrows hB₁ j M N u v hu F G
    hF hG hsumF hK₀ ?_).trans_eq (by dsimp only [C, K₀]; ring)
  intro r s n hr hs
  let K := block d A c j r s
  change ‖RadialForms.lifted x (RadialForms.active p ϑ (some (width d j)) K) n U V‖ ≤
    F r * F s * G n * K₀
  have hp' : P n * K₀ ≤ G n * K₀ :=
    mul_le_mul_of_nonneg_right (by dsimp only [G]; linarith [hR true n, hR false n]) hK₀
  have hm' (q : Bool) : R q n * K₀ ≤ G n * K₀ := by
    cases q <;> exact mul_le_mul_of_nonneg_right (by dsimp only [G]; linarith [hP n, hR true n, hR false n]) hK₀
  let D := gateActiveCap c B n
  have hD : 0 ≤ D := (gateActiveCap_pos hB.1 n).le
  have hb : D ≤ B := gateActiveCap_le n
  have hsqrt (o : Bool) :
      Real.sqrt ((if o then D / c.mass else c.vertex * D)^5) ≤ α o * B := by
    let t := if o then D / c.mass else c.vertex * D
    have ht : t = α o * D := by cases o <;> simp [t, α, div_eq_mul_inv, mul_comm]
    have ht₀ : 0 ≤ t := by rw [ht]; exact mul_nonneg (hα o) hD
    have ht₁ : t ≤ 1 := by
      cases o
      · change c.vertex * D ≤ 1
        exact (mul_le_mul_of_nonneg_left (hb.trans ((hB₁.2.trans_le (min_le_right _ _)).le))
          hvertex.le).trans_eq (mul_inv_cancel₀ hvertex.ne')
      · exact (div_le_one hmass).mpr (hb.trans ((hB₁.2.trans_le (min_le_left _ _)).le.trans (by linarith)))
    have hle : Real.sqrt (t^5) ≤ t := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨ht₀, ?_⟩
      rw [show (5 : ℕ) = 2+3 by decide, pow_add]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ ht₀ ht₁) (sq_nonneg t)
    exact hle.trans (ht.trans_le (mul_le_mul_of_nonneg_left hb (hα o)))
  have hp'' := (hpair B hB₀ k n M u v).trans
    (show _ ≤ G n * K₀ by
      refine (?_ : _ ≤ P n * K₀).trans hp'
      calc
        _ ≤ C₀ * RadialForms.coefficient 2 2 n * (Fintype.card (Spins n) : ℝ) *
              (B / ((k : ℝ)+1)^2) * ‖U‖ * ‖V‖ := by
          gcongr
          exact hP n
        _ = _ := by dsimp only [P, K₀]; ring)
  have hw : WidthValid (some (width d j)) := width_bounds d j
  have hm := hmark hB₁ o k n M u v _ hw
  have hprice :
      C₁ * RadialForms.coefficient 2 3 n * (Fintype.card (Spins n) : ℝ) *
        (Real.sqrt ((if o then D / c.mass else c.vertex * D)^5) / ((k : ℝ)+1)^2) * ‖U‖ * ‖V‖ ≤
        G n * K₀ := by
    refine (?_ : _ ≤ R o n * K₀).trans (hm' o)
    calc
      _ ≤ C₁ * RadialForms.coefficient 2 3 n * (Fintype.card (Spins n) : ℝ) *
             (α o * B / ((k : ℝ)+1)^2) * ‖U‖ * ‖V‖ := by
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

end QG.Scalar.Fields
