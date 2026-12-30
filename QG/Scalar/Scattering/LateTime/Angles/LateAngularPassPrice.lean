import QG.Scalar.Scattering.LateTime.Groups.LateGroupRadialPrice

/-! Scalar choices for the angular pass on a separated mode. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

open private radial_price_gap radial_price_absorb radial_price_small
  from QG.Scalar.Scattering.LateTime.Groups.LateGroupRadialPrice

theorem late_angular_pass_price {M h : ℝ} (hM : 0 ≤ M) (hh : 0 < h)
    (a b z p k : ℕ) :
    ∃ q : ℕ, ∀ i : ℕ, ∃ l : ℕ, ∀ H ≥ l, ∀ᶠ s in 𝓝[>] (0:ℝ),
    ∀ t : ℝ, |t| = (s^H)⁻¹ →
    let τ := s^(p+k+1)
    let ε := τ^8
    let D := (s^p)⁻¹
    let L := |t| * s^l + D*(τ^z)⁻¹
    ∃ α ∈ Ioc (0:ℝ) ε, ∃ η ∈ Ioc (0:ℝ) (α^b),
      (η ∈ Ioc (0:ℝ) 1 ∧ 2*η ≤ ε^2 ∧ 16*η^2 ≤ ε^10 ∧
        1 ≤ |t/h| * η^8 ∧ 8*(D+L) ≤ D*(|t/h| * η^3)) ∧
      M*(D*τ)+2*D*ε ≤ s^k ∧ (ε^a)⁻¹*D ≤ (s^q)⁻¹ ∧
        (ε^a)⁻¹*(D+L+|t| *α*D) ≤ |t| *s^i := by
  let u := p+k+1
  let e := u*8
  let q := e*a+p
  let W := M+24+24*h
  have hW : 0 < W := by dsimp only [W]; positivity
  refine ⟨q, fun i => ?_⟩
  let A := e+q+i+1
  let j := A*b+5*e+1
  let N := max (j*3+1) A
  let l := N+u*z+j*8+1
  refine ⟨l, fun H hH => ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos, radial_price_small hW] with s hs hWs t ht
  let τ := s^u
  let ε := τ^8
  let D := (s^p)⁻¹
  let L := |t| * s^l + D*(τ^z)⁻¹
  let α := s^A
  let η := s^j
  have hD₁ : 1 ≤ D := (one_le_inv₀ (pow_pos hs.1 _)).mpr (pow_le_one₀ hs.1.le hs.2)
  have hD : 0 ≤ D := zero_le_one.trans hD₁
  have hε : 0 < ε := pow_pos (pow_pos hs.1 _) _
  have hη : 0 < η := pow_pos hs.1 _
  have hα : 0 < α := pow_pos hs.1 _
  have hεpow : ε = s^e := (pow_mul s u 8).symm
  have hτpow : τ^z = s^(u*z) := (pow_mul s u z).symm
  have hsmall {X : ℝ} (hX : X ≤ W) : X*s ≤ 1 :=
    (mul_le_mul_of_nonneg_right hX hs.1.le).trans hWs
  have hdate {m n : ℕ} (hle : m+n ≤ H) : (s^m)⁻¹ ≤ |t| * s^n := by
    rw [ht]
    calc
      _ = (s^(m+n))⁻¹*s^n := by
        rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_pos hs.1 n).ne', mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (inv_anti₀ (pow_pos hs.1 _) (pow_le_pow_of_le_one hs.1.le hs.2 hle)) (pow_nonneg hs.1.le _)
  have htrim : (τ^z)⁻¹ ≤ |t| * s^N := by
    rw [hτpow]
    exact hdate (by dsimp only [l] at hH; omega)
  have htrim₁ : 1 ≤ (τ^z)⁻¹ := by
    rw [hτpow]
    exact (one_le_inv₀ (pow_pos hs.1 _)).mpr (pow_le_one₀ hs.1.le hs.2)
  have hlscale : |t| * s^l ≤ D*(|t| * s^N) := by
    have hNl : N ≤ l := by dsimp only [l]; omega
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.1.le hs.2 hNl) (abs_nonneg _)).trans
      (le_mul_of_one_le_left (mul_nonneg (abs_nonneg _) (pow_nonneg hs.1.le _)) hD₁)
  have hsum : D+L ≤ 3*(D*(|t| * s^N)) := by
    have hD' := mul_le_mul_of_nonneg_left (htrim₁.trans htrim) hD
    rw [mul_one] at hD'
    have htrim' := mul_le_mul_of_nonneg_left htrim hD
    dsimp only [L]
    linarith only [hD', hlscale, htrim']
  have hsum_le {n : ℕ} (hn : n ≤ N) : D+L ≤ 3*(D*(|t| * s^n)) :=
    hsum.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.1.le hs.2 hn)
        (abs_nonneg _)) hD) (by norm_num))
  have hmoment : 1 ≤ |t/h| * η^8 := by
    rw [abs_div, abs_of_pos hh, div_mul_eq_mul_div, one_le_div hh]
    have hhsmall : h ≤ s⁻¹ := by
      rw [← one_div, le_div_iff₀ hs.1]
      exact hsmall (by dsimp only [W]; linarith only [hM, hh])
    exact hhsmall.trans (by
      simpa only [pow_one, η, ← pow_mul] using
        (hdate (m := 1) (n := j*8) (by dsimp only [l] at hH; omega)))
  have hbudget : 8*(D+L) ≤ D*(|t/h| * η^3) := by
    calc
      _ ≤ 8*(3*(D*(|t| * s^(j*3+1)))) :=
        mul_le_mul_of_nonneg_left (hsum_le (le_max_left _ _)) (by norm_num)
      _ = (24*h*s)*(D*(|t/h| * η^3)) := by
        rw [abs_div, abs_of_pos hh, pow_succ, pow_mul]
        dsimp only [η]
        field_simp [hh.ne']
        ring
      _ ≤ _ := mul_le_of_le_one_left
        (mul_nonneg hD (mul_nonneg (abs_nonneg _) (pow_nonneg hη.le _)))
        (hsmall (by dsimp only [W]; linarith only [hM]))
  have hηtwo : 2*η ≤ ε^2 := by
    have hj : e*2+1 ≤ j := by dsimp only [j]; omega
    rw [hεpow, ← pow_mul]
    calc
      _ ≤ 2*s^(e*2+1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hs.1.le hs.2 hj) (by norm_num)
      _ ≤ _ := radial_price_absorb hs.1
        (hsmall (by dsimp only [W]; linarith only [hM, hh])) _
  have hηten : 16*η^2 ≤ ε^10 := by
    have hj : e*10+1 ≤ j*2 := by dsimp only [j]; omega
    change 16*(s^j)^2 ≤ ε^10
    rw [hεpow, ← pow_mul s e 10, ← pow_mul s j 2]
    calc
      _ ≤ 16*s^(e*10+1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hs.1.le hs.2 hj) (by norm_num)
      _ ≤ _ := radial_price_absorb hs.1
        (hsmall (by dsimp only [W]; linarith only [hM, hh])) _
  have hτerr : D*τ ≤ s^(k+1) := radial_price_gap hs (by dsimp only [u]; omega)
  have hεerr : D*ε ≤ s^(k+1) := by
    rw [hεpow]
    exact radial_price_gap hs (by dsimp only [e, u]; omega)
  have herr : M*(D*τ)+2*D*ε ≤ s^k := by
    calc
      _ = M*(D*τ) + 2*(D*ε) := by ring
      _ ≤ M*s^(k+1) + 2*s^(k+1) := add_le_add
        (mul_le_mul_of_nonneg_left hτerr hM)
        (mul_le_mul_of_nonneg_left hεerr (by norm_num))
      _ = (M+2)*s^(k+1) := by ring
      _ ≤ _ := radial_price_absorb hs.1
        (hsmall (by dsimp only [W]; linarith only [hh])) _
  have hsize : (ε^a)⁻¹*D = (s^q)⁻¹ := by
    rw [hεpow, ← pow_mul]
    dsimp only [D, q]
    rw [pow_add, mul_inv]
  have hlip : (ε^a)⁻¹*(D+L+|t| *α*D) ≤ |t| *s^i := by
    have hphase : D+L+|t| *α*D ≤ 4*(D*(|t| *α)) :=
      (add_le_add (hsum_le (le_max_right _ _)) le_rfl).trans_eq (by dsimp only [α]; ring)
    have hpower : (s^q)⁻¹*α ≤ s^(i+1) :=
      radial_price_gap hs (by dsimp only [A]; omega)
    calc
      _ ≤ (ε^a)⁻¹*(4*(D*(|t| *α))) :=
        mul_le_mul_of_nonneg_left hphase (inv_nonneg.mpr (pow_nonneg hε.le _))
      _ = |t| * (4*((ε^a)⁻¹*D*α)) := by ring
      _ ≤ |t| * (4*s^(i+1)) := by
        rw [hsize]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpower (by norm_num))
          (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (radial_price_absorb hs.1 (hsmall (by dsimp only [W]; linarith only [hM, hh])) _)
        (abs_nonneg _)
  refine ⟨α, ⟨hα, ?_⟩, η, ⟨hη, ?_⟩,
    ⟨⟨hη, pow_le_one₀ hs.1.le hs.2⟩, hηtwo, hηten, hmoment, hbudget⟩,
    herr, hsize.le, hlip⟩
  · change α ≤ ε
    rw [hεpow]
    exact pow_le_pow_of_le_one hs.1.le hs.2 (by dsimp only [A]; omega)
  · change s^j ≤ (s^A)^b
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hs.1.le hs.2 (by dsimp only [j]; omega)

end QG.Scalar.Scattering
