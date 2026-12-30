import QG.Scalar.Scattering.LateTime.Angles.LateLocal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scalar scale choices for the radial approximation of a separated mode. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

private theorem radial_price_gap {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1)
    {a b j : ℕ} (h : a+b ≤ j) : (s^a)⁻¹ * s^j ≤ s^b := by
  calc
    _ ≤ (s^a)⁻¹ * s^(a+b) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hs.1.le hs.2 h) (inv_nonneg.mpr (pow_nonneg hs.1.le _))
    _ = s^b := by rw [pow_add,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hs.1.ne'),one_mul]

private theorem radial_price_absorb {s X : ℝ} (hs : 0 < s) (h : X*s ≤ 1) (j : ℕ) :
    X*s^(j+1) ≤ s^j := by
  rw [pow_succ,mul_left_comm,mul_comm (s^j)]
  exact mul_le_of_le_one_left (pow_nonneg hs.le _) h

private theorem radial_price_small {X : ℝ} (hX : 0 < X) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), X*s ≤ 1 := by
  filter_upwards [Ioc_mem_nhdsGT (inv_pos.mpr hX)] with s hs
  rw [mul_comm,← le_div_iff₀ hX,one_div]
  exact hs.2

private theorem radial_price_log (H : ℕ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), |Real.log (s^(2*H))| ≤ s⁻¹ := by
  have ht : Tendsto (fun s : ℝ => ((2*H : ℕ) : ℝ) * (Real.log s * s))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Real.rpow_one,mul_zero] using
      (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos).const_mul ((2*H : ℕ) : ℝ)
  have ha : Tendsto (fun s : ℝ => |((2*H : ℕ) : ℝ) * (Real.log s * s)|)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa only [abs_zero] using ht.abs
  filter_upwards [ha.eventually (Iio_mem_nhds one_pos),Ioc_mem_nhdsGT one_pos] with s h hs
  rw [← one_div,le_div_iff₀ hs.1,Real.log_pow]
  have hcast : (0:ℝ) ≤ ((2*H : ℕ) : ℝ) := Nat.cast_nonneg _
  change |((2*H : ℕ) : ℝ) * (Real.log s * s)| < 1 at h
  simpa only [abs_mul,abs_of_nonneg hcast,abs_of_pos hs.1,mul_assoc] using h.le

theorem late_group_radial_price {C K M : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (b d r z p k : ℕ) :
    ∃ q : ℕ, ∀ i : ℕ, ∃ l : ℕ, ∀ H ≥ l, ∀ᶠ s in 𝓝[>] (0:ℝ),
    ∀ t : ℝ, |t| = (s^H)⁻¹ →
    let τ := s^(p+k+1)
    let ε := τ^8
    let D := (s^p)⁻¹
    let L := |t| * s^l + D*(τ^z)⁻¹
    ∃ δ α η : ℝ, δ ∈ Ioc (0:ℝ) α ∧ α ∈ Ioc (0:ℝ) 1 ∧ η ∈ Ioc (0:ℝ) (ε^r) ∧
    1 ≤ |t| * α * η^6 ∧ D+L ≤ D*(|t| * η^3) ∧
    M*(D*τ) + C *
      (2*K*((ε^d)⁻¹*(D+L+|t| * D))*δ + 96*K*((ε^d)⁻¹*D)*η/α) / ε^18 ≤ s^k ∧
    2*K*((ε^b)⁻¹*D)*|Real.log δ| ≤ (s^q)⁻¹ ∧
    2*K*(2*((ε^b)⁻¹)^2*(D+L+|t| *(Real.exp 1 * α)*D))*|Real.log δ| ≤ |t| * s^i := by
  let a := p+k+1
  let e := a*8
  let B := e*b
  let J := e*d+p+18*e
  let W := 1 + M + 4*C*K + 96*C*K + 2*K + 4*K*(3+Real.exp 1) + 3
  have hW : 0 < W := by dsimp only [W]; positivity
  refine ⟨B+p+1+1,?_⟩
  intro i
  let A := B+B+p+1+(i+1)
  let j := J+A+k+1+e*r
  let N := max (3*j+1) A
  let l := N + a*z + (A+6*j) + (J+k+1)
  refine ⟨l,?_⟩
  intro H hl
  filter_upwards [Ioc_mem_nhdsGT one_pos,radial_price_small hW,radial_price_log H]
    with s hs hWs hlog t ht
  let τ := s^a
  let ε := τ^8
  let D := (s^p)⁻¹
  let L := |t| * s^l + D*(τ^z)⁻¹
  let δ := s^(2*H)
  let α := s^A
  let η := s^j
  let P := (ε^d)⁻¹
  let U := (ε^b)⁻¹
  let V := ε^18
  have hτ : 0 < τ := pow_pos hs.1 _
  have hε : 0 < ε := pow_pos hτ _
  have hδ : 0 < δ := pow_pos hs.1 _
  have hα : 0 < α := pow_pos hs.1 _
  have hη : 0 < η := pow_pos hs.1 _
  have hV : 0 < V := pow_pos hε _
  have hD : 0 ≤ D := inv_nonneg.mpr (pow_nonneg hs.1.le _)
  have hP : 0 ≤ P := inv_nonneg.mpr (pow_nonneg hε.le _)
  have hU : 0 ≤ U := inv_nonneg.mpr (pow_nonneg hε.le _)
  have hD₁ : 1 ≤ D := by
    simpa only [inv_one] using inv_anti₀ (pow_pos hs.1 p) (pow_le_one₀ hs.1.le hs.2)
  have hεpow : ε = s^e := by dsimp only [ε,τ,e]; rw [pow_mul]
  have hτpow : τ^z = s^(a*z) := (pow_mul s a z).symm
  have hPpow : P = (s^(e*d))⁻¹ := by dsimp only [P]; rw [hεpow,← pow_mul]
  have hUpow : U = (s^B)⁻¹ := by dsimp only [U,B]; rw [hεpow,← pow_mul]
  have hVpow : V = s^(18*e) := by
    dsimp only [V]
    rw [hεpow,← pow_mul,Nat.mul_comm e]
  have hWs' {X : ℝ} (hX : X ≤ W) : X*s ≤ 1 :=
    (mul_le_mul_of_nonneg_right hX hs.1.le).trans hWs
  have h4 : 0 ≤ 4*C*K := by positivity
  have h96 : 0 ≤ 96*C*K := by positivity
  have hvariationCost : 0 ≤ 4*K*(3+Real.exp 1) := by positivity
  have hsmall3 : 3*s ≤ 1 := hWs' (by dsimp only [W]; linarith only [hM,h4,h96,hK,hvariationCost])
  have htrimScale : 1 ≤ (τ^z)⁻¹ := by
    rw [hτpow]
    simpa only [inv_one] using inv_anti₀ (pow_pos hs.1 (a*z)) (pow_le_one₀ hs.1.le hs.2)
  have hstatic : (τ^z)⁻¹ ≤ |t| * s^N := by
    have hHN : a*z+N ≤ H := by dsimp only [l] at hl; omega
    rw [hτpow,ht]
    calc
      _ = (s^(a*z+N))⁻¹*s^N := by
        rw [show s^(a*z+N) = s^(a*z)*s^N from pow_add _ _ _,mul_inv,mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ hs.1.ne'),mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (inv_anti₀ (pow_pos hs.1 _) (pow_le_pow_of_le_one hs.1.le hs.2 hHN)) (pow_nonneg hs.1.le _)
  have hvar : |t| * s^l ≤ D*(|t| * s^N) := by
    have hNl : N ≤ l := by dsimp only [l]; omega
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.1.le hs.2 hNl) (abs_nonneg _)).trans
      (le_mul_of_one_le_left (by positivity [hs.1]) hD₁)
  have hsum : D+L ≤ 3*(D*(|t| * s^N)) := by
    dsimp only [L]
    have hD' := mul_le_mul_of_nonneg_left (htrimScale.trans hstatic) hD
    rw [mul_one] at hD'
    have htr := mul_le_mul_of_nonneg_left hstatic hD
    linarith only [hD',hvar,htr]
  have hbudget : D+L ≤ D*(|t| * η^3) := by
    have hNj := pow_le_pow_of_le_one hs.1.le hs.2 (le_max_left (3*j+1) A)
    calc
      _ ≤ 3*(D*(|t| * s^N)) := hsum
      _ ≤ 3*(D*(|t| * s^(3*j+1))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hNj (abs_nonneg _)) hD) (by norm_num)
      _ = (3*s)*(D*(|t| * η^3)) := by dsimp only [η]; rw [pow_succ,Nat.mul_comm 3 j,pow_mul]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity [hη]) hsmall3
  have hbudgetα : D+L ≤ 3*(D*(|t| * α)) := by
    exact hsum.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.1.le hs.2 (le_max_right _ _))
        (abs_nonneg _)) hD) (by norm_num))
  have hη₁ : η^3 ≤ 1 := pow_le_one₀ hη.le (pow_le_one₀ hs.1.le hs.2)
  have hbudget₂ : D+L+|t| * D ≤ 2*(|t| * D) := by
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg t) hη₁) hD
    linarith only [hbudget,hh,mul_comm D |t|]
  have hmoment : 1 ≤ |t| * α * η^6 := by
    have hAH : A+6*j ≤ H := by dsimp only [l] at hl; omega
    have hpow : s^H ≤ α*η^6 := by
      dsimp only [α,η]
      rw [← pow_mul,← pow_add,Nat.mul_comm j 6]
      exact pow_le_pow_of_le_one hs.1.le hs.2 hAH
    calc
      _ = (s^H)⁻¹*s^H := (inv_mul_cancel₀ (pow_ne_zero _ hs.1.ne')).symm
      _ ≤ (s^H)⁻¹*(α*η^6) := mul_le_mul_of_nonneg_left hpow (by positivity [hs.1])
      _ = _ := by rw [ht,mul_assoc]
  have hcuterr : P*D*(|t| * δ)/V ≤ s^(k+1) := by
    have hH : J+(k+1) ≤ H := by dsimp only [l] at hl; omega
    have hdate : |t| * δ = s^H := by
      rw [ht]
      change (s^H)⁻¹*s^(2*H) = _
      rw [two_mul,pow_add,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hs.1.ne'),one_mul]
    rw [hdate,hPpow,hVpow]
    change (s^(e*d))⁻¹ * (s^p)⁻¹ * s^H / s^(18*e) ≤ _
    calc
      _ = (s^J)⁻¹*s^H := by dsimp only [J]; rw [pow_add,pow_add,mul_inv,mul_inv,div_eq_mul_inv]; ring
      _ ≤ _ := radial_price_gap hs hH
  have hnearerr : P*D*η/α/V ≤ s^(k+1) := by
    rw [hPpow,hVpow]
    change (s^(e*d))⁻¹ * (s^p)⁻¹ * s^j / s^A / s^(18*e) ≤ _
    calc
      _ = (s^(J+A))⁻¹*s^j := by
        dsimp only [J]
        simp only [pow_add,mul_inv,div_eq_mul_inv]
        ring
      _ ≤ _ := radial_price_gap hs (by dsimp only [j]; omega)
  have hMerr : D*τ = s^(k+1) := by
    dsimp only [D,τ,a]
    rw [show p+k+1 = p+(k+1) by omega,pow_add,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hs.1.ne'),one_mul]
  have herr : M*(D*τ) + C*(2*K*(P*(D+L+|t| * D))*δ + 96*K*(P*D)*η/α)/V ≤ s^k := by
    have hcut : 2*K*(P*(D+L+|t| * D))*δ ≤ 2*K*(P*(2*(|t| * D)))*δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hbudget₂ hP) (by positivity)) hδ.le
    calc
      _ ≤ M*(D*τ) + C*(2*K*(P*(2*(|t| * D)))*δ + 96*K*(P*D)*η/α)/V :=
        add_le_add (le_refl _) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add hcut (le_refl _)) hC) hV.le)
      _ = M*s^(k+1) + (4*C*K)*(P*D*(|t| * δ)/V) + (96*C*K)*(P*D*η/α/V) := by
        rw [hMerr]
        ring
      _ ≤ M*s^(k+1) + (4*C*K)*s^(k+1) + (96*C*K)*s^(k+1) :=
        add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hcuterr h4))
          (mul_le_mul_of_nonneg_left hnearerr h96)
      _ = (M+4*C*K+96*C*K)*s^(k+1) := by ring
      _ ≤ s^k := radial_price_absorb hs.1 (hWs' (by
        dsimp only [W]
        linarith only [hK,hvariationCost])) k
  have hsize : 2*K*(U*D)*|Real.log δ| ≤ (s^(B+p+1+1))⁻¹ := by
    have hK' : 2*K ≤ s⁻¹ := by rw [← one_div,le_div_iff₀ hs.1]; exact hWs' (by
      dsimp only [W]
      linarith only [hM,h4,h96,hvariationCost])
    calc
      _ ≤ 2*K*(U*D)*s⁻¹ := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (2*K)*(s^(B+p+1))⁻¹ := by rw [hUpow]; dsimp only [D]; rw [pow_succ,mul_inv,pow_add,mul_inv]; ring
      _ ≤ s⁻¹*(s^(B+p+1))⁻¹ := mul_le_mul_of_nonneg_right hK' (by positivity [hs.1])
      _ = _ := by simp only [pow_succ,mul_inv]; ring
  have hlipPower : U^2*D*α*s⁻¹ ≤ s^(i+1) := by
    rw [hUpow]
    change ((s^B)⁻¹)^2*(s^p)⁻¹*s^A*s⁻¹ ≤ _
    calc
      _ = (s^(B+B+p+1))⁻¹*s^A := by
        simp only [pow_succ,pow_add,mul_inv]
        ring
      _ ≤ _ := radial_price_gap hs (le_refl _)
  have hlip : 2*K*(2*U^2*(D+L+|t| *(Real.exp 1 * α)*D))*|Real.log δ| ≤ |t| * s^i := by
    have hphase : D+L+|t| *(Real.exp 1 * α)*D ≤ (3+Real.exp 1)*(D*(|t| * α)) :=
      (add_le_add hbudgetα (le_refl (|t| * (Real.exp 1 * α)*D))).trans_eq (by ring)
    have hX : 4*K*(3+Real.exp 1) ≤ W := by
      dsimp only [W]
      linarith only [hM,hK,h4,h96]
    calc
      _ ≤ 2*K*(2*U^2*((3+Real.exp 1)*(D*(|t| * α))))*s⁻¹ := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hphase
          (by positivity)) (by positivity)) hlog (abs_nonneg _) (by positivity)
      _ = |t| * ((4*K*(3+Real.exp 1))*(U^2*D*α*s⁻¹)) := by ring
      _ ≤ |t| * ((4*K*(3+Real.exp 1))*s^(i+1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlipPower (by positivity)) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (radial_price_absorb hs.1 (hWs' hX) _) (abs_nonneg _)
  refine ⟨δ,α,η,⟨hδ,?_⟩,⟨hα,pow_le_one₀ hs.1.le hs.2⟩,⟨hη,?_⟩,
    hmoment,hbudget,herr,hsize,hlip⟩
  · exact pow_le_pow_of_le_one hs.1.le hs.2 (by dsimp only [l] at hl; omega)
  · change s^j ≤ ε^r
    rw [hεpow,← pow_mul]
    exact pow_le_pow_of_le_one hs.1.le hs.2 (by dsimp only [j]; omega)

end QG.Scalar.Scattering
