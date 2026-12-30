import QG.Scalar.Scattering.LateTime.Groups.LatePass
import QG.Scalar.Scattering.LateTime.Groups.LateGroupSample
import QG.Scalar.Scattering.LateTime.Waves.LateManyAction
import QG.Scalar.Scattering.LateTime.Waves.LateManyApprox

/-! A uniform pass extends to a series with polynomial finite truncations
and the stated norm tail on its input waves. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

private theorem late_many_series_pow_cancel {s : ℝ} (hs : 0 < s) (a b : ℕ) :
    (s^a)⁻¹ * s^(a+b) = s^b := by
  rw [pow_add,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hs.ne'),one_mul]

theorem late_many_series {c : Constants} {x : Realized c} {N : ℕ} {T : ℕ → Op x.H}
    (h : LatePass (LateManyWave x N) (LateManyWave x N) T)
    (htail : ∃ E₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r : ℕ,
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ S : Finset ℕ, (S.card : ℝ) ≤ C / η^r ∧
        ∀ {t D L : ℝ} {u : x.H.E}, 0 ≤ D → 0 ≤ L → LateManyWave x N t E₀ D L u →
        ‖(∑' j, T j) u - ∑ j ∈ S, T j u‖ ≤ C * D * η) :
    LateManyAction x N N (∑' j, T j) := by
  obtain ⟨E₀,hE₀,C,hC,r,htail⟩ := htail
  intro F hF
  obtain ⟨E₁,hE₁,hact⟩ := h.act F hF
  refine ⟨min E₀ E₁,lt_min hE₀ hE₁,?_⟩
  intro p k
  let a := p+k+1
  let J := a*r+1
  obtain ⟨q,hq⟩ := hact p (k+1+J)
  refine ⟨q+J,?_⟩
  intro b
  obtain ⟨l,hl⟩ := hq (b+J)
  refine ⟨l,?_⟩
  intro H hH
  have hpos : 0 < 2*(C+1) := by positivity
  have hlim := late_group_power (b := a) (by dsimp only [a]; omega)
  filter_upwards [hlim.eventually htail,hl H hH,Ioc_mem_nhdsGT (inv_pos.mpr hpos)]
    with s hsTail hsPass hs t ht u hu
  let D := (s^p)⁻¹
  let L := |t| * s^l
  have hD : 0 ≤ D := inv_nonneg.mpr (pow_nonneg hs.1.le _)
  have hL : 0 ≤ L := by dsimp only [L]; positivity [hs.1]
  have hsmall : (C+1)*s ≤ 1/2 := by
    have hsmall' : (2*(C+1))*s ≤ 1 := by
      rw [mul_comm,← le_div_iff₀ hpos,one_div]
      exact hs.2
    linarith only [hsmall']
  have hbudget : C*s+s ≤ 1 := by rw [add_mul,one_mul] at hsmall; linarith only [hsmall]
  have hCinv : C ≤ s⁻¹ := by
    rw [← one_div,le_div_iff₀ hs.1]
    linarith only [hbudget,hs.1]
  obtain ⟨S,hcard,hrest⟩ := hsTail
  have hS : (S.card : ℝ) ≤ (s^J)⁻¹ := by
    calc
      _ ≤ C/(s^a)^r := hcard
      _ ≤ _ := by
        dsimp only [J]
        rw [div_eq_mul_inv,← pow_mul,pow_succ,mul_inv,mul_comm (s^(a*r))⁻¹]
        exact mul_le_mul_of_nonneg_right hCinv (inv_nonneg.mpr (pow_nonneg hs.1.le _))
  have hTail := hrest hD hL (hu.mono (min_le_left _ _) le_rfl le_rfl)
  have hTerm (j : ℕ) (_ : j ∈ S) :
      LateManyApprox x N t F (s^(k+1+J)) (s^q)⁻¹ (|t| * s^(b+J)) (T j u) :=
    hsPass t ht j u (hu.mono (min_le_right _ _) le_rfl le_rfl)
  have happ := (LateManyApprox.sum_const S hTerm).error hTail
  refine happ.mono le_rfl ?_ ?_ ?_
  · calc
      _ ≤ C*D*s^a + (s^J)⁻¹*s^(k+1+J) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hS (pow_nonneg hs.1.le _))
      _ = (C*s+s)*s^k := by
        change C*(s^p)⁻¹*s^a + (s^J)⁻¹*s^(k+1+J) = _
        rw [mul_assoc C,show a = p+(k+1) by dsimp only [a]; omega,
          show k+1+J = J+(k+1) by omega,late_many_series_pow_cancel hs.1,
          late_many_series_pow_cancel hs.1,pow_succ]
        ring
      _ ≤ _ := mul_le_of_le_one_left (pow_nonneg hs.1.le _) hbudget
  · calc
      _ ≤ (s^J)⁻¹*(s^q)⁻¹ :=
        mul_le_mul_of_nonneg_right hS (inv_nonneg.mpr (pow_nonneg hs.1.le _))
      _ = (s^(q+J))⁻¹ := by rw [show s^(q+J) = s^q*s^J from pow_add _ _ _,mul_inv,mul_comm]
  · calc
      _ ≤ (s^J)⁻¹*(|t| * s^(b+J)) :=
        mul_le_mul_of_nonneg_right hS (mul_nonneg (abs_nonneg _) (pow_nonneg hs.1.le _))
      _ = |t| * ((s^J)⁻¹*s^(J+b)) := by rw [Nat.add_comm b]; ring
      _ = _ := by rw [late_many_series_pow_cancel hs.1]

end QG.Scalar.Scattering
