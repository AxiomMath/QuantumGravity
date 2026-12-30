import QG.Scalar.Scattering.LateTime.Groups.LateGroupCut
import QG.Scalar.Scattering.LateTime.Angles.LateAngularStrip

/-! A Lipschitz cutoff preserving the angular slope on the regular region. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private groupRegion group_buffer_prices from QG.Scalar.Scattering.LateTime.Groups.LateGroupBuffer

private theorem lateAngularCut_buffer (n : ℕ) :
    ∃ r : ℕ, ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (B D : Finset (Fin n)) (i j : Fin n),
      B.Nonempty → D.Nonempty → ∀ x ∈ groupRegion n θ, θ^4 ≤ lateAngularSlope B D i j x →
      ∀ y, ‖x-y‖ ≤ θ^r → LateGroupRegular (θ^2) y ∧ θ^8 ≤ lateAngularSlope B D i j y := by
  let S := groupRegion n
  let G := {B : Finset (Fin n) // B.Nonempty}
  let F (z : (G × G) × (Fin n × Fin n)) (_ : ℝ) :=
    lateAngularSlope z.1.1.1 z.1.2.1 z.2.1 z.2.2
  have h : LateLocal S (fun _ x => x) := LateLocal.input (M := 1) fun _ _ hx => hx.1
  have hGroup (B : G) : LateFloor S (fun _ x => ‖lateGroupVector B.1 x‖) :=
    LateFloor.parameter.mono fun _ _ hx => hx.2.1 B.1 B.2
  have hLeg (i : Fin n) : LateFloor S (fun _ (x : Shell n) => ‖x i‖) :=
    LateFloor.parameter.mono fun _ _ hx => by
      simpa only [lateGroupVector, Finset.sum_singleton] using hx.2.1 {i} (Finset.singleton_nonempty i)
  have hF (z : (G × G) × (Fin n × Fin n)) : LateLocal S (F z) := by
    have ha := ((h.leg z.2.1).unit (hLeg _)).sub ((h.leg z.2.2).unit (hLeg _))
    have hg := ((h.group_vector z.1.1.1).unit (hGroup z.1.1)).sub
      ((h.group_vector z.1.2.1).unit (hGroup z.1.2))
    change LateLocal S (fun _ x => lateAngularSlope z.1.1.1 z.1.2.1 z.2.1 z.2.2 x)
    simpa only [lateAngularSlope, lateTangent_slope] using
      ((ha.norm.pow 2).mul (hg.norm.pow 2)).sub ((ha.inner hg).pow 2)
  obtain ⟨a, ha⟩ := group_buffer_prices n
  obtain ⟨b, hb⟩ := late_local_uniform hF
  let r := max a (b+5)
  refine ⟨r, ?_⟩
  filter_upwards [ha, hb b le_rfl, Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/8)]
    with θ hprices hlocal hθ B D i j hB hD x hx hslope y hy
  have h₁ := hθ.2.trans (by norm_num : (1:ℝ)/8 ≤ 1)
  have hpow {p q : ℕ} (hpq : p ≤ q) : θ^q ≤ θ^p :=
    pow_le_pow_of_le_one hθ.1.le h₁ hpq
  have hprices' := (hprices x hx y (hy.trans (hpow (le_max_left _ _)))).1
  have hy' := hy.trans (hpow (le_max_right a (b+5)))
  have hd : (θ^b)⁻¹ * ‖x-y‖ ≤ θ^5 := by
    rw [inv_mul_le_iff₀ (pow_pos hθ.1 _), ← pow_add]
    exact hy'
  have hdiff : |lateAngularSlope B D i j x - lateAngularSlope B D i j y| ≤ θ^5 :=
    (Real.norm_eq_abs _).symm.trans_le
      ((hlocal ((⟨B,hB⟩,⟨D,hD⟩),(i,j)) x hx y
        (hy'.trans (hpow (by omega : b ≤ b+5)))).diff.trans hd)
  have h₂ : θ^2 ≤ θ/8 := by
    nlinarith only [mul_le_mul_of_nonneg_left hθ.2 hθ.1.le]
  have h₅₂ : θ^5 ≤ θ^2 := hpow (by decide)
  have h₅ : θ^5 ≤ θ^4/8 := by
    rw [pow_succ, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hθ.2 (pow_nonneg hθ.1.le _)
  have h₈ : θ^8 ≤ θ^4/2 := by
    rw [show 8 = 4+4 by decide, pow_add, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_of_le_one hθ.1.le h₁ (by decide : 4 ≠ 0)).trans (hθ.2.trans (by norm_num)))
      (pow_nonneg hθ.1.le _)
  refine ⟨⟨?_, ?_⟩, h₈.trans ?_⟩
  · intro E hE
    linarith only [le_trans (le_abs_self _) (hprices' E hE).1, hx.2.1 E hE, h₅₂, h₂, hθ.1]
  · intro E J hE hJ hEJ
    have hNorm := norm_sub_norm_le
      (unitDirection (lateGroupVector E x) - unitDirection (lateGroupVector J x))
      (unitDirection (lateGroupVector E y) - unitDirection (lateGroupVector J y))
    rw [sub_sub_sub_comm] at hNorm
    have hDiff := hNorm.trans ((norm_sub_le _ _).trans (add_le_add (hprices' E hE).2 (hprices' J hJ).2))
    linarith only [hDiff, hx.2.2 E J hE hJ hEJ, h₅₂, h₂, hθ.1]
  have hSigned := (le_abs_self _).trans hdiff
  linarith only [hSigned, hslope, h₅, pow_nonneg hθ.1.le 4]

theorem late_angular_cut (n : ℕ) :
    ∃ r : ℕ, ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ (B D : Finset (Fin n)) (i j : Fin n),
      Disjoint B D → i ∈ B → j ∈ D → 2 ≤ B.card → ∃ χ : Shell n → ℝ,
      (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧
      (∀ x y, |χ x-χ y| ≤ (η^r)⁻¹ * ‖x-y‖) ∧
      (∀ x, χ x ≠ 0 → LateGroupRegular (η^8) x ∧ η^32 ≤ lateAngularSlope B D i j x) ∧
      (volume : Measure (Shell n)) {x | ‖x‖ ≤ 1 ∧ χ x ≠ 1} ≤ ENNReal.ofReal (η^2) := by
  obtain ⟨C, hC, hbad⟩ := late_group_strip n
  obtain ⟨A, hA, hsmall⟩ := late_angular_strip n
  obtain ⟨r, hr⟩ := lateAngularCut_buffer n
  obtain ⟨ε, hε, hbuffer⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hr
  have hCA : 0 < C+A+1 := by positivity
  refine ⟨4*r, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos, Ioc_mem_nhdsGT hε,
    Ioc_mem_nhdsGT (inv_pos.mpr hCA)] with η hη hη' hηC B D i j hBD hi hj hcard
  have h₄ := pow_le_of_le_one hη.1.le hη.2 (by decide : 4 ≠ 0)
  have hθ : η^4 ∈ Ioc (0:ℝ) 1 := ⟨pow_pos hη.1 _, h₄.trans hη.2⟩
  have hθ' : η^4 ∈ Ioc (0:ℝ) ε := ⟨hθ.1, h₄.trans hη'.2⟩
  let S := {x : Shell n | ‖x‖ ≤ 1 ∧ LateGroupRegular (η^4) x ∧
    (η^4)^4 ≤ lateAngularSlope B D i j x}
  obtain ⟨χ, hχ, hfix, hL, hclose⟩ := late_buffer_cut S (pow_pos hη.1 (4*r))
  refine ⟨χ, hχ, hL, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, ⟨hx, hreg, hSlope⟩, hdist⟩ := hclose y hy
    rw [pow_mul] at hdist
    rw [show 8 = 4*2 by decide, pow_mul η 4 2, show 32 = 4*8 by decide, pow_mul η 4 8]
    exact hbuffer hθ' B D i j ⟨i,hi⟩ ⟨j,hj⟩ x ⟨hx,hreg⟩ hSlope y hdist
  let U := {x : Shell n | ‖x‖ ≤ 1 ∧ ¬ LateGroupRegular (η^4) x}
  let V := {x : Shell n | ‖x‖ ≤ 1 ∧ LateGroupRegular (η^4) x ∧
    lateAngularSlope B D i j x ≤ (η^4)^4}
  have hsub : {x : Shell n | ‖x‖ ≤ 1 ∧ χ x ≠ 1} ⊆ U ∪ V := by
    intro x hx
    by_cases hreg : LateGroupRegular (η^4) x
    · exact Or.inr ⟨hx.1,hreg,(lt_of_not_ge fun h => hx.2 (hfix x ⟨hx.1,hreg,h⟩)).le⟩
    · exact Or.inl ⟨hx.1,hreg⟩
  have hconst : (C+A)*η ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.1.le).trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ hCA).mp (by simpa only [one_div] using hηC.2)
  calc
    _ ≤ volume (U ∪ V) := measure_mono hsub
    _ ≤ volume U + volume V := measure_union_le _ _
    _ ≤ ENNReal.ofReal (C*η^4) + ENNReal.ofReal (A*η^4) :=
      add_le_add (hbad (η^4) hθ) (hsmall B D i j hBD hi hj hcard (η^4) hθ)
    _ = ENNReal.ofReal ((C+A)*η^4) := by
      rw [add_mul, ENNReal.ofReal_add (mul_nonneg hC hθ.1.le) (mul_nonneg hA hθ.1.le)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (calc
      _ = ((C+A)*η)*η^3 := by ring
      _ ≤ η^3 := mul_le_of_le_one_left (pow_nonneg hη.1.le _) hconst
      _ ≤ η^2 := pow_le_pow_of_le_one hη.1.le hη.2 (by decide))

end QG.Scalar.Scattering
