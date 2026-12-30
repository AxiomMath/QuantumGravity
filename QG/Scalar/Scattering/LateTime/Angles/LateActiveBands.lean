import QG.Scalar.Scattering.LateTime.Angles.LateConservingRow
import QG.Scalar.Scattering.LateTime.Angles.LateNonpairPrices
import QG.Scalar.Scattering.LateTime.Angles.LatePairPrices
import QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur

/-! A common finite set of angular bands acts on a separated packet.
Its size is polynomial in the inverse mass floor even for the signed
quartic. No estimate on the reciprocal aperture enters the count. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands
open private lateMark_band_index from QG.Scalar.Scattering.Collision.Occupation.LateMarkPrice
open private lateNonpair_inactiveLaw from QG.Scalar.Scattering.LateTime.Angles.LateNonpairPrices
open private total_le_freeTotal_append from QG.Scalar.Scattering.LowerClock.LiftIntegrability
open private invariantMass_le_lab_energy from QG.Scalar.Scattering.Collision.Occupation.PairEnergySmallSchur

private theorem late_active_pair_index (A : CollisionData) (c : Constants) (d : Data) :
    ∃ e > (0 : ℝ), ∃ H ≥ (0 : ℝ), ∀ {μ : ℝ}, 0 < μ →
      ∀ (p q : Shell 2) (i j : Spins 2) (k : ℕ), total p = total q →
        c.hbar*μ ≤ invariantMass (total p) → invariantMass (total p) ≤ e →
        block d A c (2*k+1) 2 2 p q i j ≠ 0 → (k : ℝ)+1 ≤ H/μ^4 := by
  obtain ⟨C,hC,h⟩ := lowerClock_pair_band_index d A c
  let γ := c.G/c.hbar
  let T := min 1 (A.edge/2)
  let e := Real.sqrt (T/γ)
  have hγ : 0 < γ := div_pos c.gravity c.quantum
  have hT : 0 < T := lt_min one_pos (half_pos A.small.2.1)
  have he : 0 < e := Real.sqrt_pos.mpr (div_pos hT hγ)
  have hC₀ := zero_le_one.trans hC
  refine ⟨e,he,C*(2/(γ*c.hbar^2))^2,by positivity,?_⟩
  intro μ hμ p q i j k hpq hlo hhi hn
  have hm := (mul_pos c.quantum hμ).trans_le hlo
  have hp := ordinary_total_future_of_mass_pos p hm
  obtain ⟨a,ha⟩ := pair_has_restAngle p hp
  obtain ⟨b,hb⟩ := pair_has_restAngle q (hpq ▸ hp)
  rw [← hpq] at hb
  let t := γ * invariantMass (total p)^2
  have ht : 0 < t := mul_pos hγ (pow_pos hm _)
  have htT : t ≤ T := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hhi 2) hγ.le).trans_eq ?_
    rw [show e^2 = T/γ from Real.sq_sqrt (div_nonneg hT.le hγ.le),mul_div_cancel₀ _ hγ.ne']
  have ht' : c.G * invariantMass (total p)^2 / c.hbar = t := by
    unfold t γ
    ring
  have hidx := h k (total p) hp a b i j (by rw [ht']; exact ⟨ht,htT⟩)
    (by rwa [← ha,← hb])
  rw [ht'] at hidx
  have hJ : 0 ≤ 1 + Real.log (2/t) := add_nonneg zero_le_one
    (Real.log_nonneg ((one_le_div ht).mpr (htT.trans ((min_le_left _ _).trans one_le_two))))
  have hle : 1 + Real.log (2/t) ≤ 2/(γ*c.hbar^2)/μ^2 := by
    calc
      _ ≤ 2/t := by linarith [Real.log_le_sub_one_of_pos (div_pos two_pos ht)]
      _ ≤ 2/(γ*(c.hbar*μ)^2) := div_le_div_of_nonneg_left (by norm_num)
        (by positivity [c.quantum]) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_pos c.quantum hμ).le hlo _) hγ.le)
      _ = _ := by rw [mul_pow,← mul_assoc,div_mul_eq_div_div]
  exact hidx.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ hle 2) hC₀).trans_eq
    (by rw [div_pow,← pow_mul,← mul_div_assoc]))

private theorem late_active_mark_index (A : CollisionData) (c : Constants) (d : Data) :
    ∃ J ≥ (0 : ℝ), ∀ {μ : ℝ}, μ ∈ Ioc (0 : ℝ) 1 →
      ∀ (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) (k : ℕ) (o : Bool),
      c.hbar*μ ≤ invariantMass (total p) → weightedMark A c o (d.angular k) p q i j ≠ 0 →
      (k : ℝ)+1 ≤ J/μ^4 := by
  obtain ⟨J,hJ,h⟩ := lateMark_band_index A c d
  have hJ₀ := zero_le_one.trans hJ
  refine ⟨max 1 (J/c.hbar),zero_le_one.trans (le_max_left _ _),?_⟩
  intro μ hμ p q i j k o hlo hn
  have hm := mul_pos c.quantum hμ.1
  have hm₀ := hm.trans_le hlo
  by_cases hk : k = 0
  · rw [hk,Nat.cast_zero,zero_add]
    exact (one_le_div (pow_pos hμ.1 _)).mpr
      ((pow_le_one₀ hμ.1.le hμ.2).trans (le_max_left _ _))
  have hk' : (k : ℝ)+1 ≤ (4:ℝ)^k := by
    have h' := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 3) k
    norm_num at h'
    linarith
  calc
    _ ≤ 4^k := hk'
    _ ≤ J/(c.hbar*μ) := (le_div_iff₀ hm).mpr
      ((mul_le_mul_of_nonneg_left hlo (by positivity)).trans (h k o p q i j hm₀ hk hn))
    _ ≤ _ := by
      rw [div_mul_eq_div_div]
      exact div_le_div₀ (by positivity) (le_max_right _ _) (pow_pos hμ.1 _)
        (pow_le_of_le_one hμ.1.le hμ.2 (by decide))

private theorem late_positive_band {A : CollisionData} {c : Constants} {d : Data}
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (p : Shell r) (q : Shell s) (i : Spins r)
    (j : Spins s) (k : ℕ) (o : Bool) (P : ℝ)
    (hpair : ∀ (p' q' : Shell 2) (i' j' : Spins 2), total p' = total p → total q' = total p →
      block d A c (2*k+1) 2 2 p' q' i' j' ≠ 0 → (k:ℝ)+1 ≤ P)
    (hmark : ∀ (p' : Shell 2) (q' : Shell 3) (i' : Spins 2) (j' : Spins 3), total p' = total p →
      weightedMark A c o (d.angular k) p' q' i' j' ≠ 0 → (k:ℝ)+1 ≤ P)
    (hpq : total p = total q)
    (hn : (if o then originalLaw A c (d.angular k) else otherLaw A c (d.angular k))
      r s p q i j ≠ 0) : (k:ℝ)+1 ≤ P := by
  by_cases hd : 6 ≤ r+s
  · rw [lateNonpair_inactiveLaw A c _ hr hs hd] at hn
    exact (hn rfl).elim
  have hc : (r = 2 ∧ s = 2) ∨ (r = 2 ∧ s = 3) ∨ (r = 3 ∧ s = 2) := by omega
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases o
    · exact (hn rfl).elim
    exact hpair p q i j rfl hpq.symm (by rw [block_original]; exact hn)
  · exact hmark p q i j rfl (by cases o <;> exact hn)
  · apply hmark q p j i hpq.symm
    intro hz
    apply hn
    cases o <;> simp only [Bool.false_eq_true,↓reduceIte,otherLaw,originalLaw] at hz ⊢ <;>
      rw [hz,map_zero]

theorem late_active_bands (A : CollisionData) (c : Constants) (d : Data) :
    ∃ e > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ μ ∈ Ioc (0 : ℝ) 1, ∃ S : Finset ℕ,
      (S.card : ℝ) ≤ C/μ^4 ∧
      ∀ {r s : ℕ}, 2 ≤ r → 2 ≤ s → ∀ (p : Shell r) (q : Shell s), total p = total q →
        c.hbar*μ ≤ invariantMass (total p) → invariantMass (total p) ≤ e →
        ∀ (i : Spins r) (j : Spins s) (k : ℕ), block d A c k r s p q i j ≠ 0 → k ∈ S := by
  obtain ⟨e,he,H,hH,hpair⟩ := late_active_pair_index A c d
  obtain ⟨J,hJ,hmark⟩ := late_active_mark_index A c d
  refine ⟨e,he,2*(H+J)+3,by positivity,?_⟩
  intro μ hμ
  let N := ⌈(H+J)/μ^4⌉₊
  have hd := pow_pos hμ.1 4
  refine ⟨Finset.range (2*N+1),?_,?_⟩
  · have hN : (N : ℝ) < (H+J)/μ^4 + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [Finset.card_range]
    push_cast
    rw [add_div, mul_div_assoc]
    linarith only [hN,le_div_self (by norm_num : (0:ℝ) ≤ 1) hd (pow_le_one₀ hμ.1.le hμ.2),
      show (3:ℝ)/μ^4 = 3*(1/μ^4) by ring]
  intro r s hr hs p q hpq hlo hhi i j u hn
  rw [Finset.mem_range]
  cases u with
  | zero => omega
  | succ u =>
    let k := u/2
    let o := decide (u%2 = 0)
    have hk : (k:ℝ)+1 ≤ (H+J)/μ^4 := by
      refine late_positive_band (A:=A) (d:=d) (c:=c) hr hs p q i j k o _ ?_ ?_ hpq ?_
      · intro p' q' i' j' hp hq hn'
        have h₀ := hpair hμ.1 p' q' i' j' k (hp.trans hq.symm) (hp ▸ hlo) (hp ▸ hhi) hn'
        exact h₀.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hJ) hd.le)
      · intro p' q' i' j' hp hn'
        have h₀ := hmark hμ p' q' i' j' k o (hp ▸ hlo) hn'
        exact h₀.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hH) hd.le)
      · simpa only [o,k,decide_eq_true_eq,ActiveBands.block] using hn
    have hkN : k+1 ≤ N := by exact_mod_cast hk.trans (Nat.le_ceil _)
    unfold k at hkN
    omega

theorem late_conserving_row_finite (A : CollisionData) (c : Constants) (d : Data) :
    ∃ e > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ μ ∈ Ioc (0 : ℝ) 1, ∃ S : Finset ℕ,
      (S.card : ℝ) ≤ C/μ^4 ∧ ∀ {m l n : ℕ} {E D : ℝ} {U : Sector (2+m+n)},
        E ≤ e → LateWaveJet c U E μ D → ∀ (k : ℕ), k ∉ S →
        ∀ (ϑ : Cutoff) (w t : ℝ) (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)),
          lateConservingRow c ϑ w t (block d A c k (2+m) (2+l)) a i j U = 0 := by
  obtain ⟨e,he,C,hC,h⟩ := late_active_bands A c d
  refine ⟨e,he,C,hC,fun μ hμ => ?_⟩
  obtain ⟨S,hS,hk⟩ := h μ hμ
  refine ⟨S,hS,?_⟩
  intro m l n E D U hE hj k hn ϑ w t a i j
  funext z
  have hz : lateAngularRow c (block d A c k (2+m) (2+l)) i j (lateSlotInput U a i) z = 0 := by
    unfold lateAngularRow
    dsimp only
    refine div_eq_zero_iff.mpr (Or.inl ?_)
    apply integral_eq_zero_of_ae
    filter_upwards [ae_occupationFibreMeasure_total m (total (c.hbar • z.2))] with p hp
    by_cases hU : U (Fin.append (c.hbar⁻¹ • p) z.1) = 0
    · simp only [lateSlotInput,hU,Pi.zero_apply,mul_zero]
    have hlo : c.hbar*μ ≤ invariantMass (total p) := by
      have hy := hj.active hU
      rw [total_smul _ (inv_pos.mpr c.quantum).le,invariantMass_smul _
        (inv_pos.mpr c.quantum).le] at hy
      exact (le_inv_mul_iff₀ c.quantum).mp hy
    have hP := ordinary_total_future_of_mass_pos p ((mul_pos c.quantum hμ.1).trans_le hlo)
    have hhi := (invariantMass_le_lab_energy hP).trans ((total_le_freeTotal_append p z.1).trans
      ((hj.support _ hU).2.1.trans hE))
    have hb := not_ne_iff.mp (mt (hk (by omega) (by omega) p _ hp hlo hhi i j k) hn)
    simp only [hb,zero_mul,Pi.zero_apply]
  simp only [lateConservingRow,hz,mul_zero,Pi.zero_apply]

end QG.Scalar.Scattering
