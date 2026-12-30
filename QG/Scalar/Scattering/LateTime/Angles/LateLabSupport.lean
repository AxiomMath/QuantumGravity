import QG.Scalar.Scattering.LateTime.Angles.LateActiveBands
import QG.Scalar.Scattering.Collision.Occupation.LateBlockLegs
import QG.Scalar.Scattering.LateTime.Angles.LateDensityLine
import QG.Scalar.Scattering.LateTime.Angles.LateSharedMass

/-! Support of a conserving scalar row. The input separates the active
mass and spectators. The produced legs inherit a polynomial margin
from the physical kernel at the same mass and energy. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands

open private late_append_floor from QG.Scalar.Scattering.LateTime.Groups.LateIncidentLine
open private lateSharedMass_smul_append from QG.Scalar.Scattering.LateTime.Angles.LateSharedMass
open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise

variable {c : Constants} {ϑ : Cutoff} {w t κ E μ D δ : ℝ} {m l n : ℕ}
    {K : KernelRS (2+m) (2+l)} {a : Spins n} {i : Spins (2+m)} {j : Spins (2+l)}
    {U : Sector (2+m+n)} {z : Shell n × Shell (2+l)}

def LateLabFloor {r s : ℕ} (κ : ℝ) (K : KernelRS r s) : Prop :=
  ∀ (p : Shell r) (q : Shell s), total p = total q → total p ∈ futureCone →
    (total p).1 ≤ 1 → ∀ i j, K p q i j ≠ 0 → ∀ a, κ * invariantMass (total p)^8 ≤ ‖q a‖

theorem late_lab_floor (A : CollisionData) (c : Constants) (hR : A.Rs ≤ 1/2) :
    ∃ κ ∈ Ioc (0 : ℝ) 1, ∀ (d : Data) (k m l : ℕ),
      LateLabFloor κ (block d A c k (2+m) (2+l)) := by
  obtain ⟨κ,hκ,h⟩ := late_block_legs A c hR
  exact ⟨κ,hκ,fun d k m l p q hpq hp he i j hn =>
    (h d k _ _ (by omega) (by omega) p q hpq hp he i j hn).2⟩

structure LateLabRegion {r : ℕ} (δ E : ℝ) (q : Shell r) : Prop where
  energy : (total q).1 ≤ E
  mass : δ ≤ invariantMass (total q)
  leg : ∀ a, δ ≤ ‖q a‖

theorem LateLabRegion.future {r : ℕ} {q : Shell r} (h : LateLabRegion δ E q)
    (hδ : 0 < δ) : total q ∈ futureCone :=
  ordinary_total_future_of_mass_pos q (hδ.trans_le h.mass)

private theorem late_row_nonzero
    (h : lateConservingRow c ϑ w t K a i j U z ≠ 0) :
    ∃ p : Shell (2+m), total p = total (c.hbar • z.2) ∧
      U (Fin.append (c.hbar⁻¹ • p) z.1) ≠ 0 ∧ K p (c.hbar • z.2) i j ≠ 0 := by
  by_contra! hz
  have hzero : lateAngularRow c K i j (lateSlotInput U a i) z = 0 := by
    unfold lateAngularRow
    dsimp only
    refine div_eq_zero_iff.mpr (Or.inl (integral_eq_zero_of_ae ?_))
    filter_upwards [ae_occupationFibreMeasure_total m (total (c.hbar • z.2))] with p hp
    by_cases hU : U (Fin.append (c.hbar⁻¹ • p) z.1) = 0
    · simp only [lateSlotInput,hU,Pi.zero_apply,mul_zero]
    simp only [hz p hp hU,zero_mul,Pi.zero_apply]
  exact h (by rw [lateConservingRow,hzero,mul_zero,mul_zero])

private theorem late_lab_margin (c : Constants) (hκ : κ ∈ Ioc (0 : ℝ) 1) :
    ∃ σ ∈ Ioc (0 : ℝ) 1, ∀ μ ∈ Ioc (0 : ℝ) 1,
      let δ := σ*μ^16
      2*δ ≤ lateLegFloor c μ ∧ 2*δ ≤ κ * (lateLegFloor c μ)^8 ∧
        c.hbar*δ ≤ κ * (lateLegFloor c μ)^8 ∧ δ ≤ μ^2/4 := by
  let J := 2 + c.hbar
  let α := min 1 c.hbar / 4
  have hb := c.quantum
  have hJ : 0 < J := by unfold J; positivity
  have hα : 0 < α := by unfold α; positivity
  have hα' : α ≤ 1/4 := by unfold α; gcongr; exact min_le_left _ _
  have hκ' := hκ.1
  refine ⟨κ*α^8/J,⟨by positivity,(div_le_one hJ).mpr ?_⟩,?_⟩
  · have h : α^8 ≤ 1 := pow_le_one₀ hα.le (by linarith)
    exact ((mul_le_of_le_one_left (by positivity) hκ.2).trans h).trans (by unfold J; linarith)
  intro μ hμ δ
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hJδ : J*δ = κ * (lateLegFloor c μ)^8 := by
    change J*(κ*α^8/J*μ^16) = κ*(α*μ^2)^8
    rw [← mul_assoc,mul_div_cancel₀ _ hJ.ne',mul_pow,← pow_mul]
    ring
  have hδ' : 2*δ ≤ κ * (lateLegFloor c μ)^8 := by
    rw [← hJδ]
    exact mul_le_mul_of_nonneg_right (by unfold J; linarith) hδ
  have hf := late_leg_floor c hμ
  have hδf := hδ'.trans ((mul_le_of_le_one_left (pow_nonneg hf.1.le 8) hκ.2).trans
    (pow_le_of_le_one hf.1.le hf.2 (by decide : 8 ≠ 0)))
  refine ⟨hδf,hδ',?_,?_⟩
  · rw [← hJδ]
    exact mul_le_mul_of_nonneg_right (by unfold J; linarith) hδ
  have h₀ : lateLegFloor c μ ≤ μ^2/4 :=
    (mul_le_mul_of_nonneg_right hα' (sq_nonneg μ)).trans_eq (by ring)
  linarith only [hδf,hδ,h₀]

theorem late_lab_support (c : Constants) (hκ : κ ∈ Ioc (0 : ℝ) 1) :
    ∃ σ ∈ Ioc (0 : ℝ) 1, ∀ μ ∈ Ioc (0 : ℝ) 1,
      let δ := σ*μ^16
      δ ≤ lateLegFloor c μ ∧
      ∀ {m l n : ℕ} {K : KernelRS (2+m) (2+l)} {U : Sector (2+m+n)} {E D : ℝ},
        LateLabFloor κ K → E ≤ 1 → E ≤ c.hbar → LateWaveJet c U E μ D →
        ∀ {ϑ : Cutoff} {w t : ℝ} {a : Spins n} {i : Spins (2+m)} {j : Spins (2+l)}
          {z : Shell n × Shell (2+l)}, lateConservingRow c ϑ w t K a i j U z ≠ 0 →
          let q : Shell (2+l+n) := Fin.append z.2 z.1
          LateLabRegion (2*δ) E (c.hbar • z.2) ∧ ‖q‖ ≤ 1 ∧ (freeTotal c.hbar q).1 ≤ E ∧
            ∀ b, δ ≤ ‖q b‖ := by
  obtain ⟨σ,hσ,h⟩ := late_lab_margin c hκ
  refine ⟨σ,hσ,?_⟩
  intro μ hμ δ
  obtain ⟨hf,hk,hb,hs⟩ := h μ hμ
  have hδ : 0 < δ := mul_pos hσ.1 (pow_pos hμ.1 _)
  refine ⟨le_trans (by linarith only [hδ] : δ ≤ 2*δ) hf,?_⟩
  intro m l n K U E D hK hE hℏ hu ϑ w t a i j z hz q
  obtain ⟨p,hp,hU,hn⟩ := late_row_nonzero hz
  obtain ⟨_,he,hm,_⟩ := late_append_floor hu hμ hU
  have hmass := hf.trans hm
  have hP := ordinary_total_future_of_mass_pos p (by linarith only [hδ,hmass])
  have hleg := hK _ _ hp hP (he.trans hE) i j hn
  have hpow := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (late_leg_floor c hμ).1.le hm 8) hκ.1.le
  have htotal : (freeTotal c.hbar q).1 ≤ E := by
    have h₀ := (hu.support _ hU).2.1
    rw [freeTotal_eq_total,lateSharedMass_smul_append,smul_inv_smul₀ c.quantum.ne',
      total_append,hp] at h₀
    unfold q
    rwa [freeTotal_eq_total,lateSharedMass_smul_append,total_append]
  refine ⟨⟨by rwa [← hp],by rwa [← hp],fun b => hk.trans (hpow.trans (hleg b))⟩,?_,htotal,?_⟩
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun b => ?_
    rw [freeTotal_eq_total] at htotal
    have ht := (shell_leg_norm_le_total _ b).trans (htotal.trans hℏ)
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg c.quantum.le] at ht
    exact (mul_le_mul_iff_right₀ c.quantum).mp (by rwa [mul_one])
  intro b
  unfold q
  refine Fin.addCases (fun s => ?_) (fun s => ?_) b
  · rw [Fin.append_left]
    have h₀ := hb.trans (hpow.trans (hleg s))
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg c.quantum.le] at h₀
    exact (mul_le_mul_iff_right₀ c.quantum).mp h₀
  rw [Fin.append_right]
  simpa only [Fin.append_right] using hs.trans (hu.leg hμ.1.le (by omega) hU (s.natAdd (2+m)))

end QG.Scalar.Scattering
