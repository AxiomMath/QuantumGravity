import QG.Boson.Free

/-! Total spatial momentum has no atoms at positive occupation. A common
eigenvector for spatial translations therefore lies on the vacuum line. -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace QG.Boson
open ScalarModel Recognition

variable {hbar : ℝ} {n : ℕ} {H : Hilbert}

theorem momentum_ne_ae (hh : 0 < hbar) (hn : n ≠ 0) (p : Space3) :
    ∀ᵐ k : Shell n ∂volume, (freeTotal hbar k).2 ≠ p := by
  let L : Shell n →ₗ[ℝ] Space3 := ∑ j : Fin n, hbar • LinearMap.proj j
  have he (k : Shell n) : L k = (freeTotal hbar k).2 := by
    simp [L, LinearMap.sum_apply, freeTotal_space]
  let A := AffineSubspace.comap L.toAffineMap ({p} : AffineSubspace ℝ Space3)
  have hA : A ≠ ⊤ := by
    intro h
    have hall (k : Shell n) : L k = p := by
      change k ∈ A
      rw [h]
      exact AffineSubspace.mem_top _ _ _
    obtain ⟨v, hv⟩ := exists_ne (0 : Space3)
    have hv' := (hall (fun _ => v)).trans (hall 0).symm
    rw [map_zero, he, freeTotal_space, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ] at hv'
    exact smul_ne_zero (by exact_mod_cast hn : (n : ℝ) ≠ 0) (smul_ne_zero hh.ne' hv) hv'
  rw [ae_iff]
  simp only [not_not, ← he]
  exact Measure.addHaar_affineSubspace volume A hA

theorem space_character_separates (hh : 0 < hbar) {p q : Four}
    (he : ∀ x : Space3, character hbar (0,x) p = character hbar (0,x) q) : p.2 = q.2 := by
  by_contra hp
  have hd := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)
  let x := (-Real.pi * hbar / ‖p.2 - q.2‖ ^ 2) • (p.2 - q.2)
  have hv : (0 * p.1 - ⟪x,p.2⟫_ℝ) / hbar - (0 * q.1 - ⟪x,q.2⟫_ℝ) / hbar = Real.pi := by
    rw [← sub_div, zero_mul, zero_mul, zero_sub, zero_sub, ← neg_sub', ← inner_sub_right,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have h : character hbar (0,x) p / character hbar (0,x) q = 1 := by
    rw [he x]
    exact div_self (Complex.exp_ne_zero _)
  rw [character, character, ← Complex.exp_sub, ← mul_sub, ← Complex.ofReal_sub, hv,
    mul_comm, Complex.exp_pi_mul_I] at h
  norm_num at h

theorem spatial_atom_vacuum (F : Fock H hbar) (hh : 0 < hbar) (p : Space3)
    (v : H.E) (hv : F.charge.P (Prod.snd ⁻¹' {p}) v = v) : v = ⟪F.o,v⟫_ℂ • F.o :=
  vacuum_of_event F (measurable_snd (measurableSet_singleton _))
    (fun _ hn => momentum_ne_ae hh hn p) hv

namespace Sectors
variable (S : Sectors H)

theorem spatial_eigenvector (hh : 0 < hbar) (v : H.E)
    (hv : ∀ x : Space3, ∃ c : ℂ, (S.fock hbar).charge.bounded (character hbar (0,x)) v = c • v) :
    v = ⟪(S.fock hbar).o,v⟫_ℂ • (S.fock hbar).o := by
  choose c hc using hv
  apply vacuum_line
  intro m hm
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense Space3
  have ha : ∀ᵐ k : Shell m ∂volume, S.wave m v k ≠ 0 →
      ∀ x ∈ D, character hbar (0,x) (freeTotal hbar k) = c x := by
    have hb : ∀ᵐ k : Shell m ∂volume, ∀ x ∈ D,
        character hbar (0,x) (freeTotal hbar k) • S.wave m v k = c x • S.wave m v k := by
      apply (ae_ball_iff hD).mpr
      intro x _
      have h := S.charge_bounded (hbar := hbar) (charBB hbar (0,x)) m v
      rw [hc x] at h
      filter_upwards [h, S.wave_smul m (c x) v] with k hk hw using hk.symm.trans hw
    filter_upwards [hb] with k hk hn x hx using smul_left_injective ℂ hn (hk x hx)
  by_cases he : ∃ p : Four, ∀ x ∈ D, character hbar (0,x) p = c x
  · obtain ⟨p, hp⟩ := he
    filter_upwards [ha, momentum_ne_ae hh hm p.2] with k hk hne
    by_contra hw
    apply hne
    apply space_character_separates hh
    have hf (q : Four) : Continuous fun x : Space3 => character hbar (0,x) q := by
      unfold character
      fun_prop
    exact congrFun (hd.denseRange_val.equalizer (hf _) (hf p)
      (funext fun x => (hk hw _ x.property).trans (hp _ x.property).symm))
  filter_upwards [ha] with k hk
  exact by_contra fun hn => he ⟨_, hk hn⟩

end Sectors
end QG.Boson
