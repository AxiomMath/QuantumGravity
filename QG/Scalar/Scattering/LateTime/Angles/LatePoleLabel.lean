import QG.Scalar.Scattering.LateTime.Angles.LateAngularParallel
import QG.Scalar.Scattering.LateTime.Angles.LateAngularWeight
import QG.Scalar.Scattering.Products.FieldPhaseSymmetry
import QG.Scalar.Scattering.Shifts.HardShiftSpectatorDomain

/-! Transport of the outgoing phase label at the two quartic poles. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private activePermutation append_comp_activePermutation
  from QG.Scalar.Scattering.Shifts.HardShiftSpectatorDomain

private theorem pole_frequency_relabel {n : ℕ} (π : SignedPhasePartition n)
    (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    lateGroupFrequency (signedPhaseRelabel σ π) (k ∘ σ) = lateGroupFrequency π k := by
  unfold lateGroupFrequency signedPhaseRelabel
  rw [Equiv.finsetCongr_apply, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  change ‖∑ i ∈ σ.symm.finsetCongr a.1, (k ∘ σ) i‖ = ‖∑ i ∈ a.1, k i‖
  rw [Equiv.finsetCongr_apply, Finset.sum_map]
  simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]

theorem late_pole_label (c : Constants) (n : ℕ) :
    ∃ T ≥ (1:ℝ), ∀ {ε J ρ : ℝ} {π : SignedPhasePartition (2+n)} (σ : Equiv.Perm (Fin 2)),
      ε ∈ Ioc (0:ℝ) 1 → 1 ≤ J → 0 ≤ ρ → FieldMany π →
      ∃ τ : SignedPhasePartition (2+n), FieldMany τ ∧
        ∀ (p : Shell 2 → Shell 2) (z : Shell n × Shell 2),
        let q := c.hbar • z.2
        let F := fun y : Shell 2 => p y - y ∘ σ
        ‖F q‖ ≤ 2*ρ → (∀ᶠ y in 𝓝 q, ‖F q - F y‖ ≤ 4*J*ρ*‖q-y‖) →
        LateGroupRegular ε (lateGroupLabel (lateAngularInput (m:=0) (l:=0) c p z)) →
        ∀ᶠ y in 𝓝 z,
          |lateAngularChange (m:=0) (l:=0) c π τ p z - lateAngularChange (m:=0) (l:=0) c π τ p y| ≤
            T/ε*J*ρ*‖z-y‖ := by
  obtain ⟨C, hC, hparallel⟩ := late_angular_parallel (2+n)
  let A := 2*c.hbar⁻¹ + 4
  have hc : 0 ≤ c.hbar⁻¹ := inv_nonneg.mpr c.quantum.le
  have hA₄ : 4 ≤ A := le_add_of_nonneg_left (mul_nonneg (by norm_num) hc)
  have hA : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 4).trans hA₄
  refine ⟨C*A, (by norm_num : (1 : ℝ) ≤ 4).trans
    (hA₄.trans (le_mul_of_one_le_left hA hC)), ?_⟩
  intro ε J ρ π σ hε hJ hρ hπ
  let σ' := activePermutation n σ
  let τ := signedPhaseRelabel σ'.symm π
  obtain ⟨g, hblocks, hg, hg'⟩ := hπ
  refine ⟨τ, ⟨g, hblocks.relabel σ'.symm, hg, hg'⟩, ?_⟩
  intro p z q F hF hsec hregular
  let Q (a : Shell n × Shell 2) := c.hbar • a.2
  let x (a : Shell n × Shell 2) := lateGroupLabel (lateAngularInput (m:=0) (l:=0) c p a)
  let v (a : Shell n × Shell 2) := lateGroupLabel a ∘ σ'
  let d (a : Shell n × Shell 2) := c.hbar⁻¹ • F (Q a)
  let ρ' := A*J*ρ
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  have hρ' : 0 ≤ ρ' := mul_nonneg (mul_nonneg hA hJ₀) hρ
  have hv (a : Shell n × Shell 2) : v a = lateGroupLabel (a.1, a.2 ∘ σ) :=
    append_comp_activePermutation a.2 a.1 σ
  have hd (a : Shell n × Shell 2) : x a - v a = lateGroupLabel (0, d a) := by
    have hscale : c.hbar⁻¹ • (Q a ∘ σ) = a.2 ∘ σ := by
      funext i
      change c.hbar⁻¹ • (c.hbar • a.2 (σ i)) = a.2 (σ i)
      rw [smul_smul, inv_mul_cancel₀ c.quantum.ne', one_smul]
    have ha : c.hbar⁻¹ • p (Q a) - a.2 ∘ σ = d a := by
      simp only [d, F, smul_sub, hscale]
    rw [hv]
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [x, lateGroupLabel, lateAngularInput, Pi.sub_apply, Fin.append_left]
        using congrFun ha j
    · simp only [x, lateGroupLabel, lateAngularInput, Pi.sub_apply, Fin.append_right,
        sub_self, Pi.zero_apply]
  have hclose : ‖x z - v z‖ ≤ ρ' := by
    rw [hd, late_group_label_norm, Prod.norm_def]
    simp only [norm_zero, max_eq_right (norm_nonneg _)]
    change ‖c.hbar⁻¹ • F q‖ ≤ ρ'
    rw [norm_smul, Real.norm_of_nonneg hc]
    calc
      _ ≤ c.hbar⁻¹ * (2*ρ) := mul_le_mul_of_nonneg_left hF hc
      _ = (2*c.hbar⁻¹)*ρ := by ring
      _ ≤ ρ' := mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 4)).trans
          (le_mul_of_one_le_right hA hJ)) hρ
  have hvclose (a b : Shell n × Shell 2) : ‖v a - v b‖ ≤ ‖a-b‖ := by
    rw [hv, hv, late_group_label_sub]
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    refine max_le_max le_rfl ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
    exact norm_le_pi_norm (a.2-b.2) (σ i)
  have hQ : Tendsto Q (𝓝 z) (𝓝 q) := (continuous_snd.const_smul c.hbar).continuousAt
  have hchange (a : Shell n × Shell 2) :
      lateAngularChange (m:=0) (l:=0) c π τ p a =
        lateGroupFrequency π (x a) - lateGroupFrequency π (v a) := by
    have hp := pole_frequency_relabel π σ'.symm (v a)
    rw [show v a ∘ σ'.symm = lateGroupLabel a by funext i; simp [v, Function.comp_apply]] at hp
    change lateGroupFrequency π (x a) - lateGroupFrequency τ (lateGroupLabel a) = _
    rw [hp]
  have hsec' : ∀ᶠ y : Shell n × Shell 2 in 𝓝 z, ‖F q - F (Q y)‖ ≤ 4*J*ρ*‖q-Q y‖ :=
    hQ.eventually hsec
  filter_upwards [hsec'] with y hy
  have hQclose : ‖Q z - Q y‖ ≤ c.hbar * ‖z-y‖ := by
    dsimp only [Q]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg c.quantum.le]
    exact mul_le_mul_of_nonneg_left (by rw [Prod.norm_def]; exact le_max_right _ _) c.quantum.le
  have hdiff : ‖(x z - v z) - (x y - v y)‖ ≤ ρ'*‖z-y‖ := by
    rw [hd, hd, late_group_label_sub, Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_eq_right (norm_nonneg _)]
    change ‖c.hbar⁻¹ • F q - c.hbar⁻¹ • F (Q y)‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc]
    calc
      _ ≤ c.hbar⁻¹ * (4*J*ρ*‖Q z-Q y‖) := mul_le_mul_of_nonneg_left hy hc
      _ ≤ c.hbar⁻¹ * (4*J*ρ*(c.hbar*‖z-y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQclose (by positivity)) hc
      _ = 4*J*ρ*‖z-y‖ := by field_simp [c.quantum.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA₄ hJ₀) hρ) (norm_nonneg _)
  have hpoint := hparallel (π:=π) (u:=x z) (v:=v z) (u':=x y) (v':=v y)
    hε hρ' (norm_nonneg _) ⟨g, hblocks, hg, hg'⟩ hregular hclose (hvclose z y) hdiff
  rw [hchange z, hchange y]
  exact hpoint.trans_eq (by dsimp only [ρ']; ring)

end QG.Scalar.Scattering
