import QG.Scalar.Scattering.Collision.Generators.FullHardStationary
import QG.Scalar.Scattering.Collision.Generators.FullDatedHard
import QG.Scalar.Scattering.Collision.Angular.PairHardLeading
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Uniform energy and norm windows for the trials and their fifth-root scale. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

private theorem fastTrial_total_upper {n : ℕ} {P : Set (Shell n)} (hP : IsCompact P) :
    ∃ E : ℝ, ∀ k ∈ P, (total k).1 ≤ E := by
  have hTotal : Continuous (fun k : Shell n => (total k).1) := by
    unfold total nullVec
    fun_prop
  obtain ⟨E, hE⟩ := hP.bddAbove_image hTotal.continuousOn
  exact ⟨E, fun k hk => hE (mem_image_of_mem _ hk)⟩

open private smoothPackets_cartesian_norm_le from QG.Scalar.Scattering.Collision.Generators.FullDatedHard

/-- A common energy ceiling scales linearly with the dilation, and a common
norm bound works for both smooth families at every positive dilation. -/
theorem fastTrial_window (p : Packets x) {r s : ℕ}
    {P : Set (Shell r)} {Q : Set (Shell s)} {F : Set (Sector r)} {G : Set (Sector s)}
    (h : Hard P Q) (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q) :
    ∃ D > (0 : ℝ), ∃ C > (0 : ℝ), ∀ a : ℝ, 0 < a → ∀ u ∈ F, ∀ v ∈ G,
      boundedEnergy x (a * D) (p.trial a u) ∧ boundedEnergy x (a * D) (p.trial a v) ∧
        ‖p.trial a u‖ ≤ C ∧ ‖p.trial a v‖ ≤ C := by
  obtain ⟨hP, hQ, δ, hδ, hLegP, hLegQ, _⟩ := h
  obtain ⟨E, hE⟩ := fastTrial_total_upper hP
  obtain ⟨E', hE'⟩ := fastTrial_total_upper hQ
  obtain ⟨M, _, hM⟩ := smoothPackets_cartesian_norm_le hP hδ (fun k hk => (hLegP k hk).1) hF
  obtain ⟨M', _, hM'⟩ := smoothPackets_cartesian_norm_le hQ hδ (fun k hk => (hLegQ k hk).1) hG
  let D := max 1 (max E E')
  let C := max 1 (max M M')
  refine ⟨D, one_pos.trans_le (le_max_left _ _), C, one_pos.trans_le (le_max_left _ _), ?_⟩
  intro a ha u hu v hv
  have hColumn {n : ℕ} {S : Set (Shell n)} {w : Sector n}
      (hw : supported S w) (ho : Ordered (cartesian c w))
      (hEnergy : ∀ k ∈ S, (total k).1 ≤ D) :
      boundedEnergy x (a * D) (p.trial a w) ∧ ‖p.trial a w‖ ≤ normSector (cartesian c w) := by
    refine ⟨inject_boundedEnergy p (supported_rescale hw ha) (ordered_rescale c a ha w ho)
      (a * D) ?_, (inject_rescale p a ha ho).le.trans (inject_norm_le_normSector p ho)⟩
    rintro _ ⟨k, hk, rfl⟩
    rw [total_smul a ha.le]
    exact mul_le_mul_of_nonneg_left (hEnergy k hk) ha.le
  have hU := hColumn (hF.1 u hu).1 (hF.1 u hu).2.1 fun k hk =>
    (hE k hk).trans ((le_max_left E E').trans (le_max_right _ _))
  have hV := hColumn (hG.1 v hv).1 (hG.1 v hv).2.1 fun k hk =>
    (hE' k hk).trans ((le_max_right E E').trans (le_max_right _ _))
  exact ⟨hU.1, hV.1, (hU.2.trans (hM u hu)).trans ((le_max_left M M').trans (le_max_right _ _)),
    (hV.2.trans (hM' v hv)).trans ((le_max_right M M').trans (le_max_right _ _))⟩

/-- The fifth-root scale stays below one, meets the energy and radius
constraints, and makes the sixteenth-power error small at cubic order. -/
theorem fastTrial_scale (c : Constants) {D δ η ε L : ℝ}
    (hD : 0 < D) (hδ : 0 < δ) (hη : 0 < η) (hε : 0 < ε) (hL : 0 ≤ L) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ b ^ 5 = a * D ∧ a * D ≤ η ∧
      2 * (a * D) * (2 * (a * D) / c.mass) ^ 4 < a * δ ∧ L * b ^ 16 < ε * a ^ 3 := by
  let E (a : ℝ) := a * D
  let b (a : ℝ) := E a ^ (1 / 5 : ℝ)
  let ρ (a : ℝ) := (2 * D) * (2 * E a / c.mass) ^ 4
  have hE : Continuous E := continuous_id.mul continuous_const
  have hb : Continuous b := (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 5 : ℝ))).comp hE
  have hρ : Continuous ρ := continuous_const.mul (((continuous_const.mul hE).div_const _).pow 4)
  have hE0 : E 0 = 0 := zero_mul _
  have hb0 : b 0 = 0 := by simp only [b, hE0, Real.zero_rpow (by norm_num : (1 / 5 : ℝ) ≠ 0)]
  have hρ0 : ρ 0 = 0 := by simp [ρ, hE0]
  have hFactor : 0 < 1 + L * D ^ 3 :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hL (pow_nonneg hD.le _))
  let τ := min 1 (ε / (1 + L * D ^ 3))
  have hτ : 0 < τ := lt_min one_pos (div_pos hε hFactor)
  have hSmallE : ∀ᶠ a in 𝓝 (0 : ℝ), E a < η :=
    hE.continuousAt.eventually_lt_const (by simpa only [hE0] using hη)
  have hSmallB : ∀ᶠ a in 𝓝 (0 : ℝ), b a < τ :=
    hb.continuousAt.eventually_lt_const (by simpa only [hb0] using hτ)
  have hSmallρ : ∀ᶠ a in 𝓝 (0 : ℝ), ρ a < δ :=
    hρ.continuousAt.eventually_lt_const (by simpa only [hρ0] using hδ)
  have hPositive : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  filter_upwards [hPositive, hSmallE.filter_mono nhdsWithin_le_nhds,
    hSmallB.filter_mono nhdsWithin_le_nhds, hSmallρ.filter_mono nhdsWithin_le_nhds]
    with a ha haE haB haρ
  have hEa : 0 < E a := mul_pos ha hD
  have hBa : 0 < b a := Real.rpow_pos_of_pos hEa _
  have hRoot : b a ^ 5 = E a := by
    change (E a ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = E a
    rw [← Real.rpow_mul_natCast hEa.le (1 / 5) 5]
    norm_num
  have hErr : L * D ^ 3 * b a < ε := by
    have hDiv : b a < ε / (1 + L * D ^ 3) := haB.trans_le (min_le_right _ _)
    calc
      L * D ^ 3 * b a = b a * (L * D ^ 3) := mul_comm _ _
      _ ≤ b a * (1 + L * D ^ 3) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hBa.le
      _ < ε := (lt_div_iff₀ hFactor).mp hDiv
  refine ⟨b a, hBa, haB.le.trans (min_le_left _ _), hRoot, haE.le, ?_, ?_⟩
  · calc
      2 * (a * D) * (2 * (a * D) / c.mass) ^ 4 = a * ρ a := by dsimp only [ρ, E]; ring
      _ < a * δ := mul_lt_mul_of_pos_left haρ ha
  · calc
      L * b a ^ 16 = L * (b a ^ 5) ^ 3 * b a := by ring
      _ = (L * D ^ 3 * b a) * a ^ 3 := by rw [hRoot]; dsimp only [E]; ring
      _ < ε * a ^ 3 := mul_lt_mul_of_pos_right hErr (pow_pos ha _)

end QG.Scalar.Scattering
