import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryPartnerSeparation
import QG.Scalar.BlackHoles.Microscopic.Partners.Walk

/-! A second exterior lowering word in the same scalar sign and at
the same total grid price as the literal monopole fallback. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical

namespace QG.Scalar.Microscopic

open private dimension_zero from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
open private monopoleGamma_mem from QG.Scalar.BlackHoles.Microscopic.Partners.TerminalContact

variable {s : IdleLaw.Setting} {d : Mesh s}

private def fallbackFirst (m : ℕ) : ℕ := m / 3

private def fallbackLast (m : ℕ) : ℕ := m - 2 * fallbackFirst m

/-- Three scalar monopoles keep the scalar-count character of the
original one-monopole lowering. The last frequency absorbs the
integer remainder at the same source price. -/
def partnerFallbackWord (m : ℕ) : IdleLaw.Word :=
  PartnerPorts.mono (fallbackFirst m) +
    PartnerPorts.mono (fallbackFirst m) + PartnerPorts.mono (fallbackLast m)

private theorem fallbackFirst_le_last (m : ℕ) : fallbackFirst m ≤ fallbackLast m := by
  unfold fallbackLast fallbackFirst
  omega

theorem partnerFallbackWord_index (m : ℕ) : index (partnerFallbackWord m) = m := by
  unfold partnerFallbackWord
  rw [index_add, index_add]
  simp only [PartnerPorts.mono, index, Finsupp.sum_single_index, mul_zero, mul_one]
  unfold fallbackLast fallbackFirst
  omega

theorem partnerFallbackWord_support {m : ℕ} {i : Bin} (hi : i ∈ (partnerFallbackWord m).support) :
    i = (monopole,fallbackFirst m) ∨ i = (monopole,fallbackLast m) := by
  rcases Finset.mem_union.mp (Finsupp.support_add hi) with h | h
  · rcases Finset.mem_union.mp (Finsupp.support_add h) with h | h <;>
      exact Or.inl (by simpa [PartnerPorts.mono] using h)
  · exact Or.inr (by simpa [PartnerPorts.mono] using h)

theorem partnerFallbackWord_acceptable {m : ℕ} (hm : 3 ≤ m) :
    acceptable d m (0,0,partnerFallbackWord m) := by
  refine ⟨by simp [partnerFallbackWord_index], by simp [dimension_zero], ?_⟩
  intro i hi
  have hp : 0 < fallbackFirst m := by unfold fallbackFirst; omega
  rcases partnerFallbackWord_support hi with rfl | rfl
  · exact hp
  · exact hp.trans_le (fallbackFirst_le_last m)

theorem partnerFallbackWord_ne_mono {m : ℕ} (hm : 3 ≤ m) :
    partnerFallbackWord m ≠ PartnerPorts.mono m := by
  have hf : fallbackFirst m ≠ m := by unfold fallbackFirst; omega
  have hl : fallbackLast m ≠ m := by unfold fallbackLast fallbackFirst; omega
  intro h
  have h' := congrFun (congrArg DFunLike.coe h) (monopole,m)
  simp [partnerFallbackWord, PartnerPorts.mono, hf, hl] at h'

private theorem partnerFallbackWord_trigger_eq (F : Barrier) (m : ℕ) :
    allTrigger F m (partnerFallbackWord m) s =
      Γ F .scalar 0 (mass s m * mass s (fallbackFirst m)) ^ 2 *
        Γ F .scalar 0 (mass s m * mass s (fallbackLast m)) := by
  let γ (i : Bin) := Γ F i.1.type i.1.degree (mass s m * mass s i.2)
  have hadd (ν η : IdleLaw.Word) :
      allTrigger F m (ν + η) s = allTrigger F m ν s * allTrigger F m η s := by
    change (ν + η).prod (fun i n => γ i ^ n) =
      ν.prod (fun i n => γ i ^ n) * η.prod (fun i n => γ i ^ n)
    exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
  unfold partnerFallbackWord
  rw [hadd, hadd]
  simp [allTrigger, PartnerPorts.mono, monopole, pow_two]

theorem partnerFallbackWord_trigger (F : Barrier) (hspace : 0 < spacing s) {m : ℕ}
    (hm : 3 ≤ m) : allTrigger F m (partnerFallbackWord m) s ∈ Set.Ioc 0 1 := by
  have hp : 0 < fallbackFirst m := by unfold fallbackFirst; omega
  have hmass (k : ℕ) (hk : 0 < k) : 0 < mass s m * mass s k :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hspace)
      (mul_pos (Nat.cast_pos.mpr hk) hspace)
  have hΓ {z : ℝ} (hz : 0 < z) : Γ F .scalar 0 z ∈ Set.Ioc 0 1 :=
    ⟨(show 0 < 16 * z ^ 2 / (1 + 16 * z ^ 2) by positivity).trans_le
      (QG.Scalar.Barriers.gamma_monopole_static F hz), (monopoleGamma_mem F hz).2⟩
  have h₁ := hΓ (hmass _ hp)
  have h₂ := hΓ (hmass _ (hp.trans_le (fallbackFirst_le_last m)))
  rw [partnerFallbackWord_trigger_eq]
  exact ⟨mul_pos (pow_pos h₁.1 _) h₂.1, (mul_le_of_le_one_left h₂.1.le (pow_le_one₀ h₁.1.le h₁.2)).trans h₂.2⟩

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}

/-- For the exterior fallback both lines of the second word lie
above the top of the partner band. The margin includes the integer
remainder and the full oscillator cell width. -/
theorem partnerFallbackWord_disjoint (P : PartnerPorts.Data x H F d D)
    (hR : 0 < s.2.1) (hL : 0 < length₂ s)
    (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7/2 : ℝ) * spacing s ≤ threshold s)
    {m : ℕ} (hm : threshold s < mass s m) :
    PartnerWalk.disjointLines P (partnerFallbackWord m) := by
  have hfloor : m ≤ 3 * fallbackFirst m + 2 := by unfold fallbackFirst; omega
  have hfloor' : mass s m ≤ 3 * mass s (fallbackFirst m) + 2 * spacing s := by
    have h' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfloor : (m : ℝ) ≤ ↑(3 * fallbackFirst m + 2))
      P.spacingPositive.le
    push_cast at h'
    simpa only [IdleLaw.mass, add_mul, mul_assoc] using h'
  have hlo : P.C * PartnerPorts.bandScale s + spacing s / 2 < mass s (fallbackFirst m) := by
    linarith only [hmargin,hm,hfloor']
  intro i hi j hj
  have hi' : fallbackFirst m ≤ i.2 := by
    rcases partnerFallbackWord_support hi with rfl | rfl
    · exact le_rfl
    · exact fallbackFirst_le_last m
  rw [stationaryPortBand_eq hR hL]
  refine Set.disjoint_left.mpr fun ω hω hP => ?_
  have hw := (P.bands j hj hP).2
  have hl : mass s i.2 - spacing s/2 < ω := hω.1
  have hm' : mass s (fallbackFirst m) ≤ mass s i.2 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi') P.spacingPositive.le
  linarith only [hlo,hw,hl,hm']

end QG.Scalar.Microscopic
