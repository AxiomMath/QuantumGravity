import QG.Scalar.BlackHoles.Microscopic.Residence.CavityCapacity
import QG.Scalar.BlackHoles.Microscopic.Residence.ContactTrace
import QG.Scalar.BlackHoles.Microscopic.Residence.ContactOrthogonality

/-! The exact stationary nonempty-word trace before approximating the
cavity multiplicities. The mixer is the same on all outgoing rows. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical BigOperators

namespace QG.Scalar.Microscopic

open private cavityWords_finite from QG.Scalar.BlackHoles.Microscopic.Residence.CavityCapacity
open private reached_of_amplitude_ne_zero amplitude_address_of_ne_zero from
  QG.Scalar.BlackHoles.Microscopic.Residence.ContactOrthogonality

variable {s : IdleLaw.Setting} {d : Mesh s} (D : Allocation d) (F : Barrier)

/-- The initial oscillator words retained at the actual ten-percent debit
cutoff at level `m`. -/
abbrev AdmittedCavityWord (m : ℕ) := CavityWords (D.I m) (m / 10)

instance (m : ℕ) : Fintype (AdmittedCavityWord D m) :=
  let _ := cavityWords_finite (l := m / 10) (fun i hi => ((D.bands m i).mp hi).1)
  Fintype.ofFinite _

private abbrev CavityAxis (m : ℕ) :=
  (ν : AdmittedCavityWord D m) × Fin (residual d (D.I m) (m - index ν.val))

private theorem cavityAxis_reaches {m : ℕ} (a : CavityAxis D m) :
    reaches D m a.1.val a.2.val := by
  have hc := (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mp a.1.property.2
  refine ⟨⟨a.1.property.1, ?_, a.2.isLt⟩, ?_⟩ <;> omega

private def cavityAxisLabel (m : ℕ) : CavityAxis D m ↪ Fin (dimension d m) where
  toFun a := ⟨D.label (D.I m) m a.1.val a.2.val, D.range _ _ _ _ (cavityAxis_reaches D a).1⟩
  inj' := by
    intro a b h
    obtain ⟨h₁, h₂⟩ := reached_axis_unique D (cavityAxis_reaches D a) (cavityAxis_reaches D b)
      (congrArg Fin.val h) rfl
    obtain ⟨a, i⟩ := a
    obtain ⟨b, j⟩ := b
    have h₃ : a = b := Subtype.ext h₁
    subst b
    exact congrArg (Sigma.mk a) (Fin.ext h₂)

private theorem cavityAxisLabel_of_reaches {m k : ℕ} {ν : IdleLaw.Word}
    (h : reaches D m ν k) :
    ∃ a : CavityAxis D m, a.1.val = ν ∧ a.2.val = k := by
  have hcut := (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr (show index ν * 10 ≤ m by
    simpa [mul_comm] using h.2)
  exact ⟨⟨⟨ν, h.1.1, hcut⟩, ⟨k, h.1.2.2⟩⟩, rfl, rfl⟩

private theorem sum_destination_amplitude {m : ℕ} (a : CavityAxis D m) (α : IdleLaw.Word) :
    (∑ k : Fin (dimension d (m - index α)),
      ‖IdleLaw.amplitude D F m (cavityAxisLabel D m a).val (m - index α, k.val, α)‖ ^ 2) =
      ‖emitted s F m a.1.val α‖ ^ 2 := by
  let ν := a.1.val
  let j := a.2.val
  have hν : reaches D m ν j := cavityAxis_reaches D a
  have hr : D.label (D.I m) m ν j = (cavityAxisLabel D m a).val := rfl
  by_cases ha : α ≤ ν
  · let k₀ : Fin (dimension d (m - index α)) :=
      ⟨(contactAddress D m j ν α).2.1, (contactAddress_acceptable D hν.1 ha).2.1⟩
    rw [Finset.sum_eq_single k₀]
    · have h := amplitude_contactAddress D F hν ha
      rw [← hr]
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2) h
    · intro k _ hk
      have hz : IdleLaw.amplitude D F m (cavityAxisLabel D m a).val (m - index α, k.val, α) = 0 := by
        by_contra h
        apply hk
        exact Fin.ext (amplitude_address_of_ne_zero D F hν hr h).2
      simp [hz]
    · simp
  · rw [IdleLaw.emitted, ite_eq_right ha]
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    apply Finset.sum_eq_zero
    intro k _
    have hz : IdleLaw.amplitude D F m (cavityAxisLabel D m a).val (m - index α, k.val, α) = 0 := by
      by_contra h
      exact ha (amplitude_address_of_ne_zero D F hν hr h).1
    simp [hz]

/-- The normalized trace is the exact finite population sum of the
conditional bosonic transmission weights, with the original floors. -/
theorem transition_eq_cavity_sum (g : Gates F d) (m : ℕ)
    (hm : main d m ∨ lowRange d m) (α : IdleLaw.Word) (hα : α ≠ 0) :
    transition g m α =
      (∑ ν : AdmittedCavityWord g.slots m,
        (residual d (g.slots.I m) (m - index ν.val) : ℝ) * ‖emitted s F m ν.val α‖ ^ 2) /
          (dimension d m : ℝ) := by
  let D := g.slots
  rw [transition_unmixed g m hm α hα]
  congr 1
  let S (r : Fin (dimension d m)) := ∑ k : Fin (dimension d (m - index α)),
    ‖IdleLaw.amplitude D F m r.val (m - index α, k.val, α)‖ ^ 2
  change (∑ r, S r) = _
  calc
    (∑ r, S r) = ∑ a : CavityAxis D m, S (cavityAxisLabel D m a) := by
      rw [← Finset.sum_map]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      apply Finset.sum_eq_zero
      intro k _
      have h0 : IdleLaw.amplitude D F m r.val (m - index α, k.val, α) = 0 := by
        by_contra h
        obtain ⟨ν, j, hrj, hl⟩ := reached_of_amplitude_ne_zero D F h
        obtain ⟨a, hν, hj⟩ := cavityAxisLabel_of_reaches D hrj
        have ha : cavityAxisLabel D m a = r := by
          apply Fin.ext
          change D.label (D.I m) m a.1.val a.2.val = r.val
          exact (congrArg₂ (D.label (D.I m) m) hν hj).trans hl
        exact hr (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
      simp [h0]
    _ = ∑ a : CavityAxis D m, ‖emitted s F m a.1.val α‖ ^ 2 :=
      Finset.sum_congr rfl (fun a _ => sum_destination_amplitude D F a α)
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl

end QG.Scalar.Microscopic
