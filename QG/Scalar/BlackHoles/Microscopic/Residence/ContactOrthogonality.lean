import QG.Scalar.BlackHoles.Microscopic.Residence.ContactAddresses

/-! The canonical shared address system makes distinct words of equal
debit orthogonal in trace before the common right mixer. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ComplexConjugate BigOperators

namespace QG.Scalar.Microscopic

variable {s : IdleLaw.Setting} {d : Mesh s} (D : Allocation d) (F : Barrier)

private theorem amplitude_eq_of_reaches {m r k : ℕ} {ν : IdleLaw.Word}
    (hv : reaches D m ν k) (hr : D.label (D.I m) m ν k = r) (b : Address) :
    IdleLaw.amplitude D F m r b =
      if b.2.1 = D.label (D.I m) b.1 (ν - b.2.2) k ∧ acceptable d m b
      then emitted s F m ν b.2.2 else 0 := by
  have he : ∃ y : IdleLaw.Word × ℕ, reaches D m y.1 y.2 ∧ D.label (D.I m) m y.1 y.2 = r :=
    ⟨(ν, k), hv, hr⟩
  have hu := reached_axis_unique D (Classical.choose_spec he).1 hv (Classical.choose_spec he).2 hr
  rw [IdleLaw.amplitude, dite_eq_left he]
  rw [show Classical.choose he = (ν, k) from Prod.ext hu.1 hu.2]

private theorem amplitude_address_of_ne_zero {m r k : ℕ} {b : Address} {ν : IdleLaw.Word}
    (hν : reaches D m ν k) (hr : D.label (D.I m) m ν k = r)
    (h : IdleLaw.amplitude D F m r b ≠ 0) :
    b.2.2 ≤ ν ∧ b.2.1 = D.label (D.I m) b.1 (ν - b.2.2) k := by
  rw [amplitude_eq_of_reaches D F hν hr] at h
  split at h
  next hh =>
    refine ⟨?_, hh.1⟩
    by_contra hn
    exact h (by simp [emitted, hn])
  next =>
    exact False.elim (h rfl)

private theorem reached_of_amplitude_ne_zero {m r : ℕ} {b : Address}
    (h : IdleLaw.amplitude D F m r b ≠ 0) :
    ∃ ν k, reaches D m ν k ∧ D.label (D.I m) m ν k = r := by
  unfold IdleLaw.amplitude at h
  split at h
  next he =>
    exact ⟨(Classical.choose he).1, (Classical.choose he).2, Classical.choose_spec he⟩
  next =>
    exact False.elim (h rfl)

/-- At a fixed source axis two distinct equal-debit words cannot both
have nonzero amplitude in the same reflected axis. -/
theorem common_source_cross_zero {m r k : ℕ} {α β : IdleLaw.Word}
    (hdeb : index α = index β) (hab : α ≠ β) :
    conj (IdleLaw.amplitude D F m r (m - index α, k, α)) *
      IdleLaw.amplitude D F m r (m - index α, k, β) = 0 := by
  by_cases ha : IdleLaw.amplitude D F m r (m - index α, k, α) = 0
  · simp [ha]
  by_cases hb : IdleLaw.amplitude D F m r (m - index α, k, β) = 0
  · simp [hb]
  obtain ⟨ν, j, hν, hr⟩ := reached_of_amplitude_ne_zero D F ha
  obtain ⟨hαν, hkα⟩ := amplitude_address_of_ne_zero D F hν hr ha
  obtain ⟨hβν, hkβ⟩ := amplitude_address_of_ne_zero D F hν hr hb
  have ha' : (contactAddress D m j ν α).2.1 = k := hkα.symm
  have hb' : (contactAddress D m j ν β).2.1 = k := by
    simpa only [contactAddress, ← hdeb] using hkβ.symm
  exact False.elim (same_debit_distinct_reflections D hν.1 hαν hβν hdeb hab (ha'.trans hb'.symm))

/-- The two actual unmixed word effects have the cross trace required by
the Haar path proof. The sum retains all reached and unused source axes. -/
theorem common_target_trace_zero {m : ℕ} {α β : IdleLaw.Word}
    (hdeb : index α = index β) (hab : α ≠ β) :
    (∑ r : Fin (dimension d m), ∑ k : Fin (dimension d (m - index α)),
      conj (IdleLaw.amplitude D F m r.val (m - index α, k.val, α)) *
        IdleLaw.amplitude D F m r.val (m - index α, k.val, β)) = 0 := by
  simp only [common_source_cross_zero D F hdeb hab, Finset.sum_const_zero]

/-- For a fixed output word, distinct initial axes cannot reuse the same
reflected slot. This is the diagonal effect before mixing. -/
theorem common_word_offdiag_zero {m i j k : ℕ} {α : IdleLaw.Word} (hij : i ≠ j) :
    conj (IdleLaw.amplitude D F m i (m - index α, k, α)) *
      IdleLaw.amplitude D F m j (m - index α, k, α) = 0 := by
  by_cases ha : IdleLaw.amplitude D F m i (m - index α, k, α) = 0
  · simp [ha]
  by_cases hb : IdleLaw.amplitude D F m j (m - index α, k, α) = 0
  · simp [hb]
  obtain ⟨ν, a, hν, hi⟩ := reached_of_amplitude_ne_zero D F ha
  obtain ⟨β, b, hβ, hj⟩ := reached_of_amplitude_ne_zero D F hb
  obtain ⟨hαν, hka⟩ := amplitude_address_of_ne_zero D F hν hi ha
  obtain ⟨hαβ, hkb⟩ := amplitude_address_of_ne_zero D F hβ hj hb
  have ee := D.disjoint m (m - index α) (ν - α) a (β - α) b
    (reflected_resident hν.1 hαν) (reflected_resident hβ.1 hαβ) (hka.symm.trans hkb)
  have hνβ : ν = β := by
    calc
      ν = (ν - α) + α := (tsub_add_cancel_of_le hαν).symm
      _ = (β - α) + α := congrArg (· + α) ee.1
      _ = β := tsub_add_cancel_of_le hαβ
  have hr : D.label (D.I m) m ν a = D.label (D.I m) m β b := by
    rw [hνβ, ee.2]
  exact False.elim (hij (hi.symm.trans (hr.trans hj)))

end QG.Scalar.Microscopic
