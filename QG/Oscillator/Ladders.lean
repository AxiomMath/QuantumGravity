import QG.Oscillator.Hermite

/-! Polynomial oscillator algebra in the actual coordinates. The occupation index ranges
over all multi-indices. No choice of a highest level enters. -/

noncomputable section
open MvPolynomial
namespace QG.Oscillator
open ScalarModel

abbrev Occupation (n : ℕ) := Fin n → ℕ

variable {n : ℕ} {hbar : ℝ}

def step (i : Fin n) : Occupation n := Pi.single i 1

def level (m : Occupation n) : ℕ := ∑ i, m i

@[simp] theorem step_self (i : Fin n) : step i i = 1 := Pi.single_eq_same i 1

@[simp] theorem step_ne {i j : Fin n} (h : i ≠ j) : step j i = 0 := Pi.single_eq_of_ne h 1

theorem step_le {m : Occupation n} {i : Fin n} (hi : 0 < m i) : step i ≤ m := by
  intro j
  by_cases hj : j = i
  · subst j
    exact (step_self i).le.trans hi
  simp [hj]

@[simp] theorem level_zero : level (0 : Occupation n) = 0 := by simp [level]

@[simp] theorem level_add_step (m : Occupation n) (i : Fin n) :
    level (m + step i) = level m + 1 := by
  simp [level, step, Pi.single_apply, Finset.sum_add_distrib]

theorem occupation_le_level (m : Occupation n) (i : Fin n) : m i ≤ level m :=
  Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem occupation_induction {P : Occupation n → Prop} (m : Occupation n)
    (zero : P 0) (succ : ∀ k i, P k → P (k + step i)) : P m := by
  induction m using WellFounded.induction (measure level).wf with
  | h m ih =>
    by_cases hm : m = 0
    · simpa [hm] using zero
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    have he := tsub_add_cancel_of_le (step_le (Nat.pos_of_ne_zero hi))
    have hl : level (m - step i) < level m := by
      have : level (m - step i) + 1 = level m := by rw [← level_add_step, he]
      omega
    exact he ▸ succ (m - step i) i (ih _ hl)

/-- One real factor in both canonical operators. -/
def scale (hbar : ℝ) : ℝ := Real.sqrt (hbar / 2)

theorem scale_pos (hh : 0 < hbar) : 0 < scale hbar := Real.sqrt_pos.mpr (by positivity)

theorem scale_ne (hh : 0 < hbar) : (scale hbar : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (scale_pos hh).ne'

theorem scale_sq (hh : 0 < hbar) : (scale hbar : ℂ) ^ 2 = hbar / 2 := by
  unfold scale
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  push_cast
  rfl

def annihilate (hbar : ℝ) (i : Fin n) : Module.End ℂ (CorePoly n) :=
  (scale hbar : ℂ) • (pderiv i).toLinearMap

def create (hbar : ℝ) (i : Fin n) : Module.End ℂ (CorePoly n) :=
  (scale hbar : ℂ)⁻¹ • LinearMap.mulLeft ℂ (X i) - annihilate hbar i

theorem annihilate_apply (i : Fin n) (p : CorePoly n) :
    annihilate hbar i p = (scale hbar : ℂ) • pderiv i p := rfl

theorem create_apply (i : Fin n) (p : CorePoly n) :
    create hbar i p = (scale hbar : ℂ)⁻¹ • (X i * p) - annihilate hbar i p := rfl

theorem q_ladders (hh : 0 < hbar) (i : Fin n) (p : CorePoly n) :
    polyOp hbar (.inl i) p = (scale hbar : ℂ) • (annihilate hbar i p + create hbar i p) := by
  rw [create_apply, add_sub_cancel, smul_inv_smul₀ (scale_ne hh)]
  rfl

theorem p_ladders (hh : 0 < hbar) (i : Fin n) (p : CorePoly n) :
    polyOp hbar (.inr i) p =
      Complex.I • (scale hbar : ℂ) • (create hbar i p - annihilate hbar i p) := by
  change Complex.I • (X i * p - (hbar : ℂ) • pderiv i p) = _
  congr 1
  rw [create_apply, annihilate_apply, smul_sub, smul_sub, smul_inv_smul₀ (scale_ne hh),
    smul_smul, ← sq, scale_sq hh]
  module

theorem pderiv_commute (i j : Fin n) (p : CorePoly n) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    simp only [pderiv_mul, map_add, hp]
    have h (a b : Fin n) : pderiv a (pderiv b (X k : CorePoly n)) = 0 := by
      by_cases he : k = b <;> simp [pderiv_X, he]
    rw [h, h]
    ring

theorem annihilate_commute (i j : Fin n) (p : CorePoly n) :
    annihilate hbar i (annihilate hbar j p) = annihilate hbar j (annihilate hbar i p) := by
  simp only [annihilate_apply, map_smul, pderiv_commute i j]

theorem annihilate_X (i j : Fin n) (p : CorePoly n) :
    annihilate hbar i (X j * p) =
      X j * annihilate hbar i p + if i = j then (scale hbar : ℂ) • p else 0 := by
  by_cases h : i = j
  · subst j
    simp [annihilate_apply, smul_add, add_comm]
  simp [annihilate_apply, pderiv_X_of_ne (Ne.symm h), h]

theorem create_commute (i j : Fin n) : Commute (create hbar i) (create hbar j) := by
  show create hbar i * create hbar j = create hbar j * create hbar i
  apply LinearMap.ext
  intro p
  rw [Module.End.mul_apply, Module.End.mul_apply]
  simp only [create_apply, map_sub, map_smul, annihilate_X,
    annihilate_commute i j, ← mul_assoc, mul_comm (X i) (X j)]
  simp only [@eq_comm _ i j]
  module

theorem ladder_commutator (hh : 0 < hbar) (i j : Fin n) (p : CorePoly n) :
    annihilate hbar i (create hbar j p) =
      create hbar j (annihilate hbar i p) + if i = j then p else 0 := by
  rw [create_apply, map_sub, map_smul, annihilate_X, annihilate_commute i j, create_apply,
    smul_add]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h, inv_smul_smul₀ (scale_ne hh)]
    abel
  simp [h]

private def letters (m : Occupation n) : List (Fin n) :=
  Finset.univ.toList.flatMap fun i => List.replicate (m i) i

private theorem count_letters (m : Occupation n) (i : Fin n) :
    (letters m).count i = m i := by
  simp [letters, List.count_flatMap, Finset.sum_map_toList, Function.comp_def,
    List.count_replicate]

/-- Unnormalized finite Hermite occupation, with vacuum polynomial 1. -/
def packet (hbar : ℝ) (m : Occupation n) : CorePoly n :=
  ((letters m).map (create hbar)).prod 1

@[simp] theorem packet_zero : packet hbar (0 : Occupation n) = 1 := by
  have he : letters (0 : Occupation n) = [] := by
    simpa using ((List.perm_iff_count (l₁ := letters (0 : Occupation n)) (l₂ := [])).mpr
      (by simp [count_letters]))
  simp [packet, he]

theorem create_packet (m : Occupation n) (i : Fin n) :
    create hbar i (packet hbar m) = packet hbar (m + step i) := by
  have hp : (i :: letters m).Perm (letters (m + step i)) := by
    apply List.perm_iff_count.mpr
    intro j
    simp [List.count_cons, count_letters, step, Pi.single_apply, @eq_comm _ i j]
  have he := (hp.map (create hbar)).prod_eq'
    (List.pairwise_map.mpr (List.pairwise_of_forall (create_commute (hbar := hbar))))
  exact congrArg (fun A : Module.End ℂ (CorePoly n) => A 1) he

theorem annihilate_packet_succ (hh : 0 < hbar) (m : Occupation n) (i : Fin n) :
    annihilate hbar i (packet hbar (m + step i)) = ((m i : ℂ) + 1) • packet hbar m := by
  induction m using occupation_induction with
  | zero =>
    rw [← create_packet, ladder_commutator hh]
    simp [annihilate_apply]
  | succ m j ih =>
    rw [add_right_comm m, ← create_packet, ladder_commutator hh, ih, map_smul, create_packet]
    by_cases h : i = j
    · subst j
      simp [add_smul]
    simp [h]

theorem annihilate_packet_zero (hh : 0 < hbar) {m : Occupation n} {i : Fin n}
    (h : m i = 0) : annihilate hbar i (packet hbar m) = 0 := by
  induction m using occupation_induction with
  | zero => simp [annihilate_apply]
  | succ m j ih =>
    have hne : i ≠ j := by rintro rfl; simp at h
    rw [← create_packet, ladder_commutator hh, ite_eq_right hne, ih (by simpa [hne] using h)]
    simp

theorem annihilate_packet (hh : 0 < hbar) (m : Occupation n) (i : Fin n) :
    annihilate hbar i (packet hbar m) = (m i : ℂ) • packet hbar (m - step i) := by
  by_cases hi : m i = 0
  · simp [annihilate_packet_zero hh hi, hi]
  have he := tsub_add_cancel_of_le (step_le (Nat.pos_of_ne_zero hi))
  conv_lhs => rw [← he, annihilate_packet_succ hh]
  congr 1
  exact_mod_cast (show (m - step i) i + 1 = m i by rw [← step_self i]; exact congrFun he i)

theorem create_annihilate_packet (hh : 0 < hbar) (m : Occupation n) (i : Fin n) :
    create hbar i (annihilate hbar i (packet hbar m)) = (m i : ℂ) • packet hbar m := by
  by_cases hi : m i = 0
  · simp [annihilate_packet_zero hh hi, hi]
  rw [annihilate_packet hh, map_smul, create_packet,
    tsub_add_cancel_of_le (step_le (Nat.pos_of_ne_zero hi))]

theorem span_packet (hh : 0 < hbar) :
    Submodule.span ℂ (Set.range (packet hbar (n := n))) = ⊤ := by
  let S := Submodule.span ℂ (Set.range (packet hbar (n := n)))
  have hm (m : Occupation n) : packet hbar m ∈ S := Submodule.subset_span ⟨m, rfl⟩
  have stable (i : Fin n) (p : CorePoly n) (hp : p ∈ S) : polyOp hbar (.inl i) p ∈ S := by
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      rw [q_ladders hh, create_packet, annihilate_packet hh]
      exact S.smul_mem _ (S.add_mem (S.smul_mem _ (hm _)) (hm _))
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | smul _ _ _ hx => rw [map_smul]; exact S.smul_mem _ hx
  apply top_unique
  intro p ht
  clear ht
  induction p using MvPolynomial.induction_on with
  | C z =>
    have : (1 : CorePoly n) ∈ S := by simpa using hm 0
    simpa [smul_eq_C_mul] using S.smul_mem z this
  | add p q hp hq => exact S.add_mem hp hq
  | mul_X p i hp =>
    rw [mul_comm]
    exact stable i p hp

end QG.Oscillator
