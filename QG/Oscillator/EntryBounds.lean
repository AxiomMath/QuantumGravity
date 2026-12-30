import QG.Oscillator.Shifts
import QG.Oscillator.Covariance
import QG.Spectral.Sparse

/-! Occupation entries, their fixed-width support and elementary estimates. -/
noncomputable section
open scoped InnerProductSpace
namespace QG.Oscillator
open ScalarModel Spectral

abbrev Entries (n : ℕ) := Occupation n → Occupation n → ℂ

variable {n r w : ℕ} {a A B : ℝ} {i j : Occupation n} {z u : ℂ}
  {H : Hilbert} {hbar : ℝ}

def diagEntry (d : Occupation n → ℝ) (i j : Occupation n) : ℂ :=
  if i = j then d j else 0

@[simp] theorem diagEntry_self (d : Occupation n → ℝ) (j : Occupation n) :
    diagEntry d j j = d j := by simp [diagEntry]

theorem diagEntry_ne (d : Occupation n → ℝ) (h : i ≠ j) : diagEntry d i j = 0 :=
  ite_eq_right h

theorem sparse_of_shift {T : Entries n} (h : ∀ i j, T i j ≠ 0 → Shift w i j) :
    SparseMatrix T ((2*w+1)^n) := by
  constructor
  · intro j
    obtain ⟨s,hs,hu⟩ := shift_cover j w
    exact ⟨s,hs,fun i he => hu i (h i j he)⟩
  · intro i
    obtain ⟨s,hs,hu⟩ := shift_cover i w
    exact ⟨s,hs,fun j he => hu j (h i j he).symm⟩

variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

abbrev weylEntry (P : PhasePoly n) : Entries n := coreEntry hh U (weyl hbar P)

theorem coreEntry_weight (d : Occupation n → ℝ) :
    coreEntry hh U (weight hh U d) = diagEntry d := by
  funext i j
  rw [coreEntry,weight_unitPoly,map_smul,inner_smul_right,
    orthonormal_iff_ite.mp (unitPoly_orthonormal hh U)]
  simp [diagEntry]

theorem coreEntry_sum {ι : Type*} (s : Finset ι) (T : ι → CoreOp n) (i j : Occupation n) :
    coreEntry hh U (∑ t ∈ s, T t) i j = ∑ t ∈ s, coreEntry hh U (T t) i j := by
  simp only [coreEntry,LinearMap.sum_apply,map_sum,inner_sum]

theorem coreEntry_sub (P Q : CoreOp n) (i j : Occupation n) :
    coreEntry hh U (P-Q) i j = coreEntry hh U P i j - coreEntry hh U Q i j := by
  simp only [coreEntry,LinearMap.sub_apply,map_sub,inner_sub_right]

theorem coreEntry_columns {T : PartialOp H} {A : CoreOp n}
    (h : ∀ p, Graph T (core hh U p) (core hh U (A p))) :
    MatrixColumns T (occupationBasis hh U) (coreEntry hh U A) := by
  intro j
  rw [occupationBasis_apply]
  refine ⟨_, h _, fun i => ?_⟩
  rw [HilbertBasis.repr_apply_apply,occupationBasis_apply]
  rfl

theorem columns_coreEntry {T : PartialOp H} {A : CoreOp n}
    (h : MatrixColumns T (occupationBasis hh U) (coreEntry hh U A)) (p : CorePoly n) :
    Graph T (core hh U p) (core hh U (A p)) := by
  let L := (core hh U).prod ((core hh U).comp A)
  have hs : (⊤ : Submodule ℂ (CorePoly n)) ≤ T.graph.comap L := by
    rw [← span_unitPoly hh U]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨y,hy,he⟩ := h j
    have hey : y = core hh U (A (unitPoly hh U j)) := by
      apply (occupationBasis hh U).repr.injective
      apply lp.ext
      funext i
      rw [he,HilbertBasis.repr_apply_apply,occupationBasis_apply]
      rfl
    rw [hey,occupationBasis_apply] at hy
    exact Recognition.graphMem.mp hy
  exact Recognition.graphMem.mpr (hs (Submodule.mem_top (x := p)))

/-- Support and size at one entry. r counts the initial columns in total
number on which the entry must vanish. No estimate depends on a selector degree. -/
structure EntryBound (w r : ℕ) (a A : ℝ) (i j : Occupation n) (z : ℂ) : Prop where
  support : z ≠ 0 → Shift w i j ∧ r ≤ level j
  bound : ‖z‖ ≤ A * shiftLevel j ^ w * growth a j

theorem EntryBound.of_ne (hA : 0 ≤ A)
    (h : z ≠ 0 → Shift w i j ∧ r ≤ level j ∧ ‖z‖ ≤ A * shiftLevel j ^ w * growth a j) :
    EntryBound w r a A i j z := by
  by_cases hz : z = 0
  · subst z
    have := shiftLevel_pos j
    have := growth_pos a j
    exact ⟨fun e => (e rfl).elim,by rw [norm_zero]; positivity⟩
  exact ⟨fun _ => ⟨(h hz).1,(h hz).2.1⟩,(h hz).2.2⟩

theorem EntryBound.mono {v l : ℕ} (h : EntryBound w r a A i j z)
    (hw : w ≤ v) (hr : l ≤ r) (hB : 0 ≤ B) (hab : A ≤ B) :
    EntryBound v l a B i j z := by
  refine ⟨fun he => ⟨(h.support he).1.mono hw, hr.trans (h.support he).2⟩,h.bound.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hab (pow_le_pow_right₀ (shiftLevel_one j) hw)
      (pow_nonneg (shiftLevel_pos j).le _) hB) (growth_pos _ _).le

theorem EntryBound.add (hz : EntryBound w r a A i j z) (hu : EntryBound w r a B i j u) :
    EntryBound w r a (A+B) i j (z+u) := by
  refine ⟨fun he => ?_,(norm_add_le z u).trans ?_⟩
  · by_cases h : z = 0
    · exact hu.support (by rwa [h,zero_add] at he)
    exact hz.support h
  · rw [add_mul,add_mul]
    exact add_le_add hz.bound hu.bound

theorem EntryBound.mul (hz : EntryBound w r a A i j z) (c : ℂ) :
    EntryBound w r a (‖c‖ * A) i j (c*z) := by
  refine ⟨fun he => hz.support (right_ne_zero_of_mul he),?_⟩
  simpa only [norm_mul,mul_assoc] using mul_le_mul_of_nonneg_left hz.bound (norm_nonneg c)

theorem EntryBound.sum {ι : Type*} {s : Finset ι} {f : ι → ℂ} {c : ι → ℝ}
    (h : ∀ t ∈ s, EntryBound w r a (c t) i j (f t)) :
    EntryBound w r a (∑ t ∈ s, c t) i j (∑ t ∈ s, f t) := by
  refine ⟨fun he => ?_,(norm_sum_le _ _).trans ?_⟩
  · by_contra hf
    exact he (Finset.sum_eq_zero fun t ht => by
      by_contra hz
      exact hf ((h t ht).support hz))
  · rw [Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_le_sum fun t ht => (h t ht).bound

theorem EntryBound.absorb {b D : ℝ} (h : EntryBound w r a A i j z)
    (hA : 0 ≤ A) (hb : shiftLevel j ^ w * growth a j ≤ D * growth b j) :
    ‖z‖ ≤ A * D * growth b j := by
  refine h.bound.trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb hA

end QG.Oscillator
