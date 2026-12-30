import QG.ScalarModel.BlackHoles.Visit
import QG.Scalar.BlackHoles.Barriers.Apertures.Scattering
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

/-! Volume V, cavity and common mixing. The ordinary contact uses the two
complex entries of the incident horizon column, with exterior vacuum. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped BigOperators Classical

namespace QG.Scalar.Microscopic

/-- The passive two-port amplitude for transmitting `a` of `n` incident
quanta, with vacuum at the second input. -/
def splitCoefficient (transmitted reflected : ℂ) (n a : ℕ) : ℂ :=
  ↑(Real.sqrt (n.choose a)) * transmitted ^ a * reflected ^ (n - a)

theorem norm_splitCoefficient_sq (t b : ℂ) (n a : ℕ) :
    ‖splitCoefficient t b n a‖ ^ 2 =
      (‖t‖ ^ 2) ^ a * (‖b‖ ^ 2) ^ (n - a) * n.choose a := by
  rw [splitCoefficient, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [← pow_mul]
  rw [Nat.mul_comm a 2, Nat.mul_comm (n - a) 2]
  ring

theorem sum_splitCoefficient (t b : ℂ) (n : ℕ) (h : ‖t‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    ∑ a : Fin (n + 1), ‖splitCoefficient t b n a‖ ^ 2 = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => ‖splitCoefficient t b n a‖ ^ 2)]
  simp_rw [norm_splitCoefficient_sq]
  rw [← add_pow, h, one_pow]

theorem scattering_horizon_column (F : Barrier) (i : ModeIndex) {z : ℝ} (hz : 0 < z) :
    ‖scattering F i z 1 0‖ ^ 2 + ‖scattering F i z 0 0‖ ^ 2 = 1 := by
  simpa [scattering, ← Scalar.Barriers.reflect_norm F i, add_comm,
    Γ, BH.trans] using Scalar.Barriers.reflect_balance F i hz

/-- The set of words transmitted from a fixed incident occupation on a
finite list. Every word outside this set has zero contact amplitude. -/
abbrev Transmitted (I : Finset Bin) (ν : IdleLaw.Word) :=
  (i : I) → Fin (ν i.val + 1)

def transmittedWord {I : Finset Bin} {ν : IdleLaw.Word} (a : Transmitted I ν) : IdleLaw.Word :=
  Finsupp.onFinset I (fun i => if hi : i ∈ I then (a ⟨i, hi⟩).val else 0) (by
    intro i hi
    by_contra hm
    exact hi (dite_eq_right hm))

@[simp] theorem transmittedWord_apply {I : Finset Bin} {ν : IdleLaw.Word}
    (a : Transmitted I ν) {i : Bin} (hi : i ∈ I) :
    transmittedWord a i = a ⟨i, hi⟩ := by
  simp [transmittedWord, hi]

theorem transmittedWord_le {I : Finset Bin} {ν : IdleLaw.Word} (a : Transmitted I ν) :
    transmittedWord a ≤ ν := by
  intro i
  by_cases hi : i ∈ I
  · rw [transmittedWord_apply a hi]
    exact Nat.le_of_lt_succ (a ⟨i, hi⟩).isLt
  · simp [transmittedWord, hi]

theorem transmittedWord_support {I : Finset Bin} {ν : IdleLaw.Word} (a : Transmitted I ν) :
    (transmittedWord a).support ⊆ I := Finsupp.support_onFinset_subset

theorem transmittedWord_injective {I : Finset Bin} {ν : IdleLaw.Word} :
    Function.Injective (transmittedWord (I := I) (ν := ν)) := by
  intro a b h
  funext i
  apply Fin.ext
  simpa only [transmittedWord_apply a i.property, transmittedWord_apply b i.property] using
    congrArg (fun w : IdleLaw.Word => w i.val) h

theorem emitted_transmittedWord (s : IdleLaw.Setting) (F : Barrier) (m : ℕ)
    {I : Finset Bin} {ν : IdleLaw.Word} (hν : part ν I) (a : Transmitted I ν) :
    emitted s F m ν (transmittedWord a) =
      ∏ i : I, let U := scattering F i.val.1 (mass s m * mass s i.val.2)
              splitCoefficient (U 1 0) (U 0 0) (ν i.val) (a i) := by
  classical
  rw [emitted, ite_eq_left (transmittedWord_le a)]
  unfold Finsupp.prod
  rw [Finset.prod_subset hν]
  · rw [← Finset.prod_attach]
    apply Finset.prod_congr rfl
    intro i _
    simp [splitCoefficient, transmittedWord_apply a i.property]
  · intro i _ hi
    have hz : ν i = 0 := Finsupp.notMem_support_iff.mp hi
    have ha : transmittedWord a i = 0 := Nat.eq_zero_of_le_zero (hz ▸ transmittedWord_le a i)
    simp [ha, hz]

/-- Each incident occupation retains unit squared weight across the entire
finite transmitted list, including the vacuum word. -/
theorem emitted_norm_sq_sum (s : IdleLaw.Setting) (F : Barrier) (m : ℕ)
    {I : Finset Bin} {ν : IdleLaw.Word} (hν : part ν I)
    (hpos : ∀ i ∈ I, 0 < mass s m * mass s i.2) :
    ∑ a : Transmitted I ν, ‖emitted s F m ν (transmittedWord a)‖ ^ 2 = 1 := by
  classical
  let U (i : I) : Matrix (Fin 2) (Fin 2) ℂ :=
    scattering F i.val.1 (mass s m * mass s i.val.2)
  let g (i : I) (a : Fin (ν i.val + 1)) :=
    splitCoefficient (U i 1 0) (U i 0 0) (ν i.val) a
  calc
    _ = ∑ a : Transmitted I ν, ∏ i : I, ‖g i (a i)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [emitted_transmittedWord s F m hν]
      change ‖∏ i : I, g i (a i)‖ ^ 2 = _
      rw [Complex.norm_prod, Finset.prod_pow]
    _ = 1 := by
      rw [← Fintype.prod_sum (fun i a => ‖g i a‖ ^ 2)]
      apply Finset.prod_eq_one
      intro i _
      exact sum_splitCoefficient _ _ _ (scattering_horizon_column F i.val.1 (hpos i i.property))

theorem index_add (ν α : IdleLaw.Word) : index (ν + α) = index ν + index α := by
  unfold index
  exact Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add ..)

theorem index_split {ν α : IdleLaw.Word} (ha : α ≤ ν) :
    index (ν - α) + index α = index ν := by
  rw [← index_add, tsub_add_cancel_of_le ha]

theorem residual_index_preserved {ν α : IdleLaw.Word} {m : ℕ}
    (ha : α ≤ ν) (hm : index ν ≤ m) :
    (m - index α) - index (ν - α) = m - index ν := by
  have hs := index_split ha
  omega

/-- Amplitudes on disjoint finite destination fibres define an isometry
on the entire input span. -/
def fibreIsometry {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (a : ∀ i, κ i → ℂ) (ha : ∀ i, ∑ j, ‖a i j‖ ^ 2 = 1) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ (Sigma κ) where
  toFun x := WithLp.toLp 2 fun ij => a ij.1 ij.2 * x ij.1
  map_add' x y := by
    ext ij
    change a ij.1 ij.2 * (x ij.1 + y ij.1) =
      a ij.1 ij.2 * x ij.1 + a ij.1 ij.2 * y ij.1
    exact mul_add ..
  map_smul' c x := by
    ext ij
    change a ij.1 ij.2 * (c * x ij.1) = c * (a ij.1 ij.2 * x ij.1)
    exact mul_left_comm ..
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
    change (∑ i, ∑ j, ‖a i j * x i‖ ^ 2) = ∑ i, ‖x i‖ ^ 2
    simp only [norm_mul, mul_pow, ← Finset.sum_mul, ha, one_mul]

/-- Microscopic vacuum-port isometry for all the supplied incident axes at
one level. The axes can contain residual multiplicities. -/
def finiteContact {ι : Type*} [Fintype ι] (s : IdleLaw.Setting) (F : Barrier) (m : ℕ)
    (I : Finset Bin) (ν : ι → IdleLaw.Word) (hν : ∀ i, part (ν i) I)
    (hpos : ∀ i ∈ I, 0 < mass s m * mass s i.2) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ (Σ i : ι, Transmitted I (ν i)) :=
  fibreIsometry (fun i a => emitted s F m (ν i) (transmittedWord a))
    (fun i => emitted_norm_sq_sum s F m (hν i) hpos)

/-- In the common reflection coordinates, different incident axes
including the residual index cannot collide at a destination. -/
theorem reflected_transmitted_injective {ι : Type*} {I : Finset Bin}
    {ν : ι → IdleLaw.Word} {k : ι → ℕ}
    (h : Function.Injective (fun i => (ν i, k i))) :
    Function.Injective (fun a : Σ i : ι, Transmitted I (ν i) =>
      (ν a.1 - transmittedWord a.2, transmittedWord a.2, k a.1)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  have hr : ν i - transmittedWord a = ν j - transmittedWord b := congrArg Prod.fst he
  have he' : transmittedWord a = transmittedWord b := congrArg (fun w => w.2.1) he
  have hk : k i = k j := congrArg (fun w => w.2.2) he
  have hv : ν i = ν j := by
    rw [← tsub_add_cancel_of_le (transmittedWord_le a),
      ← tsub_add_cancel_of_le (transmittedWord_le b), hr, he']
  have hij : i = j := h (Prod.ext hv hk)
  subst j
  rw [transmittedWord_injective he']

end QG.Scalar.Microscopic
