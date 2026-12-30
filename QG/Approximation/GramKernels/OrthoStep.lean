import QG.Approximation.GramKernels.SignedBands

/-! A single Gram–Schmidt step on the entire list, normalizing the pivot and removing its component from all other columns. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {H : Hilbert} {k j : ℕ} {x : H.E} {f : Fin k → H.E}

def unitLine (x : H.E) : H.E := (‖x‖:ℂ)⁻¹ • x

def pivotAt (f : Fin k → H.E) (i t : Fin k) : H.E :=
  if i = t then unitLine (f i)
  else f t - ⟪unitLine (f i),f t⟫_ℂ • unitLine (f i)

def Settled (j : ℕ) (f : Fin k → H.E) :=
  ∀ i : Fin k, i.val < j → ∀ t, ⟪f i,f t⟫_ℂ = if i = t then 1 else 0

theorem unitLine_self (hx : 0 < ‖x‖) : ⟪unitLine x,unitLine x⟫_ℂ = 1 := by
  have hu : ‖unitLine x‖ = 1 := by
    rw [unitLine,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hx.ne']
  rw [inner_self_eq_norm_sq_to_K,hu,RCLike.ofReal_one,one_pow]

theorem pivot_self (i : Fin k) (hx : 0 < ‖f i‖) (t) :
    ⟪pivotAt f i i,pivotAt f i t⟫_ℂ = if i = t then 1 else 0 := by
  rw [pivotAt,ite_eq_left rfl,pivotAt]
  split
  · exact unitLine_self hx
  rw [inner_sub_right,inner_smul_right,unitLine_self hx,mul_one,sub_self]

theorem pivot_earlier (hs : Settled j f) (hj : j < k) (i : Fin k) (hi : i.val < j) (t) :
    ⟪pivotAt f ⟨j,hj⟩ i,pivotAt f ⟨j,hj⟩ t⟫_ℂ = if i = t then 1 else 0 := by
  let a : Fin k := ⟨j,hj⟩
  have hn : i ≠ a := ne_of_lt hi
  have he : ⟪f i,unitLine (f a)⟫_ℂ = 0 := by
    rw [unitLine,inner_smul_right,hs i hi,ite_eq_right hn,mul_zero]
  have hp : pivotAt f a i = f i := by
    rw [pivotAt,ite_eq_right (Ne.symm hn),← inner_conj_symm,he,map_zero,zero_smul,sub_zero]
  change ⟪pivotAt f a i,pivotAt f a t⟫_ℂ = _
  rw [hp,pivotAt]
  split
  · subst t
    rw [he,ite_eq_right hn]
  rw [inner_sub_right,inner_smul_right,he,mul_zero,sub_zero,hs i hi]

theorem Settled.next (hs : Settled j f) (hj : j < k) (hx : 0 < ‖f ⟨j,hj⟩‖) :
    Settled (j+1) (pivotAt f ⟨j,hj⟩) := by
  intro i hi t
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
  · exact pivot_earlier hs hj i h t
  have he : i = ⟨j,hj⟩ := Fin.ext h
  rw [he]
  exact pivot_self _ hx t

theorem Settled.complete (hs : Settled k f) : Orthonormal ℂ f :=
  orthonormal_iff_ite.mpr fun i => hs i i.isLt

end QG.Approximation
