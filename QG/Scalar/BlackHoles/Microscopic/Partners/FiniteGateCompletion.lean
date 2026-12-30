import QG.ScalarModel.BlackHoles.Visit
import Mathlib.LinearAlgebra.UnitaryGroup

/-! Extend each finite contact by the identity on unused coordinates,
then join the contacts over the exact grid charge. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical Matrix ComplexConjugate

namespace QG.Scalar.Microscopic

section Finite

variable {α ι : Type*} (E : ι ↪ α) (U : Matrix ι ι ℂ)

/-- Place the finite matrix on its labelled axes, fixing all others. -/
def extendContact (u v : α) : ℂ :=
  if hu : u ∈ Set.range E then
    if hv : v ∈ Set.range E then U hu.choose hv.choose else 0
  else if u = v then 1 else 0

theorem extendContact_active (i j : ι) : extendContact E U (E i) (E j) = U i j := by
  have hi : E i ∈ Set.range E := ⟨i, rfl⟩
  have hj : E j ∈ Set.range E := ⟨j, rfl⟩
  rw [extendContact, dite_eq_left hi, dite_eq_left hj, E.injective hi.choose_spec, E.injective hj.choose_spec]

theorem extendContact_outside_right {v : α} (hv : v ∉ Set.range E) (u : α) :
    extendContact E U u v = if u = v then 1 else 0 := by
  by_cases hu : u ∈ Set.range E
  · have hn : u ≠ v := fun e => hv (e ▸ hu)
    simp [extendContact, hu, hv, hn]
  · simp [extendContact, hu]

theorem extendContact_outside_left {u : α} (hu : u ∉ Set.range E) (v : α) :
    extendContact E U u v = if u = v then 1 else 0 := by simp [extendContact, hu]

theorem extendContact_symmetric (h : Uᵀ = U) (u v : α) :
    extendContact E U u v = extendContact E U v u := by
  by_cases hu : u ∈ Set.range E
  · by_cases hv : v ∈ Set.range E
    · obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      rw [extendContact_active, extendContact_active]
      exact (congrArg (fun A => A i j) h).symm
    · rw [extendContact_outside_right E U hv, extendContact_outside_left E U hv]
      simp only [eq_comm (a := v) (b := u)]
  · rw [extendContact_outside_left E U hu, extendContact_outside_right E U hu]
    simp only [eq_comm (a := v) (b := u)]

theorem extendContact_column_sum [Fintype ι] [DecidableEq ι]
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (u v : α) :
    HasSum (fun b => conj (extendContact E U b v) * extendContact E U b u)
      (if v = u then 1 else 0) := by
  by_cases hv : v ∈ Set.range E
  · by_cases hu : u ∈ Set.range E
    · obtain ⟨i, rfl⟩ := hv
      obtain ⟨j, rfl⟩ := hu
      have h := congrArg (fun A : Matrix ι ι ℂ => A i j) (Matrix.mem_unitaryGroup_iff'.mp hU)
      have hc : HasSum (fun k => conj (U k i) * U k j) (if i = j then 1 else 0) := by
        rw [← Matrix.one_apply]
        have hh : (∑ k, conj (U k i) * U k j) = (1 : Matrix ι ι ℂ) i j := h
        rw [← hh]
        exact hasSum_fintype _
      apply (E.injective.hasSum_iff (fun b hb => ?_)).mp
      · have he : (fun b => conj (extendContact E U b (E i)) * extendContact E U b (E j)) ∘ E =
            (fun k => conj (U k i) * U k j) := by
          funext k
          simp only [Function.comp_apply, extendContact_active]
        rw [he, E.injective.eq_iff]
        by_cases hij : i = j <;> simpa [hij] using hc
      · have he : b ≠ E i := fun he => hb ⟨i, he.symm⟩
        simp [extendContact_outside_left E U hb, he]
    · have hne : v ≠ u := fun he => hu (he ▸ hv)
      rw [ite_eq_right hne]
      refine hasSum_zero.congr_fun fun b => ?_
      by_cases h : b = u
      · subst b
        simp [extendContact_outside_left E U hu, hne.symm]
      · simp [extendContact_outside_right E U hu, h]
  · have he : conj (extendContact E U v v) * extendContact E U v u = (if v = u then 1 else 0) := by
      simp [extendContact_outside_left E U hv]
    rw [← he]
    apply hasSum_single v
    intro b hb
    simp [extendContact_outside_right E U hv, hb]

end Finite

variable {s : IdleLaw.Setting} (d : Mesh s)

/-- A family of finite unitary blocks at each exact contact charge. The
axes may vary with the level. Their labels are the canonical addresses. -/
structure GateBlocks where
  Index : ℕ → Type
  finite : ∀ m, Fintype (Index m)
  label : ∀ m, Index m ↪ Address
  validLabel : ∀ m i, IdleLaw.acceptable d m (label m i)
  gate : ∀ m, Matrix (Index m) (Index m) ℂ
  unitary : ∀ m, let _ := finite m; gate m ∈ Matrix.unitaryGroup (Index m) ℂ
  symmetric : ∀ m, (gate m)ᵀ = gate m

namespace GateBlocks

variable {d} (g : GateBlocks d)

private def charge (a : Address) : ℕ := a.1 + index a.2.2

def C (u v : Address) : ℂ :=
  if charge u = charge v then extendContact (g.label (charge v)) (g.gate (charge v)) u v else 0

theorem C_at_charge {m : ℕ} {u v : Address} (hu : IdleLaw.acceptable d m u) (hv : IdleLaw.acceptable d m v) :
    g.C u v = extendContact (g.label m) (g.gate m) u v := by
  unfold C
  rw [show charge u = m from hu.1, show charge v = m from hv.1, ite_eq_left rfl]

theorem C_symmetric (u v : Address) : g.C u v = g.C v u := by
  by_cases h : charge u = charge v
  · rw [C, C, ite_eq_left h, ite_eq_left h.symm, h]
    exact extendContact_symmetric _ _ (g.symmetric _) _ _
  · simp [C, h, Ne.symm h]

theorem C_charge {m : ℕ} {v : Address} (hv : IdleLaw.acceptable d m v) {u : Address}
    (h : g.C u v ≠ 0) : IdleLaw.acceptable d m u := by
  by_contra hn
  have hout : u ∉ Set.range (g.label m) := by
    rintro ⟨i, rfl⟩
    exact hn (g.validLabel m i)
  have hne : u ≠ v := fun e => hn (e.symm ▸ hv)
  apply h
  unfold C
  split
  · rw [show charge v = m from hv.1, extendContact_outside_left _ _ hout, ite_eq_right hne]
  · rfl

theorem C_columns {m : ℕ} {u v : Address} (hu : IdleLaw.acceptable d m u) (hv : IdleLaw.acceptable d m v) :
    HasSum (fun b => conj (g.C b v) * g.C b u) (if v = u then 1 else 0) := by
  let _ := g.finite m
  have h := extendContact_column_sum (g.label m) (g.gate m) (g.unitary m) u v
  suffices hh : ∀ b, conj (g.C b v) * g.C b u =
      conj (extendContact (g.label m) (g.gate m) b v) * extendContact (g.label m) (g.gate m) b u by
    have h₁ := h.congr_fun hh
    by_cases he : v = u <;> simpa [he] using h₁
  intro b
  by_cases hb : IdleLaw.acceptable d m b
  · rw [C_at_charge g hb hu, C_at_charge g hb hv]
  · have hne : b ≠ v := fun he => hb (he.symm ▸ hv)
    have hout : b ∉ Set.range (g.label m) := by
      rintro ⟨i, rfl⟩
      exact hb (g.validLabel m i)
    have hzero : g.C b v = 0 := not_not.mp fun h => hb (C_charge g hv h)
    rw [hzero, map_zero, zero_mul, extendContact_outside_left _ _ hout, ite_eq_right hne, map_zero, zero_mul]

end GateBlocks

end QG.Scalar.Microscopic
