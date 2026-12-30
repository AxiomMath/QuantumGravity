import QG.Scalar.Laboratory.Communication.WorkingSpace.BlockLadders
import QG.Scalar.Laboratory.Communication.WorkingSpace.OccupationSeries
import QG.Canonical.SpareReset

/-! The matrix units of the joint occupation decomposition are products
of the transported units for the two blocks. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Recognition Canonical.InstalledSupply OccupationSeries
open QG.Scalar.Laboratory (labColumnTotal)
open private adjoint_on_column adjoint_off_column from QG.Canonical.SpareReset

private theorem matrixUnit_on_column {H : Hilbert} {ι : Type}
    (D : Columns H (ι → ℕ)) (a a' d : ι → ℕ) (u : D.rem.E) :
    matrixUnit D a a' (D.V d u) = if a' = d then D.V a u else 0 := by
  change D.V a ((D.V a').toContinuousLinearMap.adjoint (D.V d u)) = _
  by_cases hd : a' = d
  · subst d
    rw [adjoint_on_column, ite_eq_left rfl]
  · rw [adjoint_off_column _ hd, map_zero, ite_eq_right hd]

private theorem pull_matrixUnit_on_slice {H : Hilbert} {ι : Type}
    (D : Columns H (ι → ℕ)) (J : Unitary H H)
    {g : (ι → ℕ) → H.E} {u : D.rem.E} (h : ∀ a, J (g a) = D.V a u)
    (a a' d : ι → ℕ) :
    pullOp J (matrixUnit D a a') (g d) = if a' = d then g a else 0 := by
  change J.symm (matrixUnit D a a' (J (g d))) = _
  rw [h, matrixUnit_on_column]
  by_cases hd : a' = d
  · rw [ite_eq_left hd, ite_eq_left hd, ← h, J.symm_apply_apply]
  · rw [ite_eq_right hd, ite_eq_right hd, map_zero]

variable {c : Constants} {x : Realized c} {α β : Type} [Fintype α] [Fintype β]

/-- The specified joint matrix unit is the product of the two block matrix
units conjugated back by their respective gauges. -/
theorem block_matrixUnit (P : Columns x.H ((α ⊕ β) → ℕ))
    (D : Columns x.H (α → ℕ)) (F : Columns x.H (β → ℕ)) (J K : Unitary x.H x.H)
    {Q A : α → Spectrum x.H} {U B : β → Spectrum x.H}
    (hPJ : ∀ i, ladderAt P J (Q i) (A i) (.inl i))
    (hD : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (A i) i)
    (hPK : ∀ i, ladderAt P K (U i) (B i) (.inr i))
    (hF : ∀ i, ladderAt F (LinearIsometryEquiv.refl ℂ x.H.E) (U i) (B i) i)
    (a a' : α → ℕ) (b b' : β → ℕ) :
    matrixUnit P (Sum.elim a b) (Sum.elim a' b') =
      pullOp J (matrixUnit D a a') * pullOp K (matrixUnit F b b') := by
  apply onTotal (labColumnTotal P)
  rintro ⟨n, v⟩
  let a₀ := n ∘ Sum.inl
  let b₀ := n ∘ Sum.inr
  have hn : Sum.elim a₀ b₀ = n := by
    funext i
    cases i <;> rfl
  change matrixUnit P (Sum.elim a b) (Sum.elim a' b') (P.V n v) =
    pullOp J (matrixUnit D a a') (pullOp K (matrixUnit F b b') (P.V n v))
  rw [← hn, matrixUnit_on_column]
  obtain ⟨R, hR⟩ := blockLadders_right P F K hPK hF a₀
  have hRight := pull_matrixUnit_on_slice F K (h := fun d => hR d v) b b' b₀
  rw [hRight]
  have hIndex : Sum.elim a' b' = Sum.elim a₀ b₀ ↔ a' = a₀ ∧ b' = b₀ := by
    constructor
    · intro h
      exact ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩
    · rintro ⟨ha, hb⟩
      rw [ha, hb]
  by_cases hb : b' = b₀
  · rw [ite_eq_left hb]
    obtain ⟨S, hS⟩ := blockLadders_left P D J hPJ hD b
    have hLeft := pull_matrixUnit_on_slice D J (h := fun d => hS d v) a a' a₀
    rw [hLeft]
    by_cases ha : a' = a₀
    · rw [ite_eq_left ha, ite_eq_left (hIndex.mpr ⟨ha, hb⟩)]
    · rw [ite_eq_right ha, ite_eq_right (fun h => ha (hIndex.mp h).1)]
  · rw [ite_eq_right hb, map_zero, ite_eq_right (fun h => hb (hIndex.mp h).2)]

end QG.Scalar.Measurements.Laboratory
