import QG.Scalar.Laboratory.Controls.LabOpeningLocality
import QG.Canonical.PilotSettings

/-! Commutation of a canonical grazing cut with its untouched multiplicity. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Canonical
open QG.Scalar.Laboratory (labColumnTotal)
open private matrixEntry matrix_clear clear from QG.Scalar.Laboratory.Controls.LabOpeningLocality

set_option autoImplicit false

/-- A bounded operator commuting with every frame Weyl line commutes with
the number-cut linear quadrature on the full field Hilbert space. -/
theorem stationGrazingCommute {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] {T : OscFrame w ι} {P A : Op x.H} {K : ℝ}
    {u : ι → Bool → ℝ}
    (hP : ∀ a z, P (T.V a z) = if (∑ i, (a i : ℝ)) ≤ K then T.V a z else 0)
    (hA : PilotSettings.linearCut T u K P A) (B : Op x.H)
    (hc : ∀ i, (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.q i)))) ∧
      (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.p i))))) :
    Commute B A := by
  let E := (T.V 0).toContinuousLinearMap
  let C : Op T.rem := E.adjoint.comp (B.comp E)
  have hC (y z : T.rem.E) : ⟪y, C z⟫_ℂ = matrixEntry T B 0 0 y z := by
    change ⟪y, E.adjoint (B (E z))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hClear (a : ι → ℕ) : clear Finset.univ a = 0 := by
    funext i
    simp [clear]
  have hB (a : ι → ℕ) (z : T.rem.E) : B (T.V a z) = T.V a (C z) := by
    apply eqByTotal (labColumnTotal T.toColumns)
    rintro ⟨b, y⟩
    change matrixEntry T B b a y z = ⟪T.V b y, T.V a (C z)⟫_ℂ
    rw [matrix_clear T B Finset.univ (fun i _ => hc i), hClear, hClear]
    by_cases h : b = a
    · subst b
      rw [ite_eq_left (fun _ _ => rfl), (T.V a).inner_map_map, hC]
    · rw [ite_eq_right (fun he => h (funext fun i => he i (Finset.mem_univ _))),
        T.orthogonal b a h]
  have hCut : Commute B P := by
    apply onTotal (labColumnTotal T.toColumns)
    rintro ⟨a, z⟩
    change B (P (T.V a z)) = P (B (T.V a z))
    rw [hP a z, hB a z, hP a (C z)]
    split
    · exact hB a z
    · exact map_zero B
  have hLadder (a : ι → ℕ) (z : T.rem.E) :
      B (PilotSettings.ladder T u a z) = PilotSettings.ladder T u a (C z) := by
    simp only [PilotSettings.ladder, map_sum, map_add, map_sub, map_smul,
      ContinuousLinearMap.map_smul_of_tower, hB]
  apply onTotal (labColumnTotal T.toColumns)
  rintro ⟨a, z⟩
  change B (A (T.V a z)) = A (B (T.V a z))
  rw [hA a z, hB a z, hA a (C z)]
  split
  · have h := DFunLike.congr_fun hCut.eq (PilotSettings.ladder T u a z)
    change B (P (PilotSettings.ladder T u a z)) = P (B (PilotSettings.ladder T u a z)) at h
    rw [h, hLadder]
  · exact map_zero B

end QG.Scalar.Measurements.Stations
