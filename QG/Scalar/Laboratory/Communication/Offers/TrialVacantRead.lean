import QG.Scalar.Laboratory.Controls.LabTerminalCoherent
import QG.Scalar.Laboratory.Controls.LabOpeningGauge

/-! Extend the terminal matrix entries from vacant occupations to the
complete subspace selected by the ordinary occupation check. -/

noncomputable section

open ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Witness Recognition

variable {β γ : Type} [Fintype β] {H : Hilbert}

/-- A vacant-column read identity holds on every pair of vectors fixed by
the ordinary occupation check. -/
theorem trialVacant_read (D : Columns H γ) (vacant : Set γ) (P : Op H)
    (hP : ∀ a u, P (D.V a u) = if a ∈ vacant then D.V a u else 0)
    (T : β → Iso H H) (read : Channel H (Register Report))
    (ideal : Pull (Register β) (Register Report))
    (hRead : ∀ i j a b, a ∈ vacant → b ∈ vacant → ∀ u v B,
      ⟪T i (D.V a u), read.pull B (T j (D.V b v))⟫_ℂ =
        ⟪ket i, ideal B (ket j)⟫_ℂ * ⟪D.V a u, D.V b v⟫_ℂ)
    (i j : β) (u v : H.E) (hu : P u = u) (hv : P v = v) (B : Op (Register Report)) :
    ⟪T i u, read.pull B (T j v)⟫_ℂ = ⟪ket i, ideal B (ket j)⟫_ℂ * ⟪u,v⟫_ℂ := by
  let L := (T i).toContinuousLinearMap.comp P
  let R := (T j).toContinuousLinearMap.comp P
  let k := ⟪ket i, ideal B (ket j)⟫_ℂ
  have hOp : L.adjoint.comp ((read.pull B).comp R) = k • P.adjoint.comp P := by
    apply onTotal (QG.Scalar.Laboratory.labColumnTotal D)
    rintro ⟨b, v'⟩
    apply eqByTotal (QG.Scalar.Laboratory.labColumnTotal D)
    rintro ⟨a, u'⟩
    change ⟪D.V a u', (L.adjoint.comp ((read.pull B).comp R)) (D.V b v')⟫_ℂ =
      ⟪D.V a u', (k • P.adjoint.comp P) (D.V b v')⟫_ℂ
    simp only [comp_apply, adjoint_inner_right, smul_apply, inner_smul_right, L, R]
    rw [hP a u', hP b v']
    change ⟪T i _, read.pull B (T j _)⟫_ℂ = _
    split_ifs with ha hb
    · exact hRead i j a b ha hb u' v' B
    · simp
    · simp
    · simp
  have h := congrArg (fun Q : Op H => ⟪u, Q v⟫_ℂ) hOp
  simp only [comp_apply, adjoint_inner_right, smul_apply, inner_smul_right, L, R, k, hu, hv] at h
  exact h

end QG.Scalar.Measurements.Laboratory
