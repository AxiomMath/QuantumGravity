import QG.Scalar.BlackHoles.Records.Release.OldRegisterSuffix

/-! Exact zero-offset formula on the measured components of the old register. -/

noncomputable section
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

/-- All finite parts inherit the charged comparison to the centered record,
including the mounted lattice suffix and the fixed join-only part. -/
theorem run_subcut_centered_error (V : Run Q r) (hc : V.charge ε) (S : Q.tape.Part) :
    ErrorLE (V.read.record.pull ∘ V.read.d.read S) (V.inverse.read 0 ∘ V.read.d.read S)
      (R ^ (-15/8 + ε)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hcenter, _⟩ := hc
  exact ErrorLE_post (V.read.d.split S).left hcenter

/-- The centered reading on an arbitrary subcut of admission is the
admitted-body Gram paired with the selected old guide coordinates.
This expression retains every digit label of the measured subcut. -/
theorem centeredOldSubcut_pairing (V : Run Q r) {S : Q.tape.Part}
    (hS : S ⊆ Q.tape.through 120) (v w : Letters.E)
    (T : Op (Register (CutString S))) (τ : Path Q.timing) :
    ⟪v, V.inverse.read 0 (V.read.d.read S
      (isometry (V.occupiedRead.coords.layout S).symm.toLinearIsometry T)) w⟫_ℂ =
      ∑ l : Fin Q.load.old, ∑ k : Fin Q.load.old,
        (∑ j : Fin (D d R Q.start), Q.load.coeff w k j 0 * conj (Q.load.coeff v l j 0)) *
          ⟪centralPrefixGuide V 120 τ l, (restriction hS).pull T (centralPrefixGuide V 120 τ k)⟫_ℂ := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hcoord (a : Q.tape.Part) (X : Op (Register (CutString a))) :
      V.read.d.read a (isometry (V.occupiedRead.coords.layout a).symm.toLinearIsometry X) =
        (canonicalMarginals Q.tape).read a X := by
    apply op_ext_ket
    intro u v
    rw [V.occupiedRead.coords.action, read_entry]
    rfl
  let X : Op (Register (CutString (Q.tape.through 120))) := (restriction hS).pull T
  refine Eq.trans ?_ (centralAtAdmission_pairing V hR v w X τ)
  rw [centralCutChannel_pull]
  change _ = ⟪v, V.inverse.read 0 (V.read.d.read _ (isometry
    (V.occupiedRead.coords.layout (Q.tape.through 120)).symm.toLinearIsometry X)) w⟫_ℂ
  rw [hcoord, hcoord]
  exact congrArg (fun A : Op Q.tape.H => ⟪v, V.inverse.read 0 A w⟫_ℂ) (read_restriction hS T)

/-- Agreement with the admitted Gram on the finite digit matrix units and
logical basis pairs implies exact agreement of the whole bounded pull.
The digit indices include every overflow label. -/
theorem centeredOldSubcut_eq_of_matrix_entries (V : Run Q r) {S : Q.tape.Part}
    (hS : S ⊆ Q.tape.through 120) (τ : Path Q.timing)
    (Ψ : Op (Register (CutString S)) →L[ℂ] Op Letters)
    (hentry : ∀ (a b : CutString S) (v w : Fin 3),
      ⟪ket v, Ψ (mu a b) (ket w)⟫_ℂ =
        ∑ l : Fin Q.load.old, ∑ k : Fin Q.load.old,
          (∑ j : Fin (D d R Q.start), Q.load.coeff (ket w) k j 0 * conj (Q.load.coeff (ket v) l j 0)) *
            ⟪centralPrefixGuide V 120 τ l,
              (restriction hS).pull (mu a b) (centralPrefixGuide V 120 τ k)⟫_ℂ) :
    ∀ T, Ψ T = V.inverse.read 0 (V.read.d.read S
      (isometry (V.occupiedRead.coords.layout S).symm.toLinearIsometry T)) := by
  let D := postChannel (process V.inverse.divide.left (V.inverse.transfer 0))
    (postChannel (V.read.d.split S).left
      (inclusionChannel (V.occupiedRead.coords.layout S).symm.toLinearIsometry))
  have hp (T : Op (Register (CutString S))) : D.pull T = V.inverse.read 0 (V.read.d.read S
      (isometry (V.occupiedRead.coords.layout S).symm.toLinearIsometry T)) := by
    simp only [D, postChannel_pull, inclusion_pull]
    rfl
  have he : Ψ = D.pull := by
    apply linear_pull_eq_of_digit_matrixUnits
    intro a b
    apply op_ext_ket
    intro v w
    rw [hp, hentry, centeredOldSubcut_pairing V hS _ _ _ τ]
  intro T
  rw [he, hp]

end QG.Scalar.Records
