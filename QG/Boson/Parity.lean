import QG.Boson.Laws

/-! The two vacuum word symmetries of Volume I, in the original order. -/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace QG.Boson
open ScalarModel Recognition

variable {H : Hilbert} {h : ℝ} {S : Sectors H} {R : System Label H.E h}

def scalarLetter : Letter Label → Letter Label
  | .disp z => .disp (scalarLabel z)
  | .wait t => .wait t

def reverseLetter : Letter Label → Letter Label
  | .disp z => .disp (reverseLabel z)
  | .wait t => .wait (-t)

structure LetterSymmetries (S : Sectors H) (R : System Label H.E h) : Prop where
  vacuum : R.vacuum = S.vac
  sign : ∀ l v, S.sign (R.act l v) = R.act (scalarLetter l) (S.sign v)
  mate : ∀ l v, S.mate (R.act l v) = R.act (reverseLetter l) (S.mate v)

theorem Sectors.sign_sq (S : Sectors H) : Function.Involutive S.sign := by
  have he : S.sign.trans S.sign = LinearIsometryEquiv.refl ℂ H.E := by
    apply unitaryOnTotal S.total
    rintro ⟨f,hf⟩
    change S.sign (S.sign (S.expVec f)) = S.expVec f
    rw [S.onSign hf, S.onSign (sign_valid hf), sign_involutive]
  exact fun v => DFunLike.congr_fun he v

theorem Sectors.sign_commutes (S : Sectors H) : Function.Commute S.mate S.sign := by
  let V : H.E ≃ₛₗᵢ[starRingEnd ℂ] H.E := S.sign.trans S.mateEquiv
  have he : S.mateEquiv.trans V = S.sign := by
    apply unitaryOnTotal S.total
    rintro ⟨f,hf⟩
    change S.mate (S.sign (S.mate (S.expVec f))) = S.sign (S.expVec f)
    rw [S.onMate _ hf, S.onSign (mate_valid hf), S.onMate _ (sign_valid (mate_valid hf)),
      sign_mate, mate_involutive, S.onSign hf]
  intro v
  have hv := DFunLike.congr_fun he (S.mate v)
  change S.mate (S.sign (S.mate (S.mate v))) = S.sign (S.mate v) at hv
  rwa [S.mate_sq] at hv

namespace LetterSymmetries
variable (a : LetterSymmetries S R)
include a

theorem sign_column (w : Word Label) : S.sign (R.column w) = R.column (w.map scalarLetter) := by
  induction w with
  | nil => simp only [List.map_nil, System.column, a.vacuum, S.sign_vac]
  | cons l w ih => rw [List.map_cons, System.column, System.column, a.sign, ih]

theorem mate_column (w : Word Label) : S.mate (R.column w) = R.column (w.map reverseLetter) := by
  induction w with
  | nil => simp only [List.map_nil, System.column, a.vacuum, S.mate_vac]
  | cons l w ih => rw [List.map_cons, System.column, System.column, a.mate, ih]

theorem words (u v : Word Label) :
    ⟪R.column (u.map scalarLetter), R.column (v.map scalarLetter)⟫_ℂ =
      ⟪R.column u, R.column v⟫_ℂ ∧
    ⟪R.column (u.map reverseLetter), R.column (v.map reverseLetter)⟫_ℂ =
      conj ⟪R.column u, R.column v⟫_ℂ := by
  rw [← a.sign_column, ← a.sign_column, ← a.mate_column, ← a.mate_column]
  exact ⟨S.sign.inner_map_map _ _, S.anti _ _⟩

end LetterSymmetries

theorem parity (c : Constants) : LetterSymmetries completedSectors (continuum c).D.S where
  vacuum := rfl
  sign l v := by
    cases l with
    | disp z => exact (lateShear c).sign_W completedSectors whiteBasis z v
    | wait t =>
      change completedSectors.sign ((orbit c).V (-t,0) v) =
        (orbit c).V (-t,0) (completedSectors.sign v)
      rw [(orbit c).time, (orbit c).time]
      exact completedSectors.sign_free c.quantum t v
  mate l v := by
    cases l with
    | disp z => exact (lateShear c).mate_W completedSectors whiteBasis z v
    | wait t =>
      change completedSectors.mate ((orbit c).V (-t,0) v) =
        (orbit c).V (- -t,0) (completedSectors.mate v)
      rw [(orbit c).time, (orbit c).time]
      exact completedSectors.mate_free c.quantum t v

end QG.Boson
