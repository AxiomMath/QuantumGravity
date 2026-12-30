import QG.Approximation.GramKernels.WordReflections
import QG.Approximation.GramKernels.ExpansionScores

/-! Scalar mixed derivatives under momentum reversal. Each differentiated factor contributes its own sign. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson


namespace Mirror

variable {ι : Type} {H : Hilbert} {h : ℝ} {D : Dynamics H h} {S : Sectors H}
    {L : LabelLists} {j : ℕ} {K : Set Label} {s t : ℂ} {x y : H.E}

variable (m : Mirror)

def scores (u : Scores ι) : Scores ι := (fun i => m.val (u.1 i),fun i j => m.val (u.2 i j))

theorem turn (u : Scores ι) (i) (r : ℝ) :
    Script.turn (m.scores u) i r = m.scores (Script.turn u i r) := by
  simp [scores,Script.turn,m.val_real,map_ofNat]

theorem scale (u : Scores ι) (i) (r : ℝ) :
    Script.scale (m.scores u) i r = m.val (Script.scale u i r) := by
  simp [scores,Script.scale,m.val_exp,m.val_real]

theorem factor_sq : m.factor * m.factor = 1 := by
  unfold factor
  split <;> simp

theorem scalar_test [Fintype ι] (w : Script ι) (z : ι → Label) (u : Scores ι) :
    Script.test w (m.scores u) = m.weight (Script.play w z) * m.val (Script.test w u) := by
  induction w generalizing u with
  | nil => simp [Script.play,weight,Script.test]
  | cons e w ih =>
    obtain ⟨d,i⟩ := e
    have he (r : ℝ) : Script.insert i (Script.test w) (m.scores u) r =
        m.weight (Script.play w z) * m.val (Script.insert i (Script.test w) u r) := by
      rw [Script.insert,m.turn,ih,m.scale,Script.insert,map_mul]
      ring
    cases d
    · rw [Script.test,Script.test,he]
      rfl
    have hd := Script.hasDeriv w (m.scores u) i
    have hv := (m.derivative (Script.hasDeriv w u i)).const_mul (m.weight (Script.play w z))
    simp_rw [← he] at hv
    change Script.test _ _ = m.factor * m.weight (Script.play w z) * _
    rw [Script.test,Script.test,hd.unique hv,map_mul,map_neg,m.val_I]
    calc
      _ = m.factor * m.factor * (-Complex.I *
          (m.weight (Script.play w z) * m.val (deriv (Script.insert i (Script.test w) u) 0))) := by
        rw [m.factor_sq,one_mul]
      _ = _ := by ring

theorem scalar_form (a b : Label) :
    fullForm h (scalarLabel a) (scalarLabel b) = fullForm h a b := by
  simp [fullForm_eq,sigma,scalarLabel,flat]

theorem reversed_form (a b : Label) :
    fullForm h (reverseLabel a) (reverseLabel b) = conj (fullForm h a b) := by
  simp only [fullForm_eq,sigma,reverseLabel,flat_eq_inner,map_neg,inner_neg_left,inner_neg_right]
  simp
  left
  ring

theorem form (a b : Label) : fullForm h (m.act a) (m.act b) = m.val (fullForm h a b) := by
  rcases m with ⟨_|_,_|_⟩ <;> simp [act,val,scalar_form,reversed_form]

theorem overlap (a b : Label) :
    shared (fullForm h) (m.act a) (m.act b) = m.val (shared (fullForm h) a b) := by
  simp [shared,m.val_exp,m.form,map_ofNat]

theorem pair_scores (z : ι → Label) (a b : Label) :
    readings (fullForm h) z (m.act a) (m.act b) =
      m.scores (readings (fullForm h) (m.act ∘ z) a b) := by
  simp only [readings,scores,Function.comp_apply,map_mul,map_ofNat,map_sub,← m.form,m.involutive _]

end Mirror
end QG.Approximation
