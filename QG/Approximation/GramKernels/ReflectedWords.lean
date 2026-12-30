import QG.Approximation.GramKernels.WordReflections
import QG.Approximation.GramKernels.ProbeAction

/-! Intertwining both reflections on arbitrary successive domains by differentiating the matrix coefficients at each field. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson


theorem Snapshot.ReadyAt.scale {H : Hilbert} {x : H.E} {A : Snapshot H}
    (hx : A.ReadyAt x) (s : ℂ) :
    A.ReadyAt (s • x) ∧ ∀ u, A.act u (s • x) = s • A.act u x := by
  simpa only [Fintype.sum_unique] using
    Snapshot.ReadyAt.sum (v := fun _ : Unit => x) (fun _ => hx) (fun _ => s)

namespace Mirror

variable {ι : Type} {H : Hilbert} {h : ℝ} {D : Dynamics H h} {S : Sectors H}
    {L : LabelLists} {j : ℕ} {K : Set Label} {s t : ℂ} {x y : H.E}

variable (m : Mirror)

def onSpace (S : Sectors H) (x : H.E) : H.E :=
  if m.1 then S.sign (if m.2 then S.mate x else x)
  else if m.2 then S.mate x else x

theorem on_inner (S : Sectors H) (x y : H.E) :
    ⟪m.onSpace S x,m.onSpace S y⟫_ℂ = m.val ⟪x,y⟫_ℂ := by
  rcases m with ⟨_|_,_|_⟩ <;> simp [onSpace,val,S.anti]

theorem on_letter (ha : LetterSymmetries S D.S) (x : H.E) (z : Label) :
    m.onSpace S ((current D).W z x) = (current D).W (m.act z) (m.onSpace S x) := by
  rcases m with ⟨_|_,_|_⟩ <;>
    simp [onSpace,current,ha.sign,ha.mate,reverseLetter,scalarLetter,act]

theorem on_line (p : S.mate x = x) (q : S.sign x = s • x) :
    m.onSpace S x = m.parity s • x := by
  rcases m with ⟨_|_,_|_⟩ <;> simp [onSpace,parity,p,q]

theorem on_word {G : FormPair} (ha : LetterSymmetries S D.S)
    (law : WeylLaw (current D) G) (hy : (current D).ReadyAt y)
    (hm : (current D).ReadyAt (m.onSpace S y)) (w : List Pulse) (x : H.E) :
    ⟪m.onSpace S x,(current D).act w (m.onSpace S y)⟫_ℂ =
      m.weight w * m.val ⟪x,(current D).act (m.change w) y⟫_ℂ := by
  induction w generalizing x with
  | nil => simp [change,weight,m.on_inner]
  | cons e w ih =>
    have he (z : Label) :
        ⟪m.onSpace S x,(current D).W z ((current D).act w (m.onSpace S y))⟫_ℂ =
          m.weight w * m.val ⟪x,(current D).W (m.act z) ((current D).act (m.change w) y)⟫_ℂ := by
      have hc := ih ((current D).W (-(m.act z)) x)
      rwa [m.on_letter ha,m.neg,m.involutive _,law.undo,law.undo,neg_neg,neg_neg] at hc
    cases e with
    | move z =>
      change ⟪_,(current D).act (.move z :: w) _⟫_ℂ =
        m.weight w * m.val ⟪x,(current D).act (.move (m.act z) :: m.change w) y⟫_ℂ
      rw [Snapshot.act_move,Snapshot.act_move,he]
    | field z =>
      have hd := law.derivative (u := w) hm (m.onSpace S x) z
      have hv := (m.derivative (law.derivative (u := m.change w) hy x (m.act z))).const_mul
        (m.weight w)
      simp_rw [he,m.smul] at hd
      have h := hd.unique hv
      rw [map_mul,m.val_I] at h
      apply mul_left_cancel₀ Complex.I_ne_zero
      rw [h]
      change _ = Complex.I * (m.factor * m.weight w *
        m.val ⟪x,(current D).act (.field (m.act z) :: m.change w) y⟫_ℂ)
      ring

end Mirror
end QG.Approximation
