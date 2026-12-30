import QG.Approximation.GramKernels.WeylPair
import QG.Approximation.FiniteNets.LetterPrice

/-! Adjoint scripts fold the Gram matrix into one expectation value on successive domains. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
namespace QG.Approximation
open ScalarModel QG.Spectral

variable {ι : Type} {H : Hilbert} {A : Snapshot H} {G : FormPair}
    {x y : H.E} {z : ι → Label} {a b : Label}

def Pulse.dual : Pulse → Pulse
  | .field z => .field z
  | .move z => .move (-z)

def foldPair (u v : List Pulse) := u.reverse.map Pulse.dual ++ v

theorem fold_length (u v : List Pulse) : (foldPair u v).length = u.length + v.length := by
  simp [foldPair]

theorem fold_sub {w u v : List Pulse} (h : w.Sublist (foldPair u v)) :
    ∃ a b, a.Sublist u ∧ b.Sublist v ∧ w = foldPair a b := by
  obtain ⟨p,b,he,hp,hb⟩ := List.sublist_append_iff.mp h
  obtain ⟨q,hq,rfl⟩ := List.sublist_map_iff.mp hp
  exact ⟨q.reverse,b,List.sublist_reverse_iff.mp hq,hb,
    by simp [foldPair,he]⟩

theorem WeylLaw.fold (law : WeylLaw A G) (hx : A.ReadyAt x) (hy : A.ReadyAt y)
    (u v : List Pulse) :
    ⟪A.act u x,A.act v y⟫_ℂ = ⟪x,A.act (foldPair u v) y⟫_ℂ := by
  induction u generalizing v with
  | nil => rfl
  | cons e u ih =>
    rw [show foldPair (e::u) v = foldPair u (e.dual::v) by simp [foldPair],← ih]
    cases e with
    | move z =>
      rw [Snapshot.act_move,Pulse.dual,Snapshot.act_move,law.undo]
    | field z => exact symmetricPair (law.symm z) (hx (.field z) u) (hy (.field z) v)

def Pulse.diff : Pulse → Bool
  | .move _ => false
  | .field _ => true

def asScript (w : List Pulse) : Script (Fin w.length) :=
  List.ofFn fun i => ((w.get i).diff,i)

def inputs (w : List Pulse) (i : Fin w.length) := (w.get i).label

theorem asScript_length (w : List Pulse) : (asScript w).length = w.length := List.length_ofFn

theorem script_play (w : List Pulse) :
    (asScript w).play (inputs w) = w := by
  rw [asScript,Script.play,List.map_ofFn]
  refine Eq.trans (congrArg _ (funext ?_)) (List.ofFn_get w)
  intro i
  change Script.pulse (inputs w) ((w.get i).diff,i) = w.get i
  cases h : w.get i <;> simp only [Script.pulse,Pulse.diff,inputs,h,Pulse.label]

theorem script_sub {w : List Pulse} {s : Script (Fin w.length)} (hs : s.Sublist (asScript w)) :
    (s.play (inputs w)).Sublist w := by
  have he := hs.map (Script.pulse (inputs w))
  change (s.play (inputs w)).Sublist ((asScript w).play (inputs w)) at he
  rwa [script_play] at he

end QG.Approximation
