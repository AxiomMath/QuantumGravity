import QG.Approximation.GramKernels.FlagInteraction
import QG.Approximation.GramKernels.FoldedWords

/-! The two commuting reflections act on labels, scalar coefficients and the word signs from infinitesimal generators. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson

abbrev Mirror := Bool × Bool

namespace Mirror

variable {ι : Type} {H : Hilbert} {h : ℝ} {D : Dynamics H h} {S : Sectors H}
    {L : LabelLists} {j : ℕ} {K : Set Label} {s t : ℂ} {x y : H.E}

variable (m : Mirror)

def act (z : Label) : Label :=
  if m.1 then scalarLabel (if m.2 then reverseLabel z else z)
  else if m.2 then reverseLabel z else z

def val : ℂ →+* ℂ := if m.2 then starRingEnd ℂ else RingHom.id ℂ

def parity (s : ℂ) := if m.1 then s else 1

def factor : ℂ := if m.2 then -1 else 1

def weight (m : Mirror) : List Pulse → ℂ
  | [] => 1
  | .move _ :: w => weight m w
  | .field _ :: w => m.factor * weight m w

def change (w : List Pulse) := w.map (Pulse.relabel m.act)

theorem involutive : Function.Involutive m.act := by
  rintro z
  rcases m with ⟨_|_,_|_⟩ <;> simp [act,reverseLabel,scalarLabel]

theorem add (z w : Label) : m.act (z+w) = m.act z + m.act w := by
  rcases m with ⟨_|_,_|_⟩ <;> simp [act,reverseLabel,scalarLabel,add_comm]

theorem smul (a : ℝ) (z : Label) : m.act (a • z) = a • m.act z := by
  rcases m with ⟨_|_,_|_⟩ <;> simp [act,reverseLabel,scalarLabel]

theorem neg (z : Label) : m.act (-z) = -m.act z := by
  rcases m with ⟨_|_,_|_⟩ <;> simp [act,reverseLabel,scalarLabel]

theorem fold (u v : List Pulse) :
    m.change (foldPair u v) = foldPair (m.change u) (m.change v) := by
  have hc : Pulse.relabel m.act ∘ Pulse.dual = Pulse.dual ∘ Pulse.relabel m.act := by
    funext e
    cases e <;> simp [Function.comp,Pulse.relabel,Pulse.dual,m.neg]
  simp only [change,foldPair,List.map_append,List.map_reverse,List.map_map,hc]

theorem test (hm : Mirrors L) {w} (hw : L.tested j w) : L.tested j (m.change w) := by
  obtain ⟨n,hn,hw⟩ := hw
  refine ⟨n,hn,hw.change ?_⟩
  intro z hz
  rcases m with ⟨_|_,_|_⟩
  · exact hz
  · exact (hm n j z hz).2
  · exact (hm n j z hz).1
  exact (hm n j _ (hm n j z hz).2).1

theorem val_I : m.val Complex.I = m.factor * Complex.I := by
  cases hm : m.2 <;> simp [val,factor,hm]

theorem val_exp (z : ℂ) : m.val (Complex.exp z) = Complex.exp (m.val z) := by
  cases hm : m.2 <;> simp [val,hm,Complex.exp_conj]

theorem val_real (a : ℝ) : m.val (a : ℂ) = a := by cases hm : m.2 <;> simp [val,hm]

theorem val_conj (z : ℂ) : m.val (conj z) = conj (m.val z) := by
  cases hm : m.2 <;> simp [val,hm]

theorem val_norm (z : ℂ) : ‖m.val z‖ = ‖z‖ := by cases hm : m.2 <;> simp [val,hm]

theorem weight_norm (u : List Pulse) : ‖m.weight u‖ = 1 := by
  induction u with
  | nil => simp [weight]
  | cons a u ih =>
    cases a <;> cases he : m.2 <;> simp [weight,ih,factor,he]

theorem derivative {f : ℝ → ℂ} {a : ℂ} (hf : HasDerivAt f a 0) :
    HasDerivAt (fun t => m.val (f t)) (m.val a) 0 := by
  cases he : m.2
  · simpa [val,he] using hf
  simp only [val,he,ite_true,starRingEnd_apply]
  exact hf.star

end Mirror
end QG.Approximation
