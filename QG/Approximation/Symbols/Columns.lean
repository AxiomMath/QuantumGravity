import QG.Approximation.Symbols.Residual
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Ordered coordinates on an arbitrary finite pair of lists. The Fourier tests are made before normalization. The two slots of a field use the same underlying column. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry

inductive Slot (g s : ℕ) where
  | ricci (i : Fin g)
  | curvature (i : Fin g)
  | gradient (j : Fin s)
  | velocity (j : Fin s)
  deriving DecidableEq, Fintype

abbrev Columns (g s : ℕ) := (Fin g → TT) × (Fin s → Test)
abbrev Box (a b : ℕ) := Shape a × Shape b
abbrev Grid (n g s : ℕ) := Fin n → Slot g s
abbrev Table (n g s a b : ℕ) := Grid n g s → C(Box a b,ℝ)

variable {g s n a b : ℕ}

namespace Slot

def field : Slot g s → SourceTensor
  | .ricci _ => .ricci
  | .curvature _ => .curvature
  | .gradient _ => .gradient
  | .velocity _ => .velocity

def coord : Slot g s → Variable (g+s)
  | .ricci i => .inl (Fin.castAdd s i)
  | .curvature i => .inr (Fin.castAdd s i)
  | .gradient j => .inl (Fin.natAdd g j)
  | .velocity j => .inr (Fin.natAdd g j)

def decode : Variable (g+s) → Slot g s
  | .inl i => Fin.addCases ricci gradient i
  | .inr i => Fin.addCases curvature velocity i

def coordinates (g s : ℕ) : Slot g s ≃ Variable (g+s) where
  toFun := coord
  invFun := decode
  left_inv i := by cases i <;> simp [decode,coord]
  right_inv i := by
    cases i with
    | inl i | inr i => cases i using Fin.addCases <;> simp [decode,coord]

def source (p : Columns g s) : Slot g s → Label
  | .ricci i => (tensorSlot (p.1 i),0)
  | .curvature i => (0,tensorSlot (p.1 i))
  | .gradient j => (scalarSlot (p.2 j),0)
  | .velocity j => (0,scalarSlot (p.2 j))

def read (D : Direction) (p : Columns g s) (θ : Box a b) (i : Slot g s) : Label :=
  let f := D.action.change (boxParameters θ)
  (f (i.source p).1,f (i.source p).2)

theorem source_continuous (i : Slot g s) : Continuous fun p : Columns g s => i.source p := by
  cases i with
  | ricci k => exact (tensor_slot_continuous.comp ((continuous_apply k).comp continuous_fst)).prodMk continuous_const
  | curvature k => exact continuous_const.prodMk (tensor_slot_continuous.comp ((continuous_apply k).comp continuous_fst))
  | gradient k => exact (scalar_slot_continuous.comp ((continuous_apply k).comp continuous_snd)).prodMk continuous_const
  | velocity k => exact continuous_const.prodMk (scalar_slot_continuous.comp ((continuous_apply k).comp continuous_snd))

theorem change_continuous (D : Direction) (a b : ℕ) :
    Continuous fun x : Box a b × Slice => D.action.change (boxParameters x.1) x.2 := by
  have hg := D.forward_spec.continuous_tensor D.backward_spec (continuous_encode a)
  have hs := D.forward_spec.continuous_test D.backward_spec (continuous_encode b)
  have hg' : Continuous (fun x : Box a b × Slice => (x.1.1,x.2.1)) :=
    continuous_fst.fst.prodMk continuous_snd.fst
  have hs' : Continuous (fun x : Box a b × Slice => (x.1.2,x.2.2)) :=
    continuous_fst.snd.prodMk continuous_snd.snd
  have ht := (hg.comp hg').prodMk (hs.comp hs')
  exact ht

theorem read_continuous (D : Direction) (i : Slot g s) :
    Continuous fun x : Columns g s × Box a b => read D x.1 x.2 i := by
  have hu : Continuous (fun x : Columns g s × Box a b => (x.2,(i.source x.1).1)) :=
    continuous_snd.prodMk (i.source_continuous.fst.comp continuous_fst)
  have hv : Continuous (fun x : Columns g s × Box a b => (x.2,(i.source x.1).2)) :=
    continuous_snd.prodMk (i.source_continuous.snd.comp continuous_fst)
  have h := change_continuous D a b
  have ht := (h.comp hu).prodMk (h.comp hv)
  exact ht

end Slot

def ordering (z : Grid n g s) (F : Pattern n) := ∀ i, F.field i = (z i).field

def positions (D : Direction) (p : Columns g s) (θ : Box a b) (z : Grid n g s) :=
  fun i => Slot.read D p θ (z i)

def entry (D : Direction) (c : Constants) (h : 2 ≤ n) (ν : Contraction n) (z : Grid n g s) :
    C(Columns g s × Box a b,ℝ) :=
  ⟨fun x => flatIntegral c ν h (positions D x.1 x.2 z),
    (flatIntegral c ν h).cont.comp (continuous_pi fun i => (z i).read_continuous D)⟩

def leadingTable (D : Direction) (c : Constants) (h : 2 ≤ n) (a b : ℕ)
    (p : Columns g s) (ν : Contraction n) : Table n g s a b :=
  fun z => (entry D c h ν z).curry p

theorem leading_continuous (D : Direction) (c : Constants) (h : 2 ≤ n)
    (a b : ℕ) (ν : Contraction n) :
    Continuous fun p : Columns g s => leadingTable D c h a b p ν :=
  continuous_pi fun _ => (entry ..).curry.continuous

def sectionColumns {m : Modes} (g s : ℕ) (p : Variations m) : Columns g s :=
  (fun i => p.1.val i,fun i => p.2.val i)

theorem section_continuous (m : Modes) (g s : ℕ) :
    Continuous (sectionColumns (m := m) g s) :=
  (continuous_pi fun i => (continuous_apply i.val).comp
    (continuous_subtype_val.comp continuous_fst)).prodMk
    (continuous_pi fun i => (continuous_apply i.val).comp
      (continuous_subtype_val.comp continuous_snd))

theorem table_second_countable (n g s a b : ℕ) :
    SecondCountableTopology (Table n g s a b) := by
  unfold Table Box
  infer_instance

end QG.Approximation
