import QG.ScalarModel.WordFit
import QG.Cutoffs.Flight

/-! Mixed words with a slot for the constant direction of each parameter. The slot adds no
operator to the model. It is just the ordinary Stone generator at the direction label. All
words are evaluated from right to left. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Cutoffs
open ScalarModel

abbrev Sample (n : ℕ) := Params n × (Fin n → ℝ)

inductive Mark (n : ℕ) where
  | energy
  | heat (i : Fin n)
  | disp (i : Fin n)
  | gen (i : Fin n)
  | dir (i : Fin n)

abbrev Mixed (n : ℕ) := List (Mark n)
abbrev Values (H : Hilbert) := ∀ n, Mixed n → Sample n → H.E

variable {H : Hilbert} {hbar : ℝ} {n : ℕ}

def labelAt (z : Sample n) (i : Fin n) : Label := (z.1 i).1 + z.2 i • (z.1 i).2.1

def action (D : Dynamics H hbar) (z : Sample n) : Mark n → PartialOp H
  | .energy => D.energy.operator
  | .heat i => everywhere (flight D (z.1 i).2.2 (z.2 i))
  | .disp i => everywhere (D.S.act (.disp (labelAt z i))).toLinearIsometry.toContinuousLinearMap
  | .gen i => (D.field (labelAt z i)).operator
  | .dir i => (D.field (z.1 i).2.1).operator

def mark : Fin n × Insertion → Mark n
  | (_, .energy) => .energy
  | (i, .heat) => .heat i
  | (i, .displacement) => .disp i
  | (i, .generator) => .gen i

theorem markAction (D : Dynamics H hbar) (z : Sample n) (e : Fin n × Insertion) :
    action D z (mark e) = insertOp D z.1 z.2 e := by
  rcases e with ⟨i,k⟩
  cases k <;> rfl

def along (z : Sample n) (i : Fin n) (s : ℝ) : Sample n :=
  (z.1, z.2 + Pi.single i s)

theorem alongContinuous (z : Sample n) (i : Fin n) : Continuous (along z i) := by
  refine continuous_const.prodMk (continuous_const.add (continuous_pi fun j => ?_))
  by_cases h : j = i <;> simp [h] <;> fun_prop

@[simp] theorem alongZero (z : Sample n) (i : Fin n) : along z i 0 = z := by simp [along]

theorem alongAdd (z : Sample n) (i : Fin n) (s t : ℝ) :
    along (along z i s) i t = along z i (s + t) := by simp [along, Pi.single_add, add_assoc]

theorem alongLabel (z : Sample n) (i : Fin n) (t : ℝ) :
    labelAt (along z i t) i = labelAt z i + t • (z.1 i).2.1 := by
  simp [labelAt, along, add_smul, add_assoc]

theorem alongOther (z : Sample n) {i j : Fin n} (h : j ≠ i) (t : ℝ) :
    labelAt (along z i t) j = labelAt z j := by simp [labelAt, along, h]

/-- Only the undifferentiated columns are input. Continuity is local to
each compact family, including compact subintervals of parameter lines.
The default input is the oriented vacuum. An explicit input allows the
same successive graphs on the range of a fixed smoothing operator. -/
structure Runs (D : Dynamics H hbar) (X : Values H) (input : H.E := D.S.vacuum) : Prop where
  start : ∀ n (z : Sample n), X n [] z = input
  step : ∀ n (m : Mark n) w z, Graph (action D z m) (X n w z) (X n (m :: w) z)
  regular : ∀ n w K, IsCompact K → ContinuousOn (X n w) K

variable {D : Dynamics H hbar} {X : Values H} {input : H.E}

theorem Runs.evaluates (h : Runs D X input) (w : Mixed n) (z : Sample n) :
    Targets.Evaluates (w.map (action D z)) input (X n w z) := by
  induction w with
  | nil => exact (h.start _ z).symm
  | cons m w ih =>
    obtain ⟨hm, he⟩ := h.step n m w z
    rw [List.map_cons, Targets.Evaluates]
    exact ⟨⟨_,hm⟩, ih, he⟩

theorem Runs.column (h : Runs D X) (w : Pattern n) (z : Sample n) :
    ColumnAt D w z.1 [] z.2 (X n (w.map mark) z) := by
  have ha := h.evaluates (w.map mark) z
  rw [List.map_map, show action D z ∘ mark = insertOp D z.1 z.2 from funext (markAction D z)] at ha
  exact ha

abbrev Terms (n : ℕ) := List (ℂ × Mixed n)

/-- Prepend the letter to all terms. Its domain is checked term by term. -/
def prepend (m : Mark n) (L : Terms n) : Terms n := L.map fun a => (a.1, m :: a.2)

def combine (X : Values H) (L : Terms n) (z : Sample n) : H.E :=
  (L.map fun a => a.1 • X n a.2 z).sum

@[simp] theorem combineNil (X : Values H) (z : Sample n) : combine X [] z = 0 := rfl

@[simp] theorem combineCons (X : Values H) (c : ℂ) (w : Mixed n) (L : Terms n) (z : Sample n) :
    combine X ((c,w) :: L) z = c • X n w z + combine X L z := by simp [combine]

theorem combineAppend (X : Values H) (L K : Terms n) (z : Sample n) :
    combine X (L ++ K) z = combine X L z + combine X K z := by simp [combine]

theorem Runs.combineGraph (h : Runs D X input) (m : Mark n) (L : Terms n) (z : Sample n) :
    Graph (action D z m) (combine X L z) (combine X (prepend m L) z) := by
  induction L with
  | nil => exact Recognition.graphMem.mpr (action D z m).graph.zero_mem
  | cons a L ih =>
    rcases a with ⟨c,w⟩
    have hstep := Recognition.graphMem.mp (h.step n m w z)
    have hsum := (action D z m).graph.add_mem ((action D z m).graph.smul_mem c hstep)
      (Recognition.graphMem.mp ih)
    rw [combineCons, show prepend m ((c,w) :: L) = (c,m :: w) :: prepend m L from rfl, combineCons]
    exact Recognition.graphMem.mpr hsum

theorem Runs.combineContinuous (h : Runs D X input) (L : Terms n) {K : Set (Sample n)}
    (hK : IsCompact K) : ContinuousOn (combine X L) K := by
  induction L with
  | nil => exact continuousOn_const
  | cons a L ih =>
    rcases a with ⟨c,w⟩
    rw [show combine X ((c,w) :: L) = fun z => c • X n w z + combine X L z from
      funext (combineCons _ _ _ _)]
    exact ((h.regular _ _ _ hK).const_smul c).add ih

theorem Runs.alongTerms (h : Runs D X input) (L : Terms n) (z : Sample n) (i : Fin n) :
    Continuous fun t => combine X L (along z i t) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have hc := h.combineContinuous L ((isCompact_closedBall s 1).image (alongContinuous z i))
  exact (hc.comp (alongContinuous z i).continuousOn (Set.mapsTo_image _ _)).continuousAt
    (Metric.closedBall_mem_nhds _ one_pos)

def variation (hbar : ℝ) (i : Fin n) (w : Mixed n) : Mark n → Terms n
  | .energy | .dir _ => []
  | .gen j => if j = i then [(1, .dir j :: w)] else []
  | .disp j => if j = i then
      [(Complex.I / 2, .dir j :: .disp j :: w), (Complex.I / 2, .disp j :: .dir j :: w)]
    else []
  | .heat j => if j = i then [(-Complex.I / hbar, .energy :: .heat j :: w)] else []

/-- Sum over every occurrence of the differentiated parameter. -/
def first (hbar : ℝ) (i : Fin n) : Mixed n → Terms n
  | [] => []
  | m :: w => prepend m (first hbar i w) ++ variation hbar i w m

def expand (hbar : ℝ) (i : Fin n) (L : Terms n) : Terms n :=
  L.flatMap fun a => (first hbar i a.2).map fun b => (a.1 * b.1, b.2)

def derivatives (hbar : ℝ) (w : Pattern n) : List (Fin n) → Terms n
  | [] => [(1,w.map mark)]
  | i :: d => expand hbar i (derivatives hbar w d)

end QG.Cutoffs
