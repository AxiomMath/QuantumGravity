import QG.Cutoffs.Damping

/-! Successive unbounded letters on fixed smoothed inputs. The range
of each finite suffix is smooth. The closed graph theorem makes its
composition with the next letter a bounded operator on all inputs. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {H : Hilbert} {f n : ℕ} {hbar : ℝ} {hh : 0 < hbar}
    {U : H.E ≃ₗᵢ[ℂ] Osc f}

theorem boundedOnRange {T : PartialOp H} (ht : T.IsClosed) {A : Op H}
    {u : H.E → H.E} (hg : ∀ v, Graph T (A v) (u v)) :
    ∃ B : Op H, ∀ v, B v = u v := by
  let F := T.toFun.comp (A.toLinearMap.codRestrict T.domain fun v => (hg v).choose)
  have hf (v) : Graph T (A v) (F v) := ⟨(hg v).choose,rfl⟩
  have hc : Continuous F := by
    apply F.continuous_of_seq_closed_graph
    intro v x y hv hy
    exact Spectral.graphUnique (fixedGraphLimit ht (.of_forall fun i => hf (v i))
      ((A.continuous.tendsto _).comp hv) hy) (hf x)
  exact ⟨⟨F,hc⟩,fun v => Spectral.graphUnique (hf v) (hg v)⟩

abbrev Products (H : Hilbert) := ∀ n, Mixed n → Sample n → Op H

def atInput (X : Products H) (v : H.E) : Values H := fun n w z => X n w z v

def combineOp (X : Products H) (L : Terms n) (z : Sample n) : Op H :=
  (L.map fun p => p.1 • X n p.2 z).sum

theorem combineOp_apply (X : Products H) (L : Terms n) (z : Sample n) (v : H.E) :
    combineOp X L z v = combine (atInput X v) L z := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [combineOp, List.map_cons, List.sum_cons, add_apply, smul_apply] at *
    exact congrArg (fun y => p.1 • X n p.2 z v + y) ih

/-- `A` represents R^k times the differentiated product applied
after B, on every vector of the oscillator Hilbert space. -/
def After (D : Dynamics H hbar) (T : PartialOp H) (B : Op H) (w : Pattern n)
    (d : List (Fin n)) (z : Sample n) (A : Op H) : Prop :=
  ∀ v, ∃ y, From D (B v) w z.1 d z.2 y ∧ Graph T y (A v)

theorem afterOfRuns {D : Dynamics H hbar} {T : PartialOp H} {B : Op H} {X Y : Products H}
    (h : ∀ v, Runs D (atInput X v) (B v)) (hd : HalfStep D)
    (hy : ∀ i (t : Mixed i) z v, Graph T (X i t z v) (Y i t z v))
    (w : Pattern n) (d : List (Fin n)) (z : Sample n) :
    After D T B w d z (combineOp Y (derivatives hbar w d) z) := by
  intro v
  rw [combineOp_apply]
  exact ⟨_,(h v).mixedFrom hd w d z,combineImages _ z fun t => hy n t z v⟩

abbrev SmoothOps (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc f) (n : ℕ) :=
  {A : Sample n → Op H // ∀ v, SmoothFamily hh U (fun z => A z v)}

theorem postcompose (A : SmoothOps hh U n) (k : ℕ) :
    ∃ B : Sample n → Op H, ∀ z v, Graph (numberOp hh U k) (A.val z v) (B z v) := by
  choose y _ hy using fun v => A.property v k
  choose B hB using fun z => boundedOnRange (A := A.val z) (numberOp_closed hh U k)
    (u := fun v => y v z) (fun v => hy v z)
  refine ⟨B,fun z v => ?_⟩
  rw [hB]
  exact hy v z

variable {g s d : ℕ} {β : ℝ} {b : Series} {t : Wall} {q : SymbolPoly (g+s)}
    {B : Resolution g s} {V : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {x : H.E}
    {A : ScalarModel.Oscillator H hbar g s}
    (h : FiniteModel hh B V b d t q x A) (hn : 0 < g+s) (hβ : 0 < β)

include h hn in
theorem smoothStep (m : Mark n) (P : SmoothOps hh V n) :
    ∃ Q : SmoothOps hh V n, ∀ z v, Graph (action A.dyn z m) (P.val z v) (Q.val z v) := by
  choose y hs hy using fun v => h.smooth_mark hn m (P.property v)
  choose D hD using fun z => boundedOnRange (A := P.val z) (actionClosed A.dyn z m)
    (u := fun v => y v z) (fun v => hy v z)
  refine ⟨⟨D,fun v => ?_⟩, fun z v => ?_⟩
  · simp_rw [hD]
    exact hs v
  · change Graph _ _ (D z v)
    rw [hD]
    exact hy v z

def smoothRun : Mixed n → SmoothOps hh V n
  | [] => ⟨fun _ => rootInput hh V β,rootInputSmooth hh V hβ⟩
  | m :: w => (smoothStep h hn m (smoothRun w)).choose

def smoothProducts (k : ℕ) : Products H :=
  fun _ w => (postcompose (smoothRun h hn hβ w) k).choose

theorem smoothZero (w : Mixed n) (z : Sample n) (v : H.E) :
    smoothProducts h hn hβ 0 n w z v = (smoothRun h hn hβ w).val z v :=
  (numberOp_zero hh V _ _).mp ((postcompose (smoothRun h hn hβ w) 0).choose_spec z v)

theorem smoothGraph (k : ℕ) (w : Mixed n) (z : Sample n) (v : H.E) :
    Graph (numberOp hh V k) (smoothProducts h hn hβ 0 n w z v)
      (smoothProducts h hn hβ k n w z v) := by
  rw [smoothZero]
  exact (postcompose (smoothRun h hn hβ w) k).choose_spec z v

theorem smoothRuns (v : H.E) :
    Runs A.dyn (atInput (smoothProducts h hn hβ 0) v) (rootInput hh V β v) where
  start _ _ := (smoothZero h hn hβ _ _ _).trans rfl
  step _ m w z := by
    simp only [atInput, smoothZero]
    exact (smoothStep h hn m (smoothRun h hn hβ w)).choose_spec z v
  regular n w K _ := by
    change ContinuousOn (fun z => smoothProducts h hn hβ 0 n w z v) K
    simp_rw [smoothZero]
    exact ((smoothRun h hn hβ w).property v).continuous.continuousOn

end QG.Cutoffs
