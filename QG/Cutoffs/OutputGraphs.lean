import QG.Cutoffs.Identification

/-! Transfer of the finite number-graph tests in `sp:I:ct:action`. The final closed
operator can be any fixed number power on the oscillator carrier. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel

variable {H : Hilbert} {n : ℕ}

/-- The terms all live on the common input domain. -/
theorem combineImages {T : PartialOp H} {X Y : Values H}
    (L : Terms n) (z : Sample n) (h : ∀ w, Graph T (X n w z) (Y n w z)) :
    Graph T (combine X L z) (combine Y L z) := by
  induction L with
  | nil => exact Recognition.graphMem.mpr T.graph.zero_mem
  | cons a L ih =>
    rcases a with ⟨c,w⟩
    rw [combineCons, combineCons]
    exact Recognition.graphMem.mpr (T.graph.add_mem
      (T.graph.smul_mem c (Recognition.graphMem.mp (h w))) (Recognition.graphMem.mp ih))

theorem uniformImages {ι : Type} {l : Filter ι} {X : ι → Values H} {Y : Values H}
    (L : Terms n) {K : Set (Sample n)}
    (h : ∀ w, TendstoUniformlyOn (fun i => X i n w) (Y n w) l K) :
    TendstoUniformlyOn (fun i => combine (X i) L) (combine Y L) l K := by
  induction L with
  | nil =>
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => .of_forall fun i z _ => ?_
    simpa only [combineNil, dist_self] using hε
  | cons a L ih =>
    rcases a with ⟨c,w⟩
    have he (V : Values H) : combine V ((c,w) :: L) =
        fun z => c • V n w z + combine V L z := funext (combineCons _ _ _ _)
    simp only [he]
    exact ((uniformContinuous_const_smul c).comp_tendstoUniformlyOn (h w)).add ih

variable {c : Constants} {r : Regulator c} {S : Schedule r.series} {X Y : FiniteValues r}

/-- A graph test on the undifferentiated finite columns proves convergence
in that graph at *every* derivative order, including at zero time. -/
theorem BlockTests.output (B : BlockTests r S X) (G : BlockTests r S Y) (a : Site)
    {T : PartialOp (r.H a)} (ht : T.IsClosed)
    (hg : ∀ᶠ m in degreeTail a r.series, ∀ k w z, Graph T (X a m k w z) (Y a m k w z))
    (w : Pattern n) (d : List (Fin n)) (K : Set (Sample n)) (hK : IsCompact K) :
    let L := derivatives c.hbar w d
    (∀ᶠ m in degreeTail a r.series, ∀ z, Graph T (combine (X a m) L z) (combine (Y a m) L z)) ∧
    (∀ z, Graph T (combine (B.limit a) L z) (combine (G.limit a) L z)) ∧
    TendstoUniformlyOn (fun m => combine (X a m) L) (combine (B.limit a) L)
      (degreeTail a r.series) K ∧
    TendstoUniformlyOn (fun m => combine (Y a m) L) (combine (G.limit a) L)
      (degreeTail a r.series) K := by
  let _ := degreeNonempty a r.series
  exact ⟨hg.mono fun _ h z => combineImages _ _ fun u => h n u z,
    fun z => combineImages _ _ fun u => fixedGraphLimit ht
      (hg.mono fun _ h => h n u z) (B.tendsto a u z) (G.tendsto a u z),
    uniformImages _ fun u => B.raw a n u K hK, uniformImages _ fun u => G.raw a n u K hK⟩

end QG.Cutoffs
