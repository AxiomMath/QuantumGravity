import QG.Scalar.Scattering.Trees.Vertices.JetTreeClearing
import QG.Scalar.Scattering.Trees.Vertices.JetCurvatureTable
import QG.Scalar.Scattering.Trees.Vertices.JetEulerTable

/-! Eager evaluation of the two tree correction steps and the final action. -/

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι K : Type} [DecidableEq ι] [CommRing K]

private theorem subset_sublists {slots : List ι} {A : Finset ι} (hA : A ⊆ slots.toFinset) :
    A ∈ slots.sublists.map List.toFinset := by
  rw [List.mem_map]
  let l := slots.filter fun i => i ∈ A
  refine ⟨l, List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext i
  simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun hi => ⟨List.mem_toFinset.mp (hA hi), hi⟩⟩

private def storeMode (u : JetMode K) : Vector (Vector K 4) 4 × K :=
  (Vector.ofFn fun i => Vector.ofFn fun j => u.1 i j, u.2)

private def readMode (m : Vector (Vector K 4) 4 × K) : JetMode K :=
  (fun i j => m.1[i.val][j.val], m.2)

omit [CommRing K] in
private theorem readMode_storeMode (u : JetMode K) : readMode (storeMode u) = u := by
  refine Prod.ext (Matrix.ext fun i j => ?_) rfl
  simp [readMode, storeMode]

/-- All subset modes are evaluated before any query is used in the next step. -/
def cacheJetModes (slots : List ι) (f : Finset ι → JetMode K) : Finset ι → JetMode K :=
  let rows := (slots.sublists.map List.toFinset).map fun A => (A, storeMode (f A))
  fun A => ((rows.lookup A).map readMode).getD 0

theorem cacheJetModes_eq (slots : List ι) (f : Finset ι → JetMode K)
    (A : Finset ι) (hA : A ⊆ slots.toFinset) :
    cacheJetModes slots f A = f A := by
  unfold cacheJetModes
  rw [List.lookup_graph (fun B => storeMode (f B)) (subset_sublists hA)]
  exact readMode_storeMode (f A)

/-- Table evaluator for all Euler coefficients of a single fixed field. -/
def jetEulerOn (slots : List ι) (vertex α half j : K) (d : Finset ι → Index → K)
    (u : Finset ι → JetMode K) : Finset ι → JetMode K :=
  let g := jetMetric vertex u
  let metric := buildMetricJetTableOn half g slots
  let h := metric.inverse
  let φ := fun B => (u B).2
  let curv := buildJetCurvatureTableOn half d g h φ slots
  let euler := buildJetEulerTableOn α half g h (fun B => j • curv.ricci B)
    (fun B => j • curv.gradProduct B) slots
  fun A => euler.eval vertex metric.volume (fun B => j * jetBox d h curv.christoffel φ B) A

/-- Table evaluator for the Lagrangian coefficient. -/
def jetLagrangianOn (slots : List ι) (vertex α half j : K) (d : Finset ι → Index → K)
    (u : Finset ι → JetMode K) : Finset ι → K :=
  let g := jetMetric vertex u
  let metric := buildMetricJetTableOn half g slots
  let h := metric.inverse
  let φ := fun B => (u B).2
  let curv := buildJetCurvatureTableOn half d g h φ slots
  jetLagrangian α half h (fun B => j • curv.ricci B) (fun B => j • curv.gradProduct B) metric.volume

variable [Fintype ι]

private theorem jetTable_readings (slots : List ι) (hslots : slots.toFinset = Finset.univ)
    (half : K) (d : Finset ι → Index → K) (g : JetTensor ι K) (φ : Finset ι → K) :
    let metric := buildMetricJetTableOn half g slots
    let h := metric.inverse
    let curv := buildJetCurvatureTableOn half d g h φ slots
    let Γ := jetChristoffel half d g (inverseMetricJet g)
    h = inverseMetricJet g ∧ metric.volume = volumeFactorJetWithHalf half (metricDeterminantJet g) ∧
      curv.christoffel = Γ ∧ curv.ricci = jetRicci d Γ ∧ curv.gradProduct = jetGradProduct d φ := by
  have hs (A : Finset ι) : A ⊆ slots.toFinset := hslots ▸ Finset.subset_univ A
  exact ⟨funext fun A => buildMetricJetTableOn_inverse half g slots A (hs A),
    funext fun A => buildMetricJetTableOn_volume half g slots A (hs A),
    funext fun a => funext fun i => funext fun j => funext fun A =>
      buildJetCurvatureTableOn_metric_christoffel half d g φ slots a i j A (hs A),
    funext fun A => buildJetCurvatureTableOn_metric_ricci half d g φ slots A (hs A),
    funext fun A => buildJetCurvatureTableOn_gradProduct half d g _ φ slots A (hs A)⟩

theorem jetEulerOn_eq (slots : List ι) (hslots : slots.toFinset = Finset.univ)
    (vertex α half j : K) (d : Finset ι → Index → K) (u : Finset ι → JetMode K) :
    jetEulerOn slots vertex α half j d u = jetEulerAt vertex α half j d u := by
  obtain ⟨hh, hvol, hΓ, hR, hT⟩ :=
    jetTable_readings slots hslots half d (jetMetric vertex u) (fun B => (u B).2)
  funext A
  have hA : A ⊆ slots.toFinset := hslots ▸ Finset.subset_univ A
  simp only [jetEulerOn, jetEulerAt, buildJetEulerTableOn_eval _ _ _ _ _ _ _ _ _ _ _ hA]
  rw [hvol, hΓ, hR, hT, hh]

theorem jetLagrangianOn_eq (slots : List ι) (hslots : slots.toFinset = Finset.univ)
    (vertex α half j : K) (d : Finset ι → Index → K) (u : Finset ι → JetMode K) :
    jetLagrangianOn slots vertex α half j d u = jetLagrangianAt vertex α half j d u := by
  obtain ⟨hh, hvol, _, hR, hT⟩ :=
    jetTable_readings slots hslots half d (jetMetric vertex u) (fun B => (u B).2)
  unfold jetLagrangianOn jetLagrangianAt
  dsimp only
  rw [hvol, hR, hT, hh]

/-- A cleared partial tree with the fields and their Euler coefficients evaluated
once at each stage. -/
def jetClearedPartialTreeOn (slots : List ι) (den vertex α half j : K) (d : Finset ι → Index → K)
    (wClear : Finset ι → K) (uClear : ι → JetMode K) : ℕ → Finset ι → JetMode K
  | 0 => cacheJetModes slots (jetSeed uClear)
  | n + 1 =>
    let U := jetClearedPartialTreeOn slots den vertex α half j d wClear uClear n
    let E := jetEulerOn slots vertex α half j d U
    cacheJetModes slots (fun A => den ^ A.card • U A +
      if A.card = n + 2 then jetDeDonder half (den ^ (A.card - 1) * wClear A) (E A) else 0)

theorem jetClearedPartialTreeOn_eq (slots : List ι) (hslots : slots.toFinset = Finset.univ)
    (den vertex α half j : K) (d : Finset ι → Index → K)
    (wClear : Finset ι → K) (uClear : ι → JetMode K) (n : ℕ) :
    jetClearedPartialTreeOn slots den vertex α half j d wClear uClear n =
      jetClearedPartialTree den vertex α half j d wClear uClear n := by
  have hs (A : Finset ι) : A ⊆ slots.toFinset := hslots ▸ Finset.subset_univ A
  induction n with
  | zero =>
    funext A
    exact cacheJetModes_eq slots (jetSeed uClear) A (hs A)
  | succ n ih =>
    funext A
    simp only [jetClearedPartialTreeOn, jetClearedPartialTree, cacheJetModes_eq _ _ A (hs A),
      jetEulerOn_eq slots hslots, ih]

def jetClearedTreeOn (slots : List ι) (den vertex α half j : K) (d : Finset ι → Index → K)
    (wClear : Finset ι → K) (uClear : ι → JetMode K) : K :=
  jetLagrangianOn slots vertex α half j d
    (jetClearedPartialTreeOn slots den vertex α half j d wClear uClear (Fintype.card ι - 3))
    Finset.univ

theorem jetClearedTreeOn_eq (slots : List ι) (hslots : slots.toFinset = Finset.univ)
    (den vertex α half j : K) (d : Finset ι → Index → K)
    (wClear : Finset ι → K) (uClear : ι → JetMode K) :
    jetClearedTreeOn slots den vertex α half j d wClear uClear =
      jetClearedTree den vertex α half j d wClear uClear := by
  simp only [jetClearedTreeOn, jetClearedTree, jetLagrangianOn_eq slots hslots,
    jetClearedPartialTreeOn_eq slots hslots]

end QG.Scalar.Scattering
