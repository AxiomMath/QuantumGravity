import QG.Scalar.Scattering.Trees.Vertices.JetCurvature
import QG.Scalar.Scattering.Trees.Vertices.JetMetricTable

/-! Eager subset tables for Christoffel, Ricci, and scalar gradient coefficients. -/

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι K : Type} [DecidableEq ι]

private abbrev ChristoffelEntries (K : Type) := Vector (Vector (Vector K 4) 4) 4
private abbrev CurvatureMatrix (K : Type) := Vector (Vector K 4) 4

/-- The two rank-two tensors at a given subset, with all entries evaluated. -/
structure JetCurvatureRow (K : Type) where
  ricciEntries : CurvatureMatrix K
  gradProductEntries : CurvatureMatrix K

/-- Christoffel entries are evaluated before constructing the Ricci entries. -/
structure JetCurvatureTable (ι K : Type) where
  christoffelRows : List (Finset ι × ChristoffelEntries K)
  curvatureRows : List (Finset ι × JetCurvatureRow K)

private def curvatureSubsets (slots : List ι) : List (Finset ι) :=
  (slots.sublists.map List.toFinset).eraseDups

private theorem mem_curvatureSubsets {slots : List ι} {A : Finset ι} (hA : A ⊆ slots.toFinset) :
    A ∈ curvatureSubsets slots := by
  rw [curvatureSubsets, List.mem_eraseDups, List.mem_map]
  let l := slots.filter fun i => i ∈ A
  refine ⟨l, List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext i
  simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun hi => ⟨List.mem_toFinset.mp (hA hi), hi⟩⟩

private def storeCurvatureMatrix (M : Matrix Index Index K) : CurvatureMatrix K :=
  Vector.ofFn fun i => Vector.ofFn fun j => M i j

private def readCurvatureMatrix (M : CurvatureMatrix K) : Matrix Index Index K :=
  fun i j => M[i.val][j.val]

@[simp]
private theorem readCurvatureMatrix_store (M : Matrix Index Index K) :
    readCurvatureMatrix (storeCurvatureMatrix M) = M := by
  ext i j
  simp [readCurvatureMatrix, storeCurvatureMatrix]

private def readChristoffelRows [Zero K] (rows : List (Finset ι × ChristoffelEntries K))
    (a i j : Index) (A : Finset ι) : K :=
  ((rows.lookup A).map fun v => v[a.val][i.val][j.val]).getD 0

namespace JetCurvatureTable

variable [Zero K]

def christoffel (table : JetCurvatureTable ι K) (a i j : Index) (A : Finset ι) : K :=
  readChristoffelRows table.christoffelRows a i j A

def ricci (table : JetCurvatureTable ι K) (A : Finset ι) : Matrix Index Index K :=
  ((table.curvatureRows.lookup A).map fun row => readCurvatureMatrix row.ricciEntries).getD 0

def gradProduct (table : JetCurvatureTable ι K) (A : Finset ι) : Matrix Index Index K :=
  ((table.curvatureRows.lookup A).map fun row => readCurvatureMatrix row.gradProductEntries).getD 0

end JetCurvatureTable

variable [CommRing K]

private def buildChristoffelRows (half : K) (d : Finset ι → Index → K)
    (g h : Finset ι → Matrix Index Index K) (subsets : List (Finset ι)) :
    List (Finset ι × ChristoffelEntries K) :=
  subsets.map fun A => (A, Vector.ofFn fun a => Vector.ofFn fun i => Vector.ofFn fun j =>
    jetChristoffel half d g h a i j A)

private def buildCurvatureRows (d : Finset ι → Index → K)
    (Γ : Index → Index → Index → Finset ι → K) (φ : Finset ι → K) (subsets : List (Finset ι)) :
    List (Finset ι × JetCurvatureRow K) :=
  subsets.map fun A => (A, ⟨storeCurvatureMatrix (jetRicci d Γ A), storeCurvatureMatrix (jetGradProduct d φ A)⟩)

/-- Fill the Christoffel table and use it to fill the Ricci and gradient tables. -/
def buildJetCurvatureTableOn (half : K) (d : Finset ι → Index → K)
    (g h : Finset ι → Matrix Index Index K) (φ : Finset ι → K) (slots : List ι) : JetCurvatureTable ι K :=
  let subsets := curvatureSubsets slots
  let Γ := buildChristoffelRows half d g h subsets
  ⟨Γ, buildCurvatureRows d (readChristoffelRows Γ) φ subsets⟩

private theorem readChristoffelRows_build (half : K) (d : Finset ι → Index → K)
    (g h : Finset ι → Matrix Index Index K) (subsets : List (Finset ι))
    (a i j : Index) (A : Finset ι) (hA : A ∈ subsets) :
    readChristoffelRows (buildChristoffelRows half d g h subsets) a i j A =
      jetChristoffel half d g h a i j A := by
  simp [readChristoffelRows, buildChristoffelRows, List.lookup_graph _ hA]

private theorem jetMul_congr_subsets {A : Finset ι} {f f' g g' : Finset ι → K}
    (hf : ∀ B ⊆ A, f B = f' B) (hg : ∀ B ⊆ A, g B = g' B) :
    jetMul f g A = jetMul f' g' A := by
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [hf B (Finset.mem_powerset.mp hB), hg (A \ B) Finset.sdiff_subset]

private theorem jetChristoffel_congr_inverse (half : K) (d : Finset ι → Index → K)
    (g : Finset ι → Matrix Index Index K) {h h' : Finset ι → Matrix Index Index K}
    (a i j : Index) (A : Finset ι) (hinverse : ∀ B ⊆ A, h B = h' B) :
    jetChristoffel half d g h a i j A = jetChristoffel half d g h' a i j A := by
  unfold jetChristoffel
  apply congrArg (fun x : K => half * x)
  exact Finset.sum_congr rfl fun b _ => jetMul_congr_subsets
    (fun B hB => congrArg (fun M : Matrix Index Index K => M a b) (hinverse B hB)) (fun _ _ => rfl)

private theorem jetRicci_congr_christoffel (d : Finset ι → Index → K)
    {Γ Γ' : Index → Index → Index → Finset ι → K} (A : Finset ι)
    (hΓ : ∀ a i j B, B ⊆ A → Γ a i j B = Γ' a i j B) : jetRicci d Γ A = jetRicci d Γ' A := by
  have hpoint (a i j : Index) := hΓ a i j A le_rfl
  have hmul (a b c u v w : Index) : jetMul (Γ a b c) (Γ u v w) A = jetMul (Γ' a b c) (Γ' u v w) A :=
    jetMul_congr_subsets (hΓ a b c) (hΓ u v w)
  ext i j
  simp only [jetRicci, Matrix.of_apply, jetD, hpoint, hmul]

theorem buildJetCurvatureTableOn_christoffel (half : K) (d : Finset ι → Index → K)
    (g h : Finset ι → Matrix Index Index K) (φ : Finset ι → K) (slots : List ι)
    (a i j : Index) (A : Finset ι) (hA : A ⊆ slots.toFinset) :
    (buildJetCurvatureTableOn half d g h φ slots).christoffel a i j A = jetChristoffel half d g h a i j A :=
  readChristoffelRows_build half d g h (curvatureSubsets slots) a i j A (mem_curvatureSubsets hA)

theorem buildJetCurvatureTableOn_ricci (half : K) (d : Finset ι → Index → K)
    (g h : Finset ι → Matrix Index Index K) (φ : Finset ι → K) (slots : List ι)
    (A : Finset ι) (hA : A ⊆ slots.toFinset) :
    (buildJetCurvatureTableOn half d g h φ slots).ricci A = jetRicci d (jetChristoffel half d g h) A := by
  simp only [JetCurvatureTable.ricci, buildJetCurvatureTableOn, buildCurvatureRows,
    List.lookup_graph _ (mem_curvatureSubsets hA), Option.map_some, Option.getD_some,
    readCurvatureMatrix_store]
  apply jetRicci_congr_christoffel
  exact fun a i j B hB => readChristoffelRows_build half d g h (curvatureSubsets slots) a i j B
    (mem_curvatureSubsets (hB.trans hA))

theorem buildJetCurvatureTableOn_gradProduct (half : K) (d : Finset ι → Index → K)
    (g h : Finset ι → Matrix Index Index K) (φ : Finset ι → K) (slots : List ι)
    (A : Finset ι) (hA : A ⊆ slots.toFinset) :
    (buildJetCurvatureTableOn half d g h φ slots).gradProduct A = jetGradProduct d φ A := by
  simp only [JetCurvatureTable.gradProduct, buildJetCurvatureTableOn, buildCurvatureRows,
    List.lookup_graph _ (mem_curvatureSubsets hA), Option.map_some, Option.getD_some,
    readCurvatureMatrix_store]

/-- Inverse coefficients from the metric table can supply the Christoffel table. -/
theorem buildJetCurvatureTableOn_metric_christoffel (half : K) (d : Finset ι → Index → K)
    (g : Finset ι → Matrix Index Index K) (φ : Finset ι → K) (slots : List ι)
    (a i j : Index) (A : Finset ι) (hA : A ⊆ slots.toFinset) :
    (buildJetCurvatureTableOn half d g (buildMetricJetTableOn half g slots).inverse φ slots).christoffel a i j A =
      jetChristoffel half d g (inverseMetricJet g) a i j A := by
  rw [buildJetCurvatureTableOn_christoffel half d g _ φ slots a i j A hA]
  exact jetChristoffel_congr_inverse half d g a i j A fun B hB =>
    buildMetricJetTableOn_inverse half g slots B (hB.trans hA)

/-- The two tables together compute the Ricci jet from the original metric data. -/
theorem buildJetCurvatureTableOn_metric_ricci (half : K) (d : Finset ι → Index → K)
    (g : Finset ι → Matrix Index Index K) (φ : Finset ι → K) (slots : List ι)
    (A : Finset ι) (hA : A ⊆ slots.toFinset) :
    (buildJetCurvatureTableOn half d g (buildMetricJetTableOn half g slots).inverse φ slots).ricci A =
      jetRicci d (jetChristoffel half d g (inverseMetricJet g)) A := by
  rw [buildJetCurvatureTableOn_ricci half d g _ φ slots A hA]
  apply jetRicci_congr_christoffel
  exact fun a i j B hB => jetChristoffel_congr_inverse half d g a i j B fun C hC =>
    buildMetricJetTableOn_inverse half g slots C (hC.trans (hB.trans hA))

end QG.Scalar.Scattering
