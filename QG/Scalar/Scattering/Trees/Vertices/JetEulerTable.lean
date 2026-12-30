import QG.Scalar.Scattering.Trees.Vertices.JetAction
import Mathlib.Data.List.Sublists

/-! Eager subset tables for the Einstein–scalar Euler tensor. -/

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι K : Type} [DecidableEq ι] [CommRing K]

/-- The table stores evaluated entries of the Euler tensor after multiplication
by the inverse metric on both sides. -/
abbrev JetEulerTable (ι K : Type) := List (Finset ι × Vector (Vector K 4) 4)

private def eulerSubsets (slots : List ι) : List (Finset ι) :=
  (slots.sublists.map List.toFinset).eraseDups

private theorem mem_eulerSubsets {slots : List ι} {A : Finset ι} (hA : A ⊆ slots.toFinset) :
    A ∈ eulerSubsets slots := by
  rw [eulerSubsets, List.mem_eraseDups, List.mem_map]
  let l := slots.filter fun i => i ∈ A
  refine ⟨l, List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext i
  simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun hi => ⟨List.mem_toFinset.mp (hA hi), hi⟩⟩

private def storeEulerScalars (subsets : List (Finset ι)) (f : Finset ι → K) : List (Finset ι × K) :=
  subsets.map fun A => (A, f A)

private def readEulerScalars (table : List (Finset ι × K)) (A : Finset ι) : K :=
  (table.lookup A).getD 0

private theorem readEulerScalars_store (subsets : List (Finset ι)) (f : Finset ι → K)
    (A : Finset ι) (hA : A ∈ subsets) : readEulerScalars (storeEulerScalars subsets f) A = f A := by
  simp only [readEulerScalars, storeEulerScalars, List.lookup_graph _ hA, Option.getD_some]

private def storeEulerMatrices (subsets : List (Finset ι)) (f : JetTensor ι K) : JetEulerTable ι K :=
  subsets.map fun A => (A, Vector.ofFn fun i => Vector.ofFn fun j => f A i j)

private def readEulerMatrices (table : JetEulerTable ι K) (A : Finset ι) : Matrix Index Index K :=
  ((table.lookup A).map fun v i j => v[i.val][j.val]).getD 0

/-- Read the coefficient of the tensor with both indices raised from the table. -/
def JetEulerTable.raisedTensor (table : JetEulerTable ι K) (A : Finset ι) : Matrix Index Index K :=
  readEulerMatrices table A

private theorem readEulerMatrices_store (subsets : List (Finset ι)) (f : JetTensor ι K)
    (A : Finset ι) (hA : A ∈ subsets) : readEulerMatrices (storeEulerMatrices subsets f) A = f A := by
  ext i j
  rw [readEulerMatrices, storeEulerMatrices, List.lookup_graph _ hA]
  change (Vector.ofFn (fun r => Vector.ofFn fun c => f A r c))[i.val][j.val] = f A i j
  simp only [Vector.getElem_ofFn]

/-- Cache each trace contraction, the trace-adjusted tensor, and its successive
products with the inverse metric. -/
def buildJetEulerTableOn (curvatureScale half : K) (g h R T : JetTensor ι K)
    (slots : List ι) : JetEulerTable ι K :=
  let subsets := eulerSubsets slots
  let traceR := storeEulerScalars subsets (fun B => half * jetTrace h R B)
  let traceT := storeEulerScalars subsets (fun B => half * jetTrace h T B)
  let J := storeEulerMatrices subsets (fun B =>
    -curvatureScale • (R B - jetMatrixScale (readEulerScalars traceR) g B) +
      half • (T B - jetMatrixScale (readEulerScalars traceT) g B))
  let hJ := storeEulerMatrices subsets (jetMatrixMul h (readEulerMatrices J))
  storeEulerMatrices subsets (jetMatrixMul (readEulerMatrices hJ) h)

/-- Assemble a coefficient from the cached tensor and the supplied scalar data. -/
def JetEulerTable.eval (table : JetEulerTable ι K) (vertex : K)
    (volume box : Finset ι → K) (A : Finset ι) : Matrix Index Index K × K :=
  (jetMatrixScale volume (fun B => vertex • table.raisedTensor B) A, jetMul volume box A)

private theorem jetMatrixMul_congr_subsets {A : Finset ι} {f f' g g' : JetTensor ι K}
    (hf : ∀ B ⊆ A, f B = f' B) (hg : ∀ B ⊆ A, g B = g' B) :
    jetMatrixMul f g A = jetMatrixMul f' g' A := by
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [hf B (Finset.mem_powerset.mp hB), hg (A \ B) Finset.sdiff_subset]

private theorem jetMatrixScale_congr_subsets {A : Finset ι} {f f' : Finset ι → K}
    {g g' : JetTensor ι K} (hf : ∀ B ⊆ A, f B = f' B) (hg : ∀ B ⊆ A, g B = g' B) :
    jetMatrixScale f g A = jetMatrixScale f' g' A := by
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [hf B (Finset.mem_powerset.mp hB), hg (A \ B) Finset.sdiff_subset]

private theorem traceAdjust_cached (half : K) (g h U : JetTensor ι K) (slots : List ι)
    (A : Finset ι) (hA : A ⊆ slots.toFinset) :
    U A - jetMatrixScale (readEulerScalars (storeEulerScalars (eulerSubsets slots)
      (fun B => half * jetTrace h U B))) g A = jetTraceAdjust half g h U A := by
  unfold jetTraceAdjust
  apply congrArg (fun M : Matrix Index Index K => U A - M)
  exact jetMatrixScale_congr_subsets
    (fun B hB => readEulerScalars_store _ _ B (mem_eulerSubsets (hB.trans hA))) (fun _ _ => rfl)

theorem buildJetEulerTableOn_raisedTensor (curvatureScale half : K) (g h R T : JetTensor ι K)
    (slots : List ι) (A : Finset ι) (hA : A ⊆ slots.toFinset) :
    let J : JetTensor ι K := fun B =>
      -curvatureScale • jetTraceAdjust half g h R B + half • jetTraceAdjust half g h T B
    (buildJetEulerTableOn curvatureScale half g h R T slots).raisedTensor A =
      jetMatrixMul (jetMatrixMul h J) h A := by
  let J : JetTensor ι K := fun B =>
    -curvatureScale • jetTraceAdjust half g h R B + half • jetTraceAdjust half g h T B
  let subsets := eulerSubsets slots
  let traceR := storeEulerScalars subsets (fun B => half * jetTrace h R B)
  let traceT := storeEulerScalars subsets (fun B => half * jetTrace h T B)
  let cachedJ := storeEulerMatrices subsets (fun B =>
    -curvatureScale • (R B - jetMatrixScale (readEulerScalars traceR) g B) +
      half • (T B - jetMatrixScale (readEulerScalars traceT) g B))
  let hJ := storeEulerMatrices subsets (jetMatrixMul h (readEulerMatrices cachedJ))
  have hJentry (B : Finset ι) (hB : B ⊆ slots.toFinset) : readEulerMatrices cachedJ B = J B := by
    rw [show readEulerMatrices cachedJ B = -curvatureScale •
        (R B - jetMatrixScale (readEulerScalars traceR) g B) +
        half • (T B - jetMatrixScale (readEulerScalars traceT) g B) from
      readEulerMatrices_store subsets _ B (mem_eulerSubsets hB)]
    rw [traceAdjust_cached half g h R slots B hB, traceAdjust_cached half g h T slots B hB]
  have hhJentry (B : Finset ι) (hB : B ⊆ slots.toFinset) :
      readEulerMatrices hJ B = jetMatrixMul h J B := by
    rw [show readEulerMatrices hJ B = jetMatrixMul h (readEulerMatrices cachedJ) B from
      readEulerMatrices_store subsets _ B (mem_eulerSubsets hB)]
    exact jetMatrixMul_congr_subsets (fun _ _ => rfl) (fun C hC => hJentry C (hC.trans hB))
  change readEulerMatrices (storeEulerMatrices subsets (jetMatrixMul (readEulerMatrices hJ) h)) A =
    jetMatrixMul (jetMatrixMul h J) h A
  rw [readEulerMatrices_store subsets _ A (mem_eulerSubsets hA)]
  exact jetMatrixMul_congr_subsets (fun B hB => hhJentry B (hB.trans hA)) (fun _ _ => rfl)

/-- The eager Euler table evaluates the original finite-coefficient Euler formula. -/
theorem buildJetEulerTableOn_eval (vertex curvatureScale half : K) (g h R T : JetTensor ι K)
    (volume box : Finset ι → K) (slots : List ι) (A : Finset ι) (hA : A ⊆ slots.toFinset) :
    (buildJetEulerTableOn curvatureScale half g h R T slots).eval vertex volume box A =
      jetEuler vertex curvatureScale half g h R T volume box A := by
  refine Prod.ext ?_ rfl
  exact jetMatrixScale_congr_subsets (fun _ _ => rfl) fun B hB =>
    congrArg (fun M : Matrix Index Index K => vertex • M)
      (buildJetEulerTableOn_raisedTensor curvatureScale half g h R T slots B (hB.trans hA))

end QG.Scalar.Scattering
