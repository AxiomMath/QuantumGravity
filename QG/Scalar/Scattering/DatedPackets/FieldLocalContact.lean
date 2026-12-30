import QG.Scalar.Scattering.Products.FieldMiddleCount
import QG.Scalar.Scattering.DatedPackets.FieldLocalInputContact
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicPrice

/-! The finite-count cube contact as a single spatial integral. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

open private fieldRemove_block_zero fieldRemove_project from QG.Scalar.Scattering.Products.FieldRemoveMiddle
open private wickPhysicalRemoval_sector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationUncut

variable {H : Hilbert} (S : Sectors H)

private theorem fieldLocalContact_cube_memLp {N : ℕ} (C : WickVertexCubeFamily N)
    (a : WickVertexCubeLabel N) {ħ : ℝ} (hħ : ħ ≠ 0) (R : ℕ) (u : H.E) :
    MemLp (fun b => fieldRemove S R (C.amplitude a) (fieldLocalInput S ħ b u)) 2
      (volume : Measure Space3) := by
  obtain ⟨_, _, h⟩ := fieldLocalInput_remove_memLp S hħ R (C.amplitude a)
    (fun i => ae_of_all _ fun k => wickVertexDyadic_modeSup C a k i)
  exact (h u).1

/-- The spatial pairing of two cube removals through a fixed bounded map is
integrable. This applies to the middle creator and its adjoint with the
outer cube labels interchanged. -/
theorem fieldLocalContact_integrable {N : ℕ} (C : WickVertexCubeFamily N)
    (a d : WickVertexCubeLabel N) {ħ : ℝ} (hħ : ħ ≠ 0) (R : ℕ) (T : Op H) (u v : H.E) :
    Integrable (fun b =>
      ⟪fieldRemove S R (C.amplitude a) (fieldLocalInput S ħ b u),
        T (fieldRemove S R (C.amplitude d) (fieldLocalInput S ħ b v))⟫_ℂ)
      (volume : Measure Space3) := by
  have hL := fieldLocalContact_cube_memLp S C a hħ R u
  have hR := fieldLocalContact_cube_memLp S C d hħ R v
  exact (relativeEntry_countContact_pairing (P := fun _ => T) (norm_nonneg T)
    hL hR (ae_of_all _ fun _ => le_rfl) (T.comp_memLp' hR).aestronglyMeasurable).1

private theorem fieldLocalContact_row_memLp {N : ℕ} (C : WickVertexCubeFamily N)
    (a : WickVertexCubeLabel N) {ħ : ℝ} (hħ : ħ ≠ 0) (m : ℕ) (u : H.E) :
    MemLp (fun b => relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp
      (C.amplitude a) 0) (fieldLocalInput S ħ b u)) 2 (volume : Measure Space3) := by
  simpa only [Function.comp_def, fieldRemove_project, ite_eq_left le_rfl] using
    (orderedCount S m).comp_memLp' (fieldLocalContact_cube_memLp S C a hħ m u)

private theorem fieldLocalContact_pair_count {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) (R cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ k, cap < k → F k = 0) (u v : H.E) :
    let T := relativeEntry_countMiddle (wickVertexCubeColumns C l S) cap (wickVertexCubeSlot l 1) F
    ⟪fieldRemove S R (C.amplitude (l 0)) u, T (fieldRemove S R (C.amplitude (l 2)) v)⟫_ℂ =
      ∑ m ∈ Finset.range R,
        ⟪relativeEntry_countAnnihilation S (m+1)
            (relativeEntry_countProbe_memLp (C.amplitude (l 0)) 0) u,
          T (relativeEntry_countAnnihilation S m
            (relativeEntry_countProbe_memLp (C.amplitude (l 2)) 0) v)⟫_ℂ := by
  intro T
  let U := fieldRemove S R (C.amplitude (l 0)) u
  let A (n : ℕ) := relativeEntry_countAnnihilation S n
    (relativeEntry_countProbe_memLp (C.amplitude (l 2)) 0) v
  have hA (m : ℕ) : orderedCount S (m+1) (T (A m)) = T (A m) :=
    fieldMiddleCount_create S (wickVertexCubeModes C l) (fun _ => C.amplitude _)
      (wickVertexCubeModes_pair C l) cap (wickVertexCubeSlot l 1) F hF
      (wickPhysicalRemoval_sector S m _ v)
  have hPair (m : ℕ) : ⟪U, T (A m)⟫_ℂ = ⟪orderedCount S (m+1) U, T (A m)⟫_ℂ := by
    calc
      _ = ⟪U, orderedCount S (m+1) (T (A m))⟫_ℂ := by rw [hA m]
      _ = _ := by
        simpa only [orderedCount_adjoint] using
          (orderedCount S (m+1)).adjoint_inner_right U (T (A m))
  have hRemove : fieldRemove S R (C.amplitude (l 2)) v = ∑ m ∈ Finset.range (R+1), A m := by
    simp only [fieldRemove, sum_apply, A]
  change ⟪U, T (fieldRemove S R (C.amplitude (l 2)) v)⟫_ℂ = _
  rw [hRemove, map_sum, inner_sum, Finset.sum_range_succ, hPair R]
  rw [show orderedCount S (R+1) U = 0 by
    dsimp only [U]
    rw [fieldRemove_project, ite_eq_right (by omega : ¬ R+1 ≤ R)], inner_zero_left, add_zero]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hLeft : orderedCount S (m+1) U = relativeEntry_countAnnihilation S (m+1)
      (relativeEntry_countProbe_memLp (C.amplitude (l 0)) 0) u := by
    dsimp only [U]
    rw [fieldRemove_project]
    exact ite_eq_left (Nat.succ_le_of_lt (Finset.mem_range.mp hm))
  rw [hPair, hLeft]

private theorem fieldLocalContact_sum_of_low {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) {ħ : ℝ} (hħ : ħ ≠ 0)
    (cap : ℕ) (F : ℕ → ℝ) (hF : ∀ k, cap < k → F k = 0)
    {r R : ℕ} (hR : r+1 ≤ R) (u v : H.E)
    (hLow : u ∈ orderedLow S r ∨ v ∈ orderedLow S r) :
    let T := relativeEntry_countMiddle (wickVertexCubeColumns C l S) cap (wickVertexCubeSlot l 1) F
    (∑' m, wickVertexCubeTranslatedForm C l S ħ m cap F u v) =
      (∫ b, ⟪fieldRemove S R (C.amplitude (l 0)) (fieldLocalInput S ħ b u),
        T (fieldRemove S R (C.amplitude (l 2)) (fieldLocalInput S ħ b v))⟫_ℂ) /
        ((2 * Real.pi)^3 : ℝ) := by
  intro T
  let L (m : ℕ) (b : Space3) := relativeEntry_countAnnihilation S (m+1)
    (relativeEntry_countProbe_memLp (C.amplitude (l 0)) 0) (fieldLocalInput S ħ b u)
  let B (m : ℕ) (b : Space3) := relativeEntry_countAnnihilation S m
    (relativeEntry_countProbe_memLp (C.amplitude (l 2)) 0) (fieldLocalInput S ħ b v)
  let Q (m : ℕ) (b : Space3) := ⟪L m b, T (B m b)⟫_ℂ
  have hForm (m : ℕ) : wickVertexCubeTranslatedForm C l S ħ m cap F u v =
      (∫ b, Q m b) / ((2 * Real.pi)^3 : ℝ) := by
    unfold wickVertexCubeTranslatedForm
    simp only [fieldLocalInput_cube_integrand C l S hħ]
    rfl
  have hTail (m : ℕ) (hm : m ∉ Finset.range R) :
      wickVertexCubeTranslatedForm C l S ħ m cap F u v = 0 := by
    have hmR : R ≤ m := Nat.le_of_not_gt (fun h => hm (Finset.mem_range.mpr h))
    have hz (b : Space3) : Q m b = 0 := by
      rcases hLow with hu | hv
      · have hu' := fieldLocalInput_low S hħ b hu
        have hL : L m b = 0 := fieldRemove_block_zero S (by omega : r < 1+(m+1))
          (C.amplitude (l 0)) hu'
        simp only [Q, hL, inner_zero_left]
      · have hv' := fieldLocalInput_low S hħ b hv
        have hB : B m b = 0 := fieldRemove_block_zero S (by omega : r < 1+m)
          (C.amplitude (l 2)) hv'
        simp only [Q, hB, map_zero, inner_zero_right]
    rw [hForm]
    simp only [hz, integral_zero, zero_div]
  have hInt (m : ℕ) : Integrable (Q m) := by
    have hL : MemLp (L m) 2 volume := fieldLocalContact_row_memLp S C (l 0) hħ (m+1) u
    have hB : MemLp (B m) 2 volume := fieldLocalContact_row_memLp S C (l 2) hħ m v
    exact (relativeEntry_countContact_pairing (P := fun _ => T) (norm_nonneg T)
      hL hB (ae_of_all _ fun _ => le_rfl) (T.comp_memLp' hB).aestronglyMeasurable).1
  rw [tsum_eq_sum hTail]
  simp only [hForm]
  rw [← Finset.sum_div, ← integral_finsetSum (Finset.range R) (fun m _ => hInt m)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun b => (fieldLocalContact_pair_count S C l R cap F hF
    (fieldLocalInput S ħ b u) (fieldLocalInput S ħ b v)).symm

/-- On a finite right input, the sum over adjacent counts is the single
translated removal pairing with the unshifted middle creator. -/
theorem fieldLocalContact_sum {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) {ħ : ℝ} (hħ : ħ ≠ 0)
    (cap : ℕ) (F : ℕ → ℝ) (hF : ∀ k, cap < k → F k = 0)
    {r R : ℕ} (hR : r+1 ≤ R) (u v : H.E) (hv : v ∈ orderedLow S r) :
    let T := relativeEntry_countMiddle (wickVertexCubeColumns C l S) cap (wickVertexCubeSlot l 1) F
    (∑' m, wickVertexCubeTranslatedForm C l S ħ m cap F u v) =
      (∫ b, ⟪fieldRemove S R (C.amplitude (l 0)) (fieldLocalInput S ħ b u),
        T (fieldRemove S R (C.amplitude (l 2)) (fieldLocalInput S ħ b v))⟫_ℂ) /
        ((2 * Real.pi)^3 : ℝ) :=
  fieldLocalContact_sum_of_low S C l hħ cap F hF hR u v (Or.inr hv)

/-- The adjoint contact sum interchanges the outer cube labels and uses the
adjoint of the same unshifted middle block. -/
theorem fieldLocalContact_sum_adjoint {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) {ħ : ℝ} (hħ : ħ ≠ 0)
    (cap : ℕ) (F : ℕ → ℝ) (hF : ∀ k, cap < k → F k = 0)
    {r R : ℕ} (hR : r+1 ≤ R) (u v : H.E) (hv : v ∈ orderedLow S r) :
    let T := relativeEntry_countMiddle (wickVertexCubeColumns C l S) cap (wickVertexCubeSlot l 1) F
    star (∑' m, wickVertexCubeTranslatedForm C l S ħ m cap F v u) =
      (∫ b, ⟪fieldRemove S R (C.amplitude (l 2)) (fieldLocalInput S ħ b u),
        T.adjoint (fieldRemove S R (C.amplitude (l 0)) (fieldLocalInput S ħ b v))⟫_ℂ) /
        ((2 * Real.pi)^3 : ℝ) := by
  intro T
  rw [fieldLocalContact_sum_of_low S C l hħ cap F hF hR v u (Or.inl hv)]
  simp only [Complex.star_def, map_div₀, Complex.conj_ofReal, ← integral_conj]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun b => by
    let a := fieldRemove S R (C.amplitude (l 0)) (fieldLocalInput S ħ b v)
    let d := fieldRemove S R (C.amplitude (l 2)) (fieldLocalInput S ħ b u)
    change conj ⟪a, T d⟫_ℂ = ⟪d, T.adjoint a⟫_ℂ
    exact (inner_conj_symm (T d) a).trans (T.adjoint_inner_right d a).symm

end QG.Scalar.Scattering
