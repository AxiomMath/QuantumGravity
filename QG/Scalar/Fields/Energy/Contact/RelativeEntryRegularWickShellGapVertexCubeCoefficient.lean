import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeMode
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubePullback
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesProduct

/-! Grouping the nine cosine indices into the actual three cube modes. -/

noncomputable section

open Set MeasureTheory Filter

namespace QG.Scalar.Fields

open ScalarModel

open private wickShellCosine from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesCosine

set_option maxHeartbeats 1500000

/-- The nine independent coordinates are the three Cartesian coordinates
of each leg, with the leg index first. -/
def wickVertexCubeAxis : Fin 3 × Axis ≃ Fin 9 := finProdFinEquiv

/-- Each Cartesian direction of the same cube has the same physical width. -/
def wickVertexCubeWidths (w : Fin 3 → ℝ) (l : Fin 9) : ℝ :=
  w (wickVertexCubeAxis.symm l).1

/-- The inverse chart on the three independent physical momenta. -/
def wickVertexCubeUnitCoordinates (w : Fin 3 → ℝ) (i : Fin 3 → Axis → ℤ)
    (q : WickVertexMomenta) (l : Fin 9) : ℝ :=
  let p := wickVertexCubeAxis.symm l
  (wickVertexMomenta q p.1) p.2 / w p.1 - i p.1 p.2

/-- The forward chart of the same three physical cubes. -/
def wickVertexCubeChart (w : Fin 3 → ℝ) (i : Fin 3 → Axis → ℤ) (x : Fin 9 → ℝ) :
    WickVertexMomenta :=
  let k (j : Fin 3) : Space3 := WithLp.toLp 2 (fun a : Axis =>
    w j * ((i j a : ℝ) + x (wickVertexCubeAxis (j, a))))
  (k 0, k 1, k 2)

/-- The chart pullback used by the mode and the coefficient evaluates the
original three independent physical momenta exactly. -/
theorem wickVertexCubeChart_inverse {w : Fin 3 → ℝ} (hw : ∀ j, 0 < w j)
    (i : Fin 3 → Axis → ℤ) (q : WickVertexMomenta) :
    wickVertexCubeChart w i (wickVertexCubeUnitCoordinates w i q) = q := by
  have h (j : Fin 3) : WithLp.toLp 2 (fun a : Axis =>
      w j * ((i j a : ℝ) + wickVertexCubeUnitCoordinates w i q (wickVertexCubeAxis (j, a)))) =
        wickVertexMomenta q j := by
    ext a
    simp only [wickVertexCubeUnitCoordinates, Equiv.symm_apply_apply]
    change w j * ((i j a : ℝ) + ((wickVertexMomenta q j) a / w j - i j a)) =
      (wickVertexMomenta q j) a
    field_simp [(hw j).ne']
    ring
  exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

/-- The closed cube used for the cosine coefficients picks out the same
contact rows almost everywhere as the three half-open mode supports. -/
theorem wickVertexCube_contact_closed (w : Fin 3 → ℝ) (i : Fin 3 → Axis → ℤ) (m : ℕ) :
    ∀ᵐ p ∂relativeEntry_wickShellMeasure m,
      (∀ j, wickVertexMomenta (wickVertexContactMomenta p) j ∈ wickVertexHalfOpenCube (w j) (i j)) ↔
      (∀ j, wickVertexMomenta (wickVertexContactMomenta p) j ∈ wickVertexClosedCube (w j) (i j)) := by
  have hAll := ae_all_iff.mpr (fun j : Fin 3 =>
    wickVertexCube_contact_ae (wickVertexHalfOpenCube_ae_closed (w j) (i j)) m)
  filter_upwards [hAll] with p hp
  exact ⟨fun h j => (hp j j).1 (h j), fun h j => (hp j j).2 (h j)⟩

private theorem wickVertexCubeUnitCoordinates_mem {w : Fin 3 → ℝ} (hw : ∀ j, 0 < w j)
    (i : Fin 3 → Axis → ℤ) (q : WickVertexMomenta)
    (h : ∀ j, wickVertexMomenta q j ∈ wickVertexHalfOpenCube (w j) (i j)) (l : Fin 9) :
    wickVertexCubeUnitCoordinates w i q l ∈ Icc (0 : ℝ) 1 := by
  let p := wickVertexCubeAxis.symm l
  obtain ⟨hl, hu⟩ := h p.1 p.2
  constructor
  · change 0 ≤ (wickVertexMomenta q p.1) p.2 / w p.1 - i p.1 p.2
    rw [sub_nonneg, le_div_iff₀ (hw p.1)]
    simpa only [mul_comm] using hl
  · change (wickVertexMomenta q p.1) p.2 / w p.1 - i p.1 p.2 ≤ 1
    rw [sub_le_iff_le_add, div_le_iff₀ (hw p.1)]
    simpa only [add_comm, mul_comm] using hu.le

private theorem wickVertexNormalizedMode_product {d : ℕ}
    (w : Fin d → ℝ) (n : Fin d → ℕ) (x : Fin d → ℝ) :
    relativeEntry_wickShell_normalizedMode w n x =
      ∏ j, ((relativeEntry_wickShellCosineNormal (n j) / Real.sqrt (w j) : ℝ) : ℂ) *
        wickShellCosine (n j) (x j) := by
  simp only [relativeEntry_wickShell_normalizedMode, relativeEntry_wickShell_modeFactor,
    Complex.ofReal_prod, Finset.prod_mul_distrib]

private theorem wickVertexCubeMode_scalar_product (w : Fin 3 → ℝ) (i : Fin 3 → Axis → ℤ)
    (q : WickVertexMomenta) (n : Fin 9 → ℕ) :
    (∏ j, relativeEntry_wickShell_normalizedMode (fun _ : Axis => w j)
      (fun a => n (wickVertexCubeAxis (j, a)))
      (fun a => (wickVertexMomenta q j) a / w j - i j a)) =
    relativeEntry_wickShell_normalizedMode (wickVertexCubeWidths w) n
      (wickVertexCubeUnitCoordinates w i q) := by
  simp only [wickVertexNormalizedMode_product]
  let f (l : Fin 9) : ℂ :=
    ((relativeEntry_wickShellCosineNormal (n l) / Real.sqrt (wickVertexCubeWidths w l) : ℝ) : ℂ) *
      wickShellCosine (n l) (wickVertexCubeUnitCoordinates w i q l)
  calc
    _ = ∏ j : Fin 3, ∏ a : Axis, f (wickVertexCubeAxis (j, a)) := by
      simp only [f, wickVertexCubeWidths, wickVertexCubeUnitCoordinates, Equiv.symm_apply_apply]
    _ = ∏ p : Fin 3 × Axis, f (wickVertexCubeAxis p) := (Fintype.prod_prod_type (fun p : Fin 3 × Axis => f (wickVertexCubeAxis p))).symm
    _ = _ := wickVertexCubeAxis.prod_comp f

/-- Evaluating the three selected one-leg modes on a cube gives exactly the
normalized nine-coordinate cosine multiplied by the three physical frame
components. No coefficient phase is lost on this regrouping. -/
theorem wickVertexCubeMode_product (P : Fin 3 → WickVertexFramePatch) (s t : Fin 3 → ℝ)
    (i : Fin 3 → Axis → ℤ) (spin : Fin 3 → Option Bool) (b : Fin 3 → Component)
    (q : WickVertexMomenta) (n : Fin 9 → ℕ)
    (h : ∀ j, wickVertexMomenta q j ∈ wickVertexHalfOpenCube (s j * t j) (i j)) :
    (∏ j, wickVertexCubeMode (P j) (s j) (t j) (i j) (spin j)
      (fun a => n (wickVertexCubeAxis (j, a))) (wickVertexMomenta q j) (b j)) =
      relativeEntry_wickShell_normalizedMode (wickVertexCubeWidths (fun j => s j * t j)) n
        (wickVertexCubeUnitCoordinates (fun j => s j * t j) i q) *
      ∏ j, wickVertexCubePatchFibre (P j) (spin j) ((s j)⁻¹ • wickVertexMomenta q j) (b j) := by
  classical
  simp only [wickVertexCubeMode, indicator_of_mem (h _), Pi.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, wickVertexCubeMode_scalar_product]

/-- A summable nine-index coefficient reconstructs the exact framed symbol
on the physical cube product, with the three normalized modes grouped as
in the Wick row. This equality is pointwise on the owning half-open cells. -/
theorem wickVertexCubeMode_reconstruct
    (P : Fin 3 → WickVertexFramePatch) (s t : Fin 3 → ℝ)
    (i : Fin 3 → Axis → ℤ) (spin : Fin 3 → Option Bool) (b : Fin 3 → Component)
    (q : WickVertexMomenta) (F : (Fin 9 → ℝ) → ℂ)
    (hF : Continuous F) (hC : Summable fun n => ‖relativeEntry_wickShellCubeCoeff F n‖)
    (hw : ∀ j, 0 < s j * t j)
    (h : ∀ j, wickVertexMomenta q j ∈ wickVertexHalfOpenCube (s j * t j) (i j)) :
    HasSum (fun n : Fin 9 → ℕ =>
      relativeEntry_wickShell_normalizedCoeff (wickVertexCubeWidths (fun j => s j * t j)) F n *
        ∏ j, wickVertexCubeMode (P j) (s j) (t j) (i j) (spin j)
          (fun a => n (wickVertexCubeAxis (j, a))) (wickVertexMomenta q j) (b j))
      (F (wickVertexCubeUnitCoordinates (fun j => s j * t j) i q) *
        ∏ j, wickVertexCubePatchFibre (P j) (spin j) ((s j)⁻¹ • wickVertexMomenta q j) (b j)) := by
  let x := wickVertexCubeUnitCoordinates (fun j => s j * t j) i q
  let w := wickVertexCubeWidths (fun j => s j * t j)
  let v := ∏ j, wickVertexCubePatchFibre (P j) (spin j) ((s j)⁻¹ • wickVertexMomenta q j) (b j)
  have hsum := (relativeEntry_wickShellCube_reconstruct F hF hC x
    (wickVertexCubeUnitCoordinates_mem hw i q h)).mul_right v
  apply hsum.congr_fun
  intro n
  rw [wickVertexCubeMode_product P s t i spin b q n h]
  change relativeEntry_wickShell_normalizedCoeff w F n *
    (relativeEntry_wickShell_normalizedMode w n x * v) = _
  rw [← mul_assoc, relativeEntry_wickShell_normalizedTerm w (fun j => hw _) F n x]

end QG.Scalar.Fields
