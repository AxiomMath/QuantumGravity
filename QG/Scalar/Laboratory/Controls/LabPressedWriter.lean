import QG.Scalar.Laboratory.Controls.LabOccupationGate
import QG.Scalar.Laboratory.Controls.StockState

/-! The original occupation writer on the full Hilbert space. The four
live rails encode each letter in disjoint parities. -/

noncomputable section

open Set ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Recognition
open private columnsHilbertSum from QG.Scalar.Laboratory.Controls.StockState

variable {ι : Type}

theorem labPressed_apply_rail (I : Lab.Rails ι) (hI : Lab.live I)
    (l : Lab.Letter) (a : ι → ℕ) (t b : Bool) :
    Lab.pressed I l a (I t b) = 2 * a (I t b) + Lab.bits l t b := by
  have h : ∃ j k, I j k = I t b := ⟨t, b, rfl⟩
  rw [Lab.pressed, dite_eq_left h]
  have e : (h.choose, h.choose_spec.choose) = (t, b) :=
    hI (show Function.uncurry I (h.choose, h.choose_spec.choose) = Function.uncurry I (t, b)
      from h.choose_spec.choose_spec)
  exact congrArg (fun p : Bool × Bool => 2 * a (I t b) + Lab.bits l p.1 p.2) e

theorem labPressed_apply_off_rails (I : Lab.Rails ι)
    (l : Lab.Letter) (a : ι → ℕ) {i : ι} (hi : i ∉ range (Function.uncurry I)) :
    Lab.pressed I l a i = a i := by
  have h : ¬∃ j k, I j k = i := by
    rintro ⟨j, k, rfl⟩
    exact hi (mem_range_self (j, k))
  rw [Lab.pressed, dite_eq_right h]

private theorem labDigit_lt_two (r : Fin 4) (b : Bool) : Lab.digit r b < 2 := by
  have h := r.isLt
  cases b <;> simp only [Lab.digit, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem labDigit_eq {r s : Fin 4}
    (h₀ : Lab.digit r false = Lab.digit s false) (h₁ : Lab.digit r true = Lab.digit s true) : r = s := by
  apply Fin.ext
  simp only [Lab.digit, Bool.false_eq_true, ↓reduceIte] at h₀ h₁
  omega

/-- Each of the four original rail parities reads the corresponding
written bit, independently of the initial occupation. -/
theorem labPressed_parity (I : Lab.Rails ι) (hI : Lab.live I)
    (l : Lab.Letter) (a : ι → ℕ) (t b : Bool) :
    Lab.pressed I l a (I t b) % 2 = Lab.bits l t b := by
  rw [labPressed_apply_rail I hI]
  have h : Lab.bits l t b < 2 := labDigit_lt_two _ _
  omega

/-- The full original output occupation determines both the letter and
the input occupation. -/
theorem labPressed_injective (I : Lab.Rails ι) (hI : Lab.live I) :
    Function.Injective (fun p : Lab.Letter × (ι → ℕ) => Lab.pressed I p.1 p.2) := by
  rintro ⟨l, a⟩ ⟨m, d⟩ h
  change Lab.pressed I l a = Lab.pressed I m d at h
  have hBit (t b : Bool) : Lab.bits l t b = Lab.bits m t b := by
    rw [← labPressed_parity I hI l a t b, ← labPressed_parity I hI m d t b, h]
  have hLetter : l = m := Prod.ext
    (labDigit_eq (hBit false false) (hBit false true))
    (labDigit_eq (hBit true false) (hBit true true))
  subst m
  refine Prod.ext rfl (funext fun i => ?_)
  have he := congrFun h i
  by_cases hi : i ∈ range (Function.uncurry I)
  · obtain ⟨⟨t, b⟩, rfl⟩ := hi
    change Lab.pressed I l a (I t b) = Lab.pressed I l d (I t b) at he
    rw [labPressed_apply_rail I hI, labPressed_apply_rail I hI] at he
    change a (I t b) = d (I t b)
    omega
  · simpa only [labPressed_apply_off_rails I l a hi, labPressed_apply_off_rails I l d hi] using he

/-- Distinct letters give disjoint ranges of occupation indices under
the original writer. -/
theorem labPressed_disjoint_range (I : Lab.Rails ι) (hI : Lab.live I)
    {l m : Lab.Letter} (hlm : l ≠ m) : Disjoint (range (Lab.pressed I l)) (range (Lab.pressed I m)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨a, rfl⟩ ⟨d, hd⟩
  exact hlm (congrArg Prod.fst (labPressed_injective I hI (a₁ := (l, a)) (a₂ := (m, d)) hd.symm))

variable {H : Hilbert} (D : Columns H (ι → ℕ)) (I : Lab.Rails ι) (hI : Lab.live I)

include hI in
private theorem labPressedColumns_orthogonal (l : Lab.Letter) :
    OrthogonalFamily ℂ (fun _ : ι → ℕ => D.rem.E) (fun a => D.V (Lab.pressed I l a)) := by
  have hD : OrthogonalFamily ℂ (fun _ : ι → ℕ => D.rem.E) D.V := D.orthogonal
  exact hD.comp fun a d h =>
    congrArg Prod.snd (labPressed_injective I hI (a₁ := (l, a)) (a₂ := (l, d)) h)

/-- The original pressed writer as a linear isometry on the full
Hilbert space, with the untouched factor preserved. -/
def labPressedWriter (l : Lab.Letter) : Iso H H :=
  (labPressedColumns_orthogonal D I hI l).linearIsometry.comp
    (columnsHilbertSum D).linearIsometryEquiv.toLinearIsometry

theorem labPressedWriter_apply (l : Lab.Letter) (a : ι → ℕ) (v : D.rem.E) :
    labPressedWriter D I hI l (D.V a v) = D.V (Lab.pressed I l a) v := by
  let U := (columnsHilbertSum D).linearIsometryEquiv
  have hU : U (D.V a v) = lp.single 2 a v := by
    apply U.symm.injective
    rw [U.symm_apply_apply, (columnsHilbertSum D).linearIsometryEquiv_symm_apply_single]
  change (labPressedColumns_orthogonal D I hI l).linearIsometry (U (D.V a v)) = _
  rw [hU, OrthogonalFamily.linearIsometry_apply_single]

/-- The original occupation action determines the writer on the entire
Hilbert space. -/
theorem labPressedWriter_unique (l : Lab.Letter) (W : Iso H H)
    (h : ∀ a v, W (D.V a v) = D.V (Lab.pressed I l a) v) :
    W = labPressedWriter D I hI l := by
  have hW : W.toContinuousLinearMap = (labPressedWriter D I hI l).toContinuousLinearMap := by
    apply onTotal (labColumnTotal D)
    rintro ⟨a, v⟩
    exact (h a v).trans (labPressedWriter_apply D I hI l a v).symm
  exact LinearIsometry.ext fun v => DFunLike.congr_fun hW v

/-- The full images of two different writers are orthogonal, including
on arbitrary superpositions of original occupation columns. -/
theorem labPressedWriter_orthogonal :
    OrthogonalFamily ℂ (fun _ : Lab.Letter => H.E) (labPressedWriter D I hI) := by
  intro l m hlm v u
  let L := (labPressedWriter D I hI l).toContinuousLinearMap
  let M := (labPressedWriter D I hI m).toContinuousLinearMap
  have hLM : L.adjoint.comp M = 0 := by
    apply onTotal (labColumnTotal D)
    rintro ⟨d, z⟩
    change L.adjoint (M (D.V d z)) = 0
    apply eqByTotal (labColumnTotal D)
    rintro ⟨a, p⟩
    change ⟪D.V a p, L.adjoint (M (D.V d z))⟫_ℂ = ⟪D.V a p, 0⟫_ℂ
    rw [adjoint_inner_right, inner_zero_right]
    change ⟪labPressedWriter D I hI l (D.V a p), labPressedWriter D I hI m (D.V d z)⟫_ℂ = 0
    rw [labPressedWriter_apply, labPressedWriter_apply]
    have hne : Lab.pressed I l a ≠ Lab.pressed I m d := fun h =>
      Set.disjoint_left.mp (labPressed_disjoint_range I hI hlm) (mem_range_self a) ⟨d, h.symm⟩
    exact D.orthogonal _ _ hne p z
  change ⟪L v, M u⟫_ℂ = 0
  rw [← adjoint_inner_right, show L.adjoint (M u) = 0 from DFunLike.congr_fun hLM u, inner_zero_right]

theorem labPressedWriter_disjoint_range {l m : Lab.Letter} (hlm : l ≠ m) :
    Disjoint (LinearMap.range (labPressedWriter D I hI l).toLinearMap)
      (LinearMap.range (labPressedWriter D I hI m).toLinearMap) := by
  rw [Submodule.disjoint_def]
  rintro z ⟨v, hv⟩ ⟨u, hu⟩
  have h := labPressedWriter_orthogonal D I hI hlm v u
  change ⟪(labPressedWriter D I hI l).toLinearMap v,
    (labPressedWriter D I hI m).toLinearMap u⟫_ℂ = 0 at h
  rw [hv, hu] at h
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp h

end QG.Scalar.Laboratory
