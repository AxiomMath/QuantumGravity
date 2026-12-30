import QG.Scalar.Measurements.NullFaces.Operators.FaceRelativeSeries
import QG.Witness.Squares
import QG.Scalar.BlackHoles.Records.Memory.Spectral

/-! Complete spectral frames for a fixed canonical diagonalization. -/

noncomputable section
open InnerProductSpace
open scoped Classical ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory.RelativeVariational

open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records

variable {H : Hilbert}

abbrev Active (r : State H) := {i : ℕ // r.vec i ≠ 0}

def unitColumn (r : State H) (i : Active r) : H.E := NormedSpace.normalize (r.vec i)

theorem unitColumn_orthonormal {r : State H} (hr : ∀ i j, i ≠ j → ⟪r.vec i,r.vec j⟫_ℂ = 0) :
    Orthonormal ℂ (unitColumn r) := by
  refine ⟨fun i => NormedSpace.norm_normalize i.property, fun i j hij => ?_⟩
  have hne : i.val ≠ j.val := fun e => hij (Subtype.ext e)
  simp only [unitColumn, NormedSpace.normalize, ← Complex.coe_smul, inner_smul_left,
    inner_smul_right, hr _ _ hne, mul_zero]

theorem scale_unitColumn (r : State H) (i : Active r) :
    (‖r.vec i‖ : ℂ) • unitColumn r i = r.vec i := by
  rw [Complex.coe_smul, unitColumn, NormedSpace.norm_smul_normalize]

/-- The complete basis retaining each nonzero canonical column. -/
structure FullFrame (r : State H) where
  index : Type
  basis : HilbertBasis index ℂ H.E
  active : Active r ↪ index
  active_apply : ∀ i, basis (active i) = unitColumn r i

theorem fullFrame_exists (r : State H) (hr : ∀ i j, i ≠ j → ⟪r.vec i,r.vec j⟫_ℂ = 0) :
    Nonempty (FullFrame r) := by
  have h := unitColumn_orthonormal hr
  have hinj := h.linearIndependent.injective
  let S : Set H.E := Set.range (unitColumn r)
  let e := Equiv.ofInjective (unitColumn r) hinj
  have hS : Orthonormal ℂ ((↑) : S → H.E) := by
    convert h.comp e.symm e.symm.injective using 1
    ext z
    exact congrArg Subtype.val (e.apply_symm_apply z).symm
  obtain ⟨W,b,hSW,hb⟩ := hS.exists_hilbertBasis_extension
  refine ⟨⟨W, b, ⟨fun i => ⟨unitColumn r i, hSW ⟨i,rfl⟩⟩,
    fun _ _ h' => hinj (congrArg Subtype.val h')⟩, fun i => ?_⟩⟩
  exact congrFun hb _

variable {r : State H}

def FullFrame.weight (F : FullFrame r) : F.index → ℝ :=
  Function.extend F.active (fun i : Active r => wt r i) (fun _ => 0)

theorem FullFrame.weight_active (F : FullFrame r) (i : Active r) :
    F.weight (F.active i) = wt r i :=
  F.active.injective.extend_apply _ _ _

theorem FullFrame.weight_zero (F : FullFrame r) (i : F.index) (hi : i ∉ Set.range F.active) :
    F.weight i = 0 := Function.extend_apply' _ _ _ hi

theorem FullFrame.weight_nonneg (F : FullFrame r) (i : F.index) : 0 ≤ F.weight i := by
  by_cases hi : i ∈ Set.range F.active
  · obtain ⟨a,rfl⟩ := hi
    rw [F.weight_active]
    exact sq_nonneg _
  · rw [F.weight_zero i hi]

theorem FullFrame.weight_pos_iff (F : FullFrame r) (i : F.index) :
    0 < F.weight i ↔ i ∈ Set.range F.active := by
  constructor
  · intro hp
    by_contra hi
    rw [F.weight_zero i hi] at hp
    exact (lt_irrefl 0) hp
  · rintro ⟨a,rfl⟩
    rw [F.weight_active]
    exact pow_pos (norm_pos_iff.mpr a.property) _

theorem tsum_ennreal_embedding {α β : Type*} (e : α ↪ β)
    (f : β → ℝ≥0∞) (hf : ∀ i ∉ Set.range e, f i = 0) :
    (∑' i : β, f i) = ∑' j : α, f (e j) := by
  have h : HasSum (fun j : α => f (e j)) (∑' i : β, f i) :=
    (e.injective.hasSum_iff hf).mpr ENNReal.summable.hasSum
  exact h.tsum_eq.symm

theorem FullFrame.weight_sum (F : FullFrame r) : (∑' i, ENNReal.ofReal (F.weight i)) = 1 := by
  rw [tsum_ennreal_embedding F.active _ (fun i hi => by rw [F.weight_zero i hi, ENNReal.ofReal_zero])]
  simp only [F.weight_active]
  let e : Active r ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  change (∑' j : Active r, ENNReal.ofReal (wt r (e j))) = 1
  rw [← tsum_ennreal_embedding e (fun i => ENNReal.ofReal (wt r i)) (fun i hi => by
    have hv : r.vec i = 0 := by by_contra hn; exact hi ⟨⟨i,hn⟩,rfl⟩
    simp [wt, hv])]
  change (∑' i, ENNReal.ofReal (‖r.vec i‖ ^ 2)) = 1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) r.trace_one.summable,
    r.trace_one.tsum_eq, ENNReal.ofReal_one]

theorem FullFrame.read_spectral (F : FullFrame r) (B : Op H) :
    HasSum (fun i => (F.weight i : ℂ) * ⟪F.basis i, B (F.basis i)⟫_ℂ) (r.read B) := by
  let e : Active r ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hz (i : ℕ) (hi : i ∉ Set.range e) : ⟪r.vec i,B (r.vec i)⟫_ℂ = 0 := by
    have hv : r.vec i = 0 := by by_contra hn; exact hi ⟨⟨i,hn⟩,rfl⟩
    simp [hv]
  have hsum := (e.injective.hasSum_iff hz).mpr (readSum r B)
  have hz' (i : F.index) (hi : i ∉ Set.range F.active) :
      (F.weight i : ℂ) * ⟪F.basis i, B (F.basis i)⟫_ℂ = 0 := by
    rw [F.weight_zero i hi, Complex.ofReal_zero, zero_mul]
  apply (F.active.injective.hasSum_iff hz').mp
  refine hsum.congr_fun fun i => ?_
  symm
  change ⟪r.vec i, B (r.vec i)⟫_ℂ =
    (F.weight (F.active i) : ℂ) * ⟪F.basis (F.active i), B (F.basis (F.active i))⟫_ℂ
  rw [F.weight_active, F.active_apply]
  conv_lhs => rw [← scale_unitColumn r i]
  simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, wt, pow_two]

variable {s : State H}

def overlap (F : FullFrame r) (G : FullFrame s) (i : F.index) (j : G.index) : ℝ :=
  ‖⟪G.basis j,F.basis i⟫_ℂ‖ ^ 2

theorem overlap_nonneg (F : FullFrame r) (G : FullFrame s) (i : F.index) (j : G.index) :
    0 ≤ overlap F G i j := sq_nonneg _

theorem overlap_hasSum_right (F : FullFrame r) (G : FullFrame s) (i : F.index) :
    HasSum (overlap F G i) 1 := by
  change HasSum (fun j => ‖⟪G.basis j,F.basis i⟫_ℂ‖ ^ 2) 1
  simpa only [F.basis.orthonormal.1, one_pow] using basisSquares G.basis (F.basis i)

theorem overlap_hasSum_left (F : FullFrame r) (G : FullFrame s) (j : G.index) :
    HasSum (fun i => overlap F G i j) 1 := by
  simpa only [overlap, norm_inner_symm (G.basis j), G.basis.orthonormal.1, one_pow] using
    basisSquares F.basis (G.basis j)

theorem overlap_weight_sum_left (F : FullFrame r) (G : FullFrame s) :
    (∑' k : F.index × G.index, ENNReal.ofReal (overlap F G k.1 k.2 * F.weight k.1)) = 1 := by
  rw [ENNReal.tsum_prod (f := fun i j => ENNReal.ofReal (overlap F G i j * F.weight i)),
    ← F.weight_sum]
  exact tsum_congr fun i => by
    have h := (overlap_hasSum_right F G i).mul_right (F.weight i)
    simp only [one_mul] at h
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun j => mul_nonneg (overlap_nonneg F G i j) (F.weight_nonneg i)) h.summable, h.tsum_eq]

theorem overlap_weight_sum_right (F : FullFrame r) (G : FullFrame s) :
    (∑' k : F.index × G.index, ENNReal.ofReal (overlap F G k.1 k.2 * G.weight k.2)) = 1 := by
  rw [ENNReal.tsum_prod (f := fun i j => ENNReal.ofReal (overlap F G i j * G.weight j)),
    ENNReal.tsum_comm (f := fun i j => ENNReal.ofReal (overlap F G i j * G.weight j)), ← G.weight_sum]
  exact tsum_congr fun j => by
    have h := (overlap_hasSum_left F G j).mul_right (G.weight j)
    simp only [one_mul] at h
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun i => mul_nonneg (overlap_nonneg F G i j) (G.weight_nonneg j)) h.summable, h.tsum_eq]

theorem crossWeight_right_active (r s : State H) (i : ℕ) (j : Active s) :
    crossWeight r s i j = ‖⟪unitColumn s j, r.vec i⟫_ℂ‖ ^ 2 := by
  have he : ‖⟪s.vec j, r.vec i⟫_ℂ‖ ^ 2 =
      ‖s.vec j‖ ^ 2 * ‖⟪unitColumn s j, r.vec i⟫_ℂ‖ ^ 2 := by
    conv_lhs => rw [← scale_unitColumn s j]
    rw [inner_smul_left, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), mul_pow]
  rw [crossWeight, norm_inner_symm, he, mul_comm, wt, mul_div_cancel_right₀]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr j.property)

theorem crossWeight_active (F : FullFrame r) (G : FullFrame s) (i : Active r) (j : Active s) :
    crossWeight r s i j = overlap F G (F.active i) (G.active j) * F.weight (F.active i) := by
  rw [crossWeight_right_active, F.weight_active, overlap, F.active_apply, G.active_apply]
  conv_lhs => rw [← scale_unitColumn r i]
  rw [inner_smul_right, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    wt, mul_comm]

end QG.Scalar.Laboratory.RelativeVariational
