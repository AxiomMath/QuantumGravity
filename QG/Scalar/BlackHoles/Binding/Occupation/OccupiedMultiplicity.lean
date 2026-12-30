import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedCellSpace
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedMagneticTotal
import Mathlib.Analysis.Convex.Integral

/-! Magnetic multiplicities of the original occupied axis. The support
is the exact dyad × stored-frequency band. The scalar action reverses
the signed prompt simultaneously with the physical scalar sign. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open scoped Classical InnerProductSpace ComplexConjugate ENNReal

namespace QG.Scalar.Binding.OccupiedMultiplicity

open OccupiedAxisAction (rotation rotation_continuous sign sign_involutive sign_rotation)
open OccupiedCellSpace (supported mem_supported isClosed_supported rotation_mem_supported sign_mem_supported)
open OccupiedMagnetic (Magnetic Transforms)
open private cellEvent from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReleaseFibre

variable {c : Constants} (x : Realized c) (μ : Measure Front.Fine)
    (hrev : MeasurePreserving Front.reverse μ μ) (a : Cell)

local notation "ν" => μ.prod (volume : Measure ℝ)
local notation "V" => Lp x.H.E 2 ν
local notation "S" => sign x μ hrev
local notation "E₀" => OccupiedMagnetic.entry (rotation x μ) (rotation_continuous x μ)

def scalar (s : Bool) : ℂ := (-1) ^ (if s then 8 else 9 : ℕ)

private theorem sign_entry (l : ℕ) (i k : Magnetic l) (v : V) :
    S (E₀ l i k v) = E₀ l i k (S v) := by
  rw [OccupiedMagnetic.entry_apply, OccupiedMagnetic.entry_apply, map_smul]
  congr 1
  change (S).toLinearIsometry (∫ g, _ ∂vacancySO3Haar) = _
  rw [← (S).toLinearIsometry.integral_comp_comm]
  apply integral_congr_ae
  refine ae_of_all _ fun g => ?_
  change S (MovingSpinCover.descended l g i k • rotation x μ g v) =
    MovingSpinCover.descended l g i k • rotation x μ g (S v)
  rw [map_smul]
  exact congrArg (MovingSpinCover.descended l g i k • ·)
    (DFunLike.congr_fun (sign_rotation x μ hrev g).eq v)

private theorem entry_mem (l : ℕ) (i k : Magnetic l) {v : V}
    (hv : v ∈ supported x μ a) : E₀ l i k v ∈ supported x μ a := by
  rw [OccupiedMagnetic.entry_apply]
  apply Submodule.smul_mem
  apply ((supported x μ a).restrictScalars ℝ).convex.integral_mem
    (isClosed_supported x μ a) _ (OccupiedMagnetic.integrable (rotation x μ)
      (rotation_continuous x μ) l i k v)
  exact ae_of_all _ fun g => (supported x μ a).smul_mem _ (rotation_mem_supported x μ a g hv)

/-- Take one magnetic coordinate in the actual joint eigenspace. -/
def space (s : Bool) (l : ℕ) : Submodule ℂ V where
  carrier := {v | v ∈ supported x μ a ∧ S v = scalar s • v ∧ E₀ l 0 0 v = v}
  zero_mem' := ⟨Submodule.zero_mem _, by simp, by simp⟩
  add_mem' := by
    rintro v w ⟨hv, hv', hv''⟩ ⟨hw, hw', hw''⟩
    exact ⟨Submodule.add_mem _ hv hw, by rw [map_add, hv', hw', smul_add],
      by rw [map_add, hv'', hw'']⟩
  smul_mem' := by
    rintro z v ⟨hv, hv', hv''⟩
    exact ⟨Submodule.smul_mem _ z hv, by rw [map_smul, hv', smul_comm],
      by rw [map_smul, hv'']⟩

theorem mem_space (s : Bool) (l : ℕ) (v : V) :
    v ∈ space x μ hrev a s l ↔
      v ∈ supported x μ a ∧ S v = scalar s • v ∧ E₀ l 0 0 v = v := Iff.rfl

theorem closed (s : Bool) (l : ℕ) : IsClosed (space x μ hrev a s l : Set V) :=
  (isClosed_supported x μ a).inter
    ((isClosed_eq (S).continuous ((continuous_const (y := scalar s)).smul (continuous_id (X := V)))).inter
      (isClosed_eq (E₀ l 0 0).continuous continuous_id))

variable [SFinite μ]

/-- All multiplicities carry the inherited Hilbert structure. -/
abbrev K (s : Bool) (l : ℕ) : Hilbert where
  E := space x μ hrev a s l
  complete := (closed x μ hrev a s l).completeSpace_coe
  separable := by
    let _ : MeasurableSpace.CountablyGenerated (ℕ → ℂ) := inferInstance
    let _ : MeasurableSpace.CountablyGenerated (Bool × (ℕ → ℂ)) :=
      MeasurableSpace.instCountablyGeneratedProd
    let _ : MeasurableSpace.CountablyGenerated Front.Fine :=
      MeasurableSpace.instCountablyGeneratedProd
    let _ : MeasurableSpace.CountablyGenerated (Front.Fine × ℝ) :=
      MeasurableSpace.instCountablyGeneratedProd
    let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
    exact Topology.IsEmbedding.subtypeVal.separableSpace

/-- All magnetic columns use the same multiplicity vector. -/
def W (s : Bool) (l : ℕ) (i : Magnetic l) : (K x μ hrev a s l).E →ₗᵢ[ℂ] V where
  toLinearMap := (E₀ l i 0).toLinearMap.comp (space x μ hrev a s l).subtype
  norm_map' v := by
    change ‖E₀ l i 0 v.val‖ = ‖v.val‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      OccupiedMagnetic.inner_entry, OccupiedMagnetic.multiply, ite_eq_left rfl, v.property.2.2]

theorem support (s : Bool) (l : ℕ) (i : Magnetic l) (v : (K x μ hrev a s l).E) :
    ∀ᵐ e ∂ν, W x μ hrev a s l i v e ≠ 0 → e ∈ cellEvent a :=
  (mem_supported x μ a _).mp (entry_mem x μ a l i 0 v.property.1)

theorem transforms (s : Bool) (l : ℕ) (v : (K x μ hrev a s l).E) :
    Transforms (rotation x μ) (fun i : Magnetic l => W x μ hrev a s l i v) :=
  OccupiedMagnetic.column _ (rotation_continuous x μ) l 0 v.val

theorem eigenvalue (s : Bool) (l : ℕ) (i : Magnetic l) (v : (K x μ hrev a s l).E) :
    S (W x μ hrev a s l i v) = scalar s • W x μ hrev a s l i v := by
  change S (E₀ l i 0 v.val) = scalar s • E₀ l i 0 v.val
  rw [sign_entry, v.property.2.1, map_smul]

omit [SFinite μ] in
private theorem distinct_signs {s t : Bool} (hn : s ≠ t) (v w : V)
    (hv : S v = scalar s • v) (hw : S w = scalar t • w) : ⟪v,w⟫_ℂ = 0 := by
  have h := (S).inner_map_map v w
  rw [hv, hw, inner_smul_left, inner_smul_right] at h
  cases s <;> cases t <;> first | exact (hn rfl).elim | norm_num [scalar] at h
  all_goals linear_combination -h / 2

theorem orthogonal (s : Bool) (l : ℕ) (i : Magnetic l)
    (t : Bool) (k : ℕ) (j : Magnetic k)
    (hne : s ≠ t ∨ l ≠ k ∨ i.val ≠ j.val)
    (v : (K x μ hrev a s l).E) (w : (K x μ hrev a t k).E) :
    ⟪W x μ hrev a s l i v, W x μ hrev a t k j w⟫_ℂ = 0 := by
  rcases hne with hs | h
  · exact distinct_signs x μ hrev hs _ _ (eigenvalue x μ hrev a s l i v)
      (eigenvalue x μ hrev a t k j w)
  change ⟪E₀ l i 0 v.val, E₀ k j 0 w.val⟫_ℂ = 0
  rw [OccupiedMagnetic.inner_entry]
  by_cases he : l = k
  · subst k
    have hij : i ≠ j := fun h' => (h.resolve_left (not_not.mpr rfl)) (congrArg Fin.val h')
    rw [OccupiedMagnetic.multiply, ite_eq_right hij, inner_zero_right]
  · rw [OccupiedMagnetic.multiply_other _ _ he, inner_zero_right]

private def columns : Submodule ℂ V :=
  Submodule.span ℂ {z | ∃ (s : Bool) (l : ℕ) (i : Magnetic l)
    (v : (K x μ hrev a s l).E), W x μ hrev a s l i v = z}

private theorem diagonal_mem {d : V} (hd : d ∈ supported x μ a)
    (l : ℕ) (i : Magnetic l) : E₀ l i i d ∈ columns x μ hrev a := by
  let u := E₀ l 0 i d
  have huv : u ∈ supported x μ a := entry_mem x μ a l 0 i hd
  have hsv := sign_mem_supported x μ a hrev huv
  have hfix : E₀ l 0 0 u = u := by
    unfold u
    rw [OccupiedMagnetic.multiply, ite_eq_left rfl]
  have hsfix : E₀ l 0 0 (S u) = S u := by rw [← sign_entry, hfix]
  have hplus : u + S u ∈ space x μ hrev a true l := by
    refine ⟨Submodule.add_mem _ huv hsv, ?_, ?_⟩
    · rw [map_add, sign_involutive x μ hrev u, add_comm]
      norm_num [scalar]
    · rw [map_add, hfix, hsfix]
  have hminus : u - S u ∈ space x μ hrev a false l := by
    refine ⟨Submodule.sub_mem _ huv hsv, ?_, ?_⟩
    · rw [map_sub, sign_involutive x μ hrev u]
      norm_num [scalar]
    · rw [map_sub, hfix, hsfix]
  have hp : E₀ l i 0 (u + S u) ∈ columns x μ hrev a :=
    Submodule.subset_span ⟨true, l, i, ⟨_, hplus⟩, rfl⟩
  have hm : E₀ l i 0 (u - S u) ∈ columns x μ hrev a :=
    Submodule.subset_span ⟨false, l, i, ⟨_, hminus⟩, rfl⟩
  have h := (columns x μ hrev a).smul_mem ((2 : ℂ)⁻¹)
    ((columns x μ hrev a).add_mem hp hm)
  rw [← map_add, add_add_sub_cancel, ← two_smul ℂ, map_smul,
    inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at h
  unfold u at h
  rwa [OccupiedMagnetic.multiply, ite_eq_left rfl] at h

/-- The columns exhaust every supported section, including all
unprioritized directions and both scalar signs. -/
theorem total (d : V) (hd : ∀ᵐ e ∂ν, d e ≠ 0 → e ∈ cellEvent a) :
    d ∈ closure (Submodule.span ℂ {z | ∃ (s : Bool) (l : ℕ) (i : Magnetic l)
      (v : (K x μ hrev a s l).E), W x μ hrev a s l i v = z} : Set V) :=
  OccupiedMagnetic.mem_closure (rotation x μ) (rotation_continuous x μ)
    (columns x μ hrev a) d (diagonal_mem x μ hrev a ((mem_supported x μ a d).mpr hd))

end QG.Scalar.Binding.OccupiedMultiplicity
