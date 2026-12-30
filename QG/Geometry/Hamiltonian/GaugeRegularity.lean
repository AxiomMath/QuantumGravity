import QG.Geometry.Constraints.Covariance
import QG.Geometry.Hamiltonian.PotentialCoeff

/-! Smooth lapse and shift on the same ball of Schwartz labels. A small
spatial translation of the seed stays in the open weighted ball. -/

noncomputable section
open Filter
open scoped Topology Matrix
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

namespace SpatialSimilarity

def translation (x : Space3) : SpatialSimilarity :=
  ⟨LinearIsometryEquiv.refl ℝ Space3, 1, one_pos, x⟩

private theorem translation_R (x : Space3) : (translation x).R = 1 := by
  ext i j
  simp [R, translation, axis, Matrix.one_apply, PiLp.single_apply]

private theorem translation_point (x y : Space3) : (translation x).point y = y + x := by
  change (1 : ℝ)⁻¹ • y + x = _
  rw [inv_one, one_smul]

theorem translate_data {s : ℕ} (x : Space3) (Z : FreeData s) :
    (translation x).rotateData s Z = translateData x Z := by
  apply readData_injective s
  rw [read_rotateData, readData_translate]
  have hl : (translation x).length = 1 := rfl
  simp only [data, mat, translation_R, translation_point, Matrix.transpose_one, Function.comp_def,
    Matrix.mul_one, Matrix.of_apply, hl, inv_one, one_mul]
  rfl

theorem translate_potential {s : ℕ} (x : Space3) (u : Unknown s) :
    (translation x).rotatePotential s u = translatePotential x u := by
  apply readPotential_injective s
  rw [read_rotatePotential, readPotential_translate]
  apply congrArg₂ Potentials.mk
  · funext y
    change (readPotential u).u ((translation x).point y) = (readPotential u).u (y + x)
    rw [translation_point]
  · funext i y
    change (translation x).vector (readPotential u).Y i y = (readPotential u).Y i (y + x)
    rw [vector, vec, translation_R, Matrix.one_mulVec, translation_point]

end SpatialSimilarity

theorem sobValue_of_smooth_orbit {s d m : ℕ} (u : Sob (s+1) d)
    (ho : ContDiffAt ℝ m (fun x => sobShift (s+1) d x u) 0) :
    ContDiff ℝ m (⇑(sobValue s d u)) := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  have h : ContDiffAt ℝ m (fun x : Space3 => -y + x) y := contDiffAt_const.add contDiffAt_id
  have ht := ((sobEval s d y).contDiff.contDiffAt.fun_comp 0 ho)
  rw [← neg_add_cancel y] at ht
  apply (ht.fun_comp y h).congr_of_eventuallyEq
  exact .of_forall fun x => by
    change sobValue s d u x = sobValue s d (sobShift (s+1) d (-y+x) u) y
    rw [sobValue_shift, add_neg_cancel_left]

variable {c : Constants} {z : Label}

theorem ReductionBall.multipliers_smooth (D : ReductionBall c)
    (hz : ‖includeLabel 5 z‖ < D.radius) :
    (∀ m : ℕ, ContDiff ℝ m (multipliers c z).u) ∧
    (∀ i (m : ℕ), ContDiff ℝ m ((multipliers c z).Y i)) ∧
    Tendsto (multipliers c z).u (Bornology.cobounded Space3) (𝓝 0) ∧
    ∀ i, Tendsto ((multipliers c z).Y i) (Bornology.cobounded Space3) (𝓝 0) := by
  let Z := includeLabel 5 z
  let G := einsteinGauge c 5
  have ht : (readData Z).IsTT := by
    rw [show Z = includeLabel 5 z from rfl, readData_include]
    exact fields_tt z
  have hZ : Tendsto (fun x => translateData x Z) (𝓝 0) (𝓝 Z) :=
    (smooth_translateData 5 z 0).continuous.tendsto' 0 Z (translateData_zero _)
  have he : (fun x => translatePotential x (G.correction Z)) =ᶠ[𝓝 0]
      (fun x => G.correction (translateData x Z)) := by
    filter_upwards [hZ.norm.eventually_lt_const hz] with x hx
    have h := ((SpatialSimilarity.translation x).weighted_common D ht hz
      (by rwa [SpatialSimilarity.translate_data])).2.1
    rw [SpatialSimilarity.translate_data, SpatialSimilarity.translate_potential] at h
    exact h.symm
  have ho (m : ℕ) : ContDiffAt ℝ m (fun x => translatePotential x (G.correction Z)) 0 := by
    have hg : ContDiffAt ℝ m G.correction (translateData 0 Z) := by
      rw [translateData_zero]
      exact (D.reduced Z hz ht).lapse_shift.contDiffAt
    exact (hg.fun_comp 0 (smooth_translateData 5 z m).contDiffAt).congr_of_eventuallyEq he
  have hs (m : ℕ) := sobValue_of_smooth_orbit (G.correction Z).1 (ho m).fst
  have hv (i : Axis) (m : ℕ) := sobValue_of_smooth_orbit ((G.correction Z).2 i)
    ((ContinuousLinearMap.proj i).contDiff.contDiffAt.fun_comp 0 (ho m).snd)
  exact ⟨hs, hv, (sobValue_falls _ _ (G.correction Z).1).limit (by decide),
    fun i => (sobValue_falls _ _ ((G.correction Z).2 i)).limit (by decide)⟩

end QG.Geometry
