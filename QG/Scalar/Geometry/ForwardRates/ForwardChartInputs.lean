import QG.Scalar.Geometry.ForwardRates.ForwardUniformJets
import QG.Scalar.Geometry.MassVariation.MassRaySelectedEntrance
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixLower

/-! The common order-six chart bounds the input jets of the literal slab. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry
open private dirichletWord_value from QG.Scalar.Geometry.MassVariation.MassRaySelectedEntrance
open private radial_chart_word_le_constraintsNorm from QG.Scalar.Geometry.Radial.Evolution.RadialForwardLowerChart

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

theorem forward_chart_auxiliary_jets {K : Set ℝ} {y f : ℝ → Amp} {d : ℝ} {solve : Solver}
    {A : ℕ → ℝ} (hBranch : ∀ s ∈ K, Canonical.BH.onBranch (y s) (solve s (y s)) 6 d A (solve s))
    (hf : ∀ s ∈ K, SmoothEnergy (f s)) (hNear : ∀ s ∈ K, xNorm 6 (f s - y s) < d)
    (q : AuxiliarySlot) :
    UniformSpatialJets K .sup 1 (fun s => auxiliarySlot (solve s (f s)) q) ∧
    ∀ i, UniformSpatialJets K .l2 1 (fun s => partialD (auxiliarySlot (solve s (f s)) q) i) := by
  let F (s : ℝ) := auxiliarySlot (solve s (f s)) q
  have hAt (s : ℝ) (hs : s ∈ K) := (hBranch s hs).2 (f s) (hf s hs) (hNear s hs)
  have hSmooth (s : ℝ) (hs : s ∈ K) :=
    (hAt s hs).1.regular (F s) (auxiliarySlot_mem (solve s (f s)) q) |>.1
  refine ⟨⟨hSmooth, fun l hl => ?_⟩, fun i => ⟨fun s hs m =>
    partialD_smooth (hSmooth s hs (m+1)) i, fun l hl => ?_⟩⟩
  · let R := (Fintype.card (Orders 6) : ℝ) * (Fintype.card (Axis × Axis) : ℝ) * max (A 0) 0
    let L := dirichletValue 3 ∘L dirichletWord (s := 6) l 5 (by omega)
    refine ⟨‖L‖ * R, by dsimp only [R]; positivity, fun s hs x => ?_⟩
    obtain ⟨v,hv,hVal⟩ := radial_chart_auxiliary_representative (s := 4) (by decide)
      (hBranch s hs) (hf s hs) (hNear s hs) q
    have he : (⇑(L v) : Function3) = spatialDerivative (F s) l := by
      change ⇑(dirichletValue 3 (dirichletWord l 5 _ v)) = _
      rw [dirichletWord_value (m := 3) (n := 4), funext hVal]
    change ‖spatialDerivative (F s) l x‖ ≤ ‖L‖ * R
    rw [← he]
    exact ((L v).norm_coe_le_norm x).trans ((L.le_opNorm v).trans
      (mul_le_mul_of_nonneg_left hv L.opNorm_nonneg))
  · refine ⟨max (A 0) 0, le_max_right _ _, fun s hs => ?_⟩
    have hBudget := ((hAt s hs).2.2 (0 : Amp) x_zero (by simp) 0).2
    have he : jetAux (fun t : ℝ => solve s (f s + t • (0 : Amp))) 0 = solve s (f s) := by
      simp only [jetAux, iteratedDeriv_zero, smul_zero, add_zero]
    rw [he] at hBudget
    have h := (radial_chart_word_le_constraintsNorm (j := 6)
      (auxiliarySlot_mem (solve s (f s)) q) (l ++ [i]) (by simp) (by simp; omega)).trans hBudget
    have hLp : MemLp (spatialDerivative (F s) (l ++ [i])) 2 volume :=
      h.trans_lt ENNReal.ofReal_lt_top
    have hNorm : lpNorm (spatialDerivative (F s) (l ++ [i])) 2 volume ≤ max (A 0) 0 := by
      simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal'] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using
      And.intro hLp hNorm

theorem forward_free_position_jets {K : Set ℝ} {f : ℝ → Amp}
    (hf : ∀ s ∈ K, SmoothEnergy (f s))
    {B : ℝ} (hB : 0 ≤ B) (hNorm : ∀ s ∈ K, xNorm 6 (f s) ≤ B)
    (c : Component) :
    UniformSpatialJets K .sup 1 (fun s => position (f s) c) ∧
    ∀ i, UniformSpatialJets K .l2 1 (fun s => partialD (position (f s) c) i) := by
  refine ⟨⟨fun s hs => position_smooth_order (hf s hs) c, fun l hl => ?_⟩,
    fun i => ⟨fun s hs m => partialD_smooth (position_smooth_order (hf s hs) c (m+1)) i, fun l hl => ?_⟩⟩
  · let L := phaseSixPositionDerivativeBounded l (hl.trans (by decide)) c
    refine ⟨‖L‖ * B, by positivity, fun s hs x => ?_⟩
    have he := congrFun (phaseSixPositionDerivativeBounded_value l (hl.trans (by decide)) c (hf s hs)) x
    change L (coordinates 6 (f s)) x = _ at he
    change ‖spatialDerivative (position (f s) c) l x‖ ≤ _
    rw [← he]
    exact ((L _).norm_coe_le_norm x).trans ((L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((coordinates_norm_le_xNorm (hf s hs 6)).trans (hNorm s hs)) L.opNorm_nonneg))
  · refine ⟨2 * B, by positivity, fun s hs => ?_⟩
    have h := radial_position_word_l2 (m := 6) (l ++ [i]) (by simp) (by simp; omega) (hf s hs) c
    have h' := And.intro h.1 (h.2.trans (mul_le_mul_of_nonneg_left (hNorm s hs) (by norm_num)))
    simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using h'

theorem forward_free_velocity_jets {K : Set ℝ} {f : ℝ → Amp}
    (hf : ∀ s ∈ K, SmoothEnergy (f s))
    {B : ℝ} (hB : 0 ≤ B) (hNorm : ∀ s ∈ K, xNorm 6 (f s) ≤ B)
    (c : Component) :
    UniformSpatialJets K .sup 0 (fun s => velocity (f s) c) ∧
    UniformSpatialJets K .l2 1 (fun s => velocity (f s) c) := by
  refine ⟨⟨fun s hs => velocity_smooth_order (hf s hs) c, fun l hl => ?_⟩,
    ⟨fun s hs => velocity_smooth_order (hf s hs) c, fun l hl => ?_⟩⟩
  · let L := phaseSixVelocityDerivativeBounded l (hl.trans (by decide)) c
    refine ⟨‖L‖ * B, by positivity, fun s hs x => ?_⟩
    have he := congrFun (phaseSixVelocityDerivativeBounded_value l (hl.trans (by decide)) c (hf s hs)) x
    change L (coordinates 6 (f s)) x = _ at he
    change ‖spatialDerivative (velocity (f s) c) l x‖ ≤ _
    rw [← he]
    exact ((L _).norm_coe_le_norm x).trans ((L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((coordinates_norm_le_xNorm (hf s hs 6)).trans (hNorm s hs)) L.opNorm_nonneg))
  · refine ⟨2 * B, by positivity, fun s hs => ?_⟩
    have h := radial_velocity_word_l2 (m := 6) l (hl.trans (by decide)) (hf s hs) c
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left (hNorm s hs) (by norm_num))⟩

end QG.Scalar.Geometry.Dirichlet
