import QG.Scalar.BlackHoles.Records.Outgoing.HousingTensorAssembly
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.NarrowPriceTransfer
import QG.Scalar.BlackHoles.Records.Outgoing.EmptySoftPin

/-! Whole-product graph residuals and localization of the physical housing pin. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition QG.Canonical.BH.Driven
open QG.Scalar.Binding (RapidFixedPriceGraph rapidFixedPriceGraph_iff_physical)

variable {c : Constants} {x : Realized c} {f : Factors x}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {d : Mesh} {R : ℝ} {s₀ : ℕ} {C δ : ℝ} {K L : Hilbert}

/-- The fixed-price estimate on an entire isometrically placed comparison band, expressed
using the mass spectrum of the housing constructor. -/
theorem eventually_housingBareComparison_of_fixedPrice (fixed : Op x.H) (S : Spectrum x.H)
    (h : RapidFixedPriceGraph x fixed S) (N : ℝ) (hN : 0 < N) :
    ∃ A > 0, ∀ᶠ m : ℝ in atTop, ∀ v w : x.H.E,
      fixed v = v → S.P (Icc (m/2) (2*m)) v = v → Graph S.operator v w →
      ∃ y, Graph (housingMassSpectrum x).operator (x.J v) y ∧
        ‖y - x.J w‖ ≤ A * m ^ (-N) * ‖v‖ := by
  obtain ⟨A, hA, hbound⟩ := (rapidFixedPriceGraph_iff_physical x fixed S).mp h N hN
  refine ⟨A, hA, hbound.mono fun m hm v w hf hp hw => ?_⟩
  obtain ⟨y, hy, he⟩ := hm v w hf hp hw
  refine ⟨c.mass⁻¹ • y, (housingMassSpectrum_graph x _ _).mpr ?_, he⟩
  have hm : c.mass ≠ 0 := (Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)).ne'
  simpa only [smul_smul, mul_inv_cancel₀ hm, one_smul] using hy

/-- The occupied pin localization error uses the displacement of the whole input
and of its ideal pin output. Both terms use the same physical localizing unitary. -/
theorem housingPin_localization_bound (U : Unitary x.H x.H) (P : Op x.H) (w : x.H.E) :
    ‖pullOp U P w - P w‖ ≤ ‖P‖ * ‖U w - w‖ + ‖U (P w) - P w‖ := by
  have he : ‖pullOp U P w - P w‖ = ‖P (U w) - U (P w)‖ := by
    rw [← U.norm_map, map_sub]
    change ‖U (U.symm (P (U w))) - U (P w)‖ = _
    rw [U.apply_symm_apply]
  rw [he, ← sub_add_sub_cancel (P (U w)) (P w) (U (P w))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← map_sub]
    exact P.le_opNorm _
  · rw [norm_sub_rev]

/-- A weighted comparison and a pin comparison on one installed Hilbert
product give a single operator defect on the original physical space. -/
theorem exists_housingPlacedDefect_of_weight (V : Iso K x.H) (grid : Between K x.H)
    (P Q : Op x.H) (W : Between K L) {ε B η : ℝ} (hε : 0 ≤ ε) (hB : ‖W‖ ≤ B) (hη : 0 ≤ η)
    (hbudget : ε * B + η ≤ δ)
    (hgraph : ∀ z, ∃ y, Graph (housingMassSpectrum x).operator (V z) y ∧
      ‖y - (grid z - P (V z))‖ ≤ ε * ‖W z‖)
    (hpin : ∀ z, ‖Q (V z) - P (V z)‖ ≤ η * ‖z‖) :
    ∃ D : Op x.H, ‖D‖ ≤ δ ∧ ∀ z,
      Graph (housingMassSpectrum x).operator (V z) (grid z + D (V z) - Q (V z)) := by
  let S := (housingMassSpectrum x).operator
  let y := fun z => (hgraph z).choose
  have hy (z : K.E) : Graph S (V z) (y z) := (hgraph z).choose_spec.1
  have hadd (z t : K.E) : y (z + t) = y z + y t := by
    apply QG.Spectral.graphUnique (hy (z + t))
    rw [map_add]
    exact graphMem.mpr (S.graph.add_mem (graphMem.mp (hy z)) (graphMem.mp (hy t)))
  have hsmul (α : ℂ) (z : K.E) : y (α • z) = α • y z := by
    apply QG.Spectral.graphUnique (hy (α • z))
    rw [map_smul]
    exact graphMem.mpr (S.graph.smul_mem α (graphMem.mp (hy z)))
  let T₀ : K.E →ₗ[ℂ] x.H.E :=
    { toFun := y, map_add' := hadd, map_smul' := hsmul } - grid.toLinearMap +
      Q.toLinearMap.comp V.toLinearMap
  have hres (z : K.E) : ‖T₀ z‖ ≤ (ε * B + η) * ‖z‖ := by
    have he : T₀ z = (y z - (grid z - P (V z))) + (Q (V z) - P (V z)) := by
      change y z - grid z + Q (V z) = _
      abel
    rw [he, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hpin z))
    refine ((hgraph z).choose_spec.2).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((W.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) hε
  let T := T₀.mkContinuous (ε * B + η) hres
  have hT : ‖T‖ ≤ δ := (LinearMap.mkContinuous_norm_le _
    (add_nonneg (mul_nonneg hε ((norm_nonneg _).trans hB)) hη) _).trans hbudget
  let D := T.comp V.toContinuousLinearMap.adjoint
  have hV : ‖V.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact V.norm_toContinuousLinearMap_le
  have hD : ‖D‖ ≤ δ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_left hV (norm_nonneg T)).trans (by simpa only [mul_one] using hT))
  refine ⟨D, hD, fun z => ?_⟩
  have hleft : V.toContinuousLinearMap.adjoint (V z) = z := DFunLike.congr_fun V.adjoint_comp_self z
  change Graph S (V z) (grid z + T (V.toContinuousLinearMap.adjoint (V z)) - Q (V z))
  rw [hleft]
  have he : grid z + T z - Q (V z) = y z := by
    change grid z + (y z - grid z + Q (V z)) - Q (V z) = y z
    abel
  rw [he]
  exact hy z

/-- The graph residual plus the change of the physical pin, on a complete
isometrically placed product. Graph uniqueness provides the common linear map. -/
def housingGraphDefect_of_weight (G : Housing M d R s₀ C δ) {hR : 0 < R}
    (V : Iso K x.H) (grid : Between K x.H) (P : Op x.H)
    (u : LevelIndex d R s₀ → (housingSoftSpace x R d.ζ).E → K.E)
    (hu : ∀ r v, V (u r v) = housingPhysicalColumn G r v)
    (hgrid : ∀ r v, grid (u r v) = housingGridColumn G hR r v)
    (W : Between K L) {ε B η : ℝ} (hε : 0 ≤ ε) (hB : ‖W‖ ≤ B) (hη : 0 ≤ η)
    (hbudget : ε * B + η ≤ δ)
    (hgraph : ∀ z, ∃ y, Graph (housingMassSpectrum x).operator (V z) y ∧
      ‖y - (grid z - P (V z))‖ ≤ ε * ‖W z‖)
    (hpin : ∀ z, ‖G.correction (V z) - P (V z)‖ ≤ η * ‖z‖) : HousingGraphDefect G hR := by
  let E := exists_housingPlacedDefect_of_weight V grid P G.correction W hε hB hη hbudget hgraph hpin
  refine ⟨E.choose, E.choose_spec.1, fun r v => ?_⟩
  rw [← hu r v, ← hgrid r v]
  exact E.choose_spec.2 (u r v)

end QG.Scalar.Records
