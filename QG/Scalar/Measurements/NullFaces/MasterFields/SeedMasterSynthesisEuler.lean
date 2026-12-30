import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterSynthesis
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardDifference

/-! Assemble the spacetime Euler equation of the finite physical field
from the equations of its individual harmonic columns on open germs. -/

noncomputable section

open Filter MeasureTheory Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null
open Fields
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
open private original_symm from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b C : ℝ} {χ : Test} {θ : Param} {positive : Bool}
  {P : SeedDiamondRawInputs e z τ b} {hχ : Completion χ} {hz : Seed c χ θ z}
  {D : Diamond e b z} {a : QuotientPoint} {v w : Source}

private theorem seedMaster_fieldEq_sum (D : Diamond e b z) {p : Four} (hp : p.1 ∈ D.slab)
    (I : Finset ModeIndex) (v : ModeIndex → Source)
    (h : ∀ j ∈ I, ContDiffAt ℝ 2 (v j).1 p ∧ ContDiffAt ℝ 2 (v j).2 p ∧
      HasDerivAt (fun a : ℝ => fieldEq c (D.g + a • (v j).1) (D.field + a • (v j).2) p) 0 0) :
    let V := ∑ j ∈ I, v j
    HasDerivAt (fun a : ℝ => fieldEq c (D.g + a • V.1) (D.field + a • V.2) p) 0 0 := by
  classical
  have hOpen : IsOpen ((Prod.fst : Four → ℝ) ⁻¹' D.slab) := D.regular.1.preimage continuous_fst
  have hNear := hOpen.mem_nhds (show p ∈ Prod.fst ⁻¹' D.slab from hp)
  have hg (i j : Index) : ContDiffAt ℝ 2 (fun q => D.g q i j) p :=
    ((wardBackground_smooth D i j).contDiffAt hNear).of_le (by simp)
  have hφ : ContDiffAt ℝ 2 D.field p :=
    ((station_scalar_smooth D).contDiffAt hNear).of_le (by simp)
  have hdet := isUnit_iff_ne_zero.mpr (station_metric_det D p hp).ne
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero]
    exact hasDerivAt_const (0 : ℝ) (fieldEq c D.g D.field p)
  | @insert j I hj ih =>
    obtain ⟨hm,hf,hjEq⟩ := h j (Finset.mem_insert_self _ _)
    have hI (k : ModeIndex) (hk : k ∈ I) := h k (Finset.mem_insert_of_mem hk)
    let W := ∑ k ∈ I, v k
    have hM : ContDiffAt ℝ 2 W.1 p := by
      simp only [W,Prod.fst_sum]
      simpa only [← Finset.sum_apply] using ContDiffAt.sum fun k hk => (hI k hk).1
    have hF : ContDiffAt ℝ 2 W.2 p := by
      simp only [W,Prod.snd_sum]
      simpa only [← Finset.sum_apply] using ContDiffAt.sum fun k hk => (hI k hk).2.1
    have hSum := seedMaster_hasDerivAt_fieldEq_add (U := v j) (V := W)
      hg hφ hdet (original_symm (D := D) p hp) (facePast_originalFieldEq (D := D) hp)
      (contDiffAt_metric_iff.mp hm) hf (contDiffAt_metric_iff.mp hM) hF hjEq (ih hI)
    simpa only [Finset.sum_insert hj,zero_add,W] using hSum

/-- The Cartesian equation is local in all four variables. Finite summation
requires only the active columns at each positive-radius graph sphere. -/
theorem SeedMasterAmplitudeFamily.euler_of_columns
    {s : ℝ} {Y : ModeIndex → QuotientPoint → ℝ} {O : Set QuotientPoint}
    (U : SeedMasterAmplitudeFamily P hχ hz positive s Y)
    (A : SeedMasterAnnularChart P hχ hz positive s O) (H : Harmonics) :
    let d := P.realize hχ hz
    (∀ j ∈ U.modes, ∀ r ∈ Ioo 0 P.rim,
      ∀ᶠ a in 𝓝 (s*(P.rim-r),r), ∀ n : Space3, ‖n‖ = 1 →
        let v := (U.amplitude j).metric P H j
        HasDerivAt (fun t : ℝ => fieldEq c (d.g + t • v.1) (d.field + t • v.2)
          (radialMap P.q a n)) 0 0) →
    ∀ r ∈ Ioo 0 P.rim, ∀ n : Space3, ‖n‖ = 1 →
      let V := U.physical H
      ∀ᶠ q in 𝓝 (radialMap P.q (s*(P.rim-r),r) n),
        HasDerivAt (fun t : ℝ => fieldEq c (d.g + t • V.1) (d.field + t • V.2) q) 0 0 := by
  intro d h r hr n hn V
  refine seedMaster_ray_eventually P hχ hz (A.patch (A.graph r hr).1) ?_ hn
  filter_upwards [U.smoothAt hr,(eventually_all_finset U.modes).mpr (fun j hj => h j hj r hr)]
    with a hU hV ha m hm
  have hDate : (radialMap P.q a m).1 ∈ d.slab := P.date a ⟨ha.1,ha.2.1⟩
  apply seedMaster_fieldEq_sum d hDate U.modes (fun j => (U.amplitude j).metric P H j)
  intro j hj
  obtain ⟨h₁,h₂⟩ := (U.amplitude j).metric_smoothAt P hχ hz H j ha hm (hU j hj)
  exact ⟨h₁.of_le (by simp),h₂.of_le (by simp),hV j hj m hm⟩

end QG.Scalar.Measurements.Stations
