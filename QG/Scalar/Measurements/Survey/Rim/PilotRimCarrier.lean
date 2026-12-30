import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingLiteralTensorFourier
import QG.Approximation.Symbols.Flat

/-! The normalized literal odd TT tensor at a stationary compact site. -/

noncomputable section
open Set Metric QG.ScalarModel
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false

/-- A bump with fixed unit plateau and support in the unit closed ball. -/
def pilotRimBump : ContDiffBump (0 : Space3) := ⟨1/2,1,by norm_num,by norm_num⟩

def pilotRimTest : Test :=
  pilotRimBump.hasCompactSupport.toSchwartzMap pilotRimBump.contDiff

theorem pilotRimTest_zero_off {q : Space3} (hq : q ∉ closedBall (0 : Space3) 1) :
    pilotRimTest q = 0 := by
  exact pilotRimBump.zero_of_le_dist (le_of_not_ge (fun h => hq (mem_closedBall.mpr h)))

theorem pilotRimTest_unit_near (y : Space3) (d : ℝ) :
    (fun q => pilotRimTest (d⁻¹ • (q-y))) =ᶠ[nhds y] fun _ => 1 := by
  have hc : ContinuousAt (fun q : Space3 => d⁻¹ • (q-y)) y := by fun_prop
  have ht := hc.tendsto
  rw [sub_self,smul_zero] at ht
  exact ht.eventually pilotRimBump.eventuallyEq_one

private theorem tensorSite_smul_subset (a : ℝ) (f : TT) :
    tensorSite (a • f) ⊆ tensorSite f := by
  simp only [tensorSite]
  refine iUnion_mono fun i => iUnion_mono fun j => ?_
  apply closure_mono
  intro q hq hZero
  apply hq
  change a * f.val i j q = 0
  rw [show f.val i j q = 0 from hZero,mul_zero]

/-- Flat normalization preserves the physical support and the literal
tensor up to one scalar. -/
theorem exists_pilotRim_normalized (f : TT) (hf : f ≠ 0) :
    ∃ g : TT, ∃ a > (0 : ℝ), g = a • f ∧
      flat (g,0) (g,0) = 1 ∧ tensorSite g ⊆ tensorSite f := by
  let v : Slice := (f,0)
  have hv : v ≠ 0 := fun h => hf (congrArg Prod.fst h)
  have hFlat := Approximation.flat_pos v hv
  let a := (Real.sqrt (flat v v))⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hFlat)
  refine ⟨a • f,a,ha,rfl,?_,tensorSite_smul_subset a f⟩
  have hPair : ((a • f,0) : Slice) = a • v := by
    change (a • f,0) = (a • f,a • (0 : Test))
    rw [smul_zero]
  rw [hPair,Approximation.flat_eq_inner,map_smul,real_inner_smul_left,real_inner_smul_right,
    ← Approximation.flat_eq_inner]
  dsimp only [a]
  rw [← mul_assoc,← pow_two,inv_pow,Real.sq_sqrt hFlat.le,inv_mul_cancel₀ hFlat.ne']

/-- The fixed radial regularization stays outside the physical site. -/
theorem pilotRim_literal_support (χ : ContDiffBump (0 : Space3)) (y p : Space3)
    {d : ℝ} (hd : 0 < d) (K : ℝ) (sine : Bool) (hχ : χ.rOut + d < ‖y‖) :
    ∃ (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y d, χ.rOut < ‖q‖),
      let f := grazingLiteralTT χ pilotRimTest (isCompact_closedBall 0 1)
        (fun _ hq => pilotRimTest_zero_off hq) y p hd K 1 sine hAnn
      tensorSite f ⊆ closedBall y d := by
  have hDist : grazingDilatedSupport (closedBall (0 : Space3) 1) y d ⊆ closedBall y d := by
    rintro q ⟨u,hu,rfl⟩
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_zero_right] using hu) hd.le).trans_eq
      (mul_one _)
  have hAnn (q : Space3) (hq : q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y d) :
      χ.rOut < ‖q‖ := by
    have hRad := (dist_norm_norm_le q y).trans (hDist hq)
    rw [Real.dist_eq,abs_le] at hRad
    linarith only [hRad.1,hχ]
  refine ⟨hAnn,?_⟩
  simp only [tensorSite]
  refine iUnion_subset fun i => iUnion_subset fun j => ?_
  exact (grazingLiteralTT_support χ pilotRimTest (isCompact_closedBall 0 1)
    (fun _ hq => pilotRimTest_zero_off hq) y p hd K 1 sine hAnn i j).trans hDist

end QG.Scalar.Measurements.Stations
