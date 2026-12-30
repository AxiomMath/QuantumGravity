import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphere
import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart

/-! Quotient and sphere derivatives of the separated stereographic components. -/

noncomputable section

open Filter QG.ScalarModel
open QG.ScalarModel.Null (QuotientPoint Harmonics ModeIndex)
open QG.Scalar.Geometry.Gauge (coordinate d4_mul)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private base slopeU slopeR base_d4 dd4 dadd dconst coord_unit stereo stereo_apply
  stereoTangent stereoTangent_apply stereoNum stereoNumD stereographicDenominator
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_directions from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial

set_option autoImplicit false
set_option maxHeartbeats 1100000

theorem seedMasterChart_base_d4 {g : QuotientPoint → ℝ} {p : Four}
    (hg : DifferentiableAt ℝ g (base p)) (i : Index) :
    d4 (fun q => g (base q)) i p = fderiv ℝ g (base p) (flatRicci_directions i) := by
  rw [base_d4 hg]
  fin_cases i <;> simp [slopeU,slopeR,flatRicci_directions]

theorem seedMasterChart_d4_sep {g : QuotientPoint → ℝ} {f : Function4} {p : Four}
    (hg : DifferentiableAt ℝ g (base p)) (hf : DifferentiableAt ℝ f p) (i : Index) :
    d4 (fun q => g (base q) * f q) i p =
      fderiv ℝ g (base p) (flatRicci_directions i) * f p + g (base p) * d4 f i p := by
  have hb : DifferentiableAt ℝ base p :=
    ((coordinate 0).prod (coordinate 1)).differentiableAt
  rw [d4_mul (f := fun q => g (base q)) (hg.comp p hb) hf,seedMasterChart_base_d4 hg]

/-- The outer derivative has index `i` and the inner derivative has index `j`. -/
theorem seedMasterChart_d4d4_sep {g : QuotientPoint → ℝ} {f : Function4} {p : Four}
    (hg : ContDiffAt ℝ 2 g (base p)) (hf : ContDiffAt ℝ 2 f p) (i j : Index) :
    let G (i : Index) (a : QuotientPoint) := fderiv ℝ g a (flatRicci_directions i)
    d4 (d4 (fun q => g (base q) * f q) j) i p =
      fderiv ℝ (G j) (base p) (flatRicci_directions i) * f p +
        G j (base p) * d4 f i p + G i (base p) * d4 f j p +
        g (base p) * d4 (d4 f j) i p := by
  intro G
  have hb : DifferentiableAt ℝ base p :=
    ((coordinate 0).prod (coordinate 1)).differentiableAt
  have hg₀ := hg.differentiableAt two_ne_zero
  have hf₀ := hf.differentiableAt two_ne_zero
  have hg₁ : DifferentiableAt ℝ (G j) (base p) :=
    ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt_one
  have hf₁ : DifferentiableAt ℝ (d4 f j) p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt_one
  have hEq : d4 (fun q => g (base q) * f q) j =ᶠ[𝓝 p]
      fun q => G j (base q) * f q + g (base q) * d4 f j q := by
    have hNear := hb.continuousAt (((hg.eventually (by simp))).mono
      fun _ hq => hq.differentiableAt two_ne_zero)
    filter_upwards [hNear,hf.eventually (by simp)] with q hq hqf
    exact seedMasterChart_d4_sep hq (hqf.differentiableAt two_ne_zero) j
  have hD := congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) hEq.fderiv_eq
  change d4 _ i p = d4 (fun q => G j (base q) * f q + g (base q) * d4 f j q) i p at hD
  rw [hD,dadd (f := fun q => G j (base q) * f q) (g := fun q => g (base q) * d4 f j q)
    ((hg₁.comp p hb).mul hf₀) ((hg₀.comp p hb).mul hf₁),
    seedMasterChart_d4_sep hg₁ hf₀,seedMasterChart_d4_sep hg₀ hf₁]
  exact (add_assoc _ _ _).symm

private theorem seedMasterChart_base_shiftCoord (p : Four) (s : ℝ) {i a : Index}
    (hi : i = 0 ∨ i = 1) (ha : a = 2 ∨ a = 3) :
    coordinate a (p + s • unit4 i) = coordinate a p := by
  rw [map_add,map_smul,coord_unit]
  rcases hi with rfl | rfl <;> rcases ha with rfl | rfl <;> norm_num

private theorem seedMasterChart_stereo_shift (p : Four) (s : ℝ) {i : Index} (hi : i = 0 ∨ i = 1) :
    stereo (p + s • unit4 i) = stereo p ∧
      ∀ a : Index, stereoTangent a (p + s • unit4 i) = stereoTangent a p := by
  have h₂ := seedMasterChart_base_shiftCoord (a := 2) p s hi (.inl rfl)
  have h₃ := seedMasterChart_base_shiftCoord (a := 3) p s hi (.inr rfl)
  refine ⟨?_,fun a => ?_⟩
  · ext k : 1
    rw [stereo_apply,stereo_apply]
    simp only [stereoNum,stereographicDenominator,h₂,h₃]
  · ext k : 1
    rw [stereoTangent_apply,stereoTangent_apply]
    simp only [stereoNum,stereoNumD,stereographicDenominator,h₂,h₃]

private theorem seedMasterChart_d4_zero_of_shift {f : Function4} {i : Index}
    (h : ∀ (q : Four) (s : ℝ), f (q + s • unit4 i) = f q) (p : Four) : d4 f i p = 0 := by
  by_cases hf : DifferentiableAt ℝ f p
  · exact dd4 hf (by simpa only [h] using hasDerivAt_const (0 : ℝ) (f p))
  · rw [d4,fderiv_zero_of_not_differentiableAt hf,_root_.zero_apply]

private theorem seedMasterChart_jets_zero_of_shift {f : Function4} {i : Index}
    (h : ∀ (q : Four) (s : ℝ), f (q + s • unit4 i) = f q) (p : Four) (k : Index) :
    d4 f i p = 0 ∧ d4 (d4 f i) k p = 0 ∧ d4 (d4 f k) i p = 0 := by
  have h₁ := seedMasterChart_d4_zero_of_shift h
  have h₂ : d4 f i = fun _ => 0 := funext h₁
  refine ⟨h₁ p,by rw [h₂,dconst],seedMasterChart_d4_zero_of_shift (fun q s => ?_) p⟩
  have hF : (fun w => f (w + s • unit4 i)) = f := funext fun w => h w s
  unfold d4
  rw [← fderiv_comp_add_right (f := f) (s • unit4 i),hF]

theorem seedMasterSphereScalar_baseJets (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (p : Four) {i : Index} (hi : i = 0 ∨ i = 1) (k : Index) :
    let F := seedMasterSphereScalar H j O
    d4 F i p = 0 ∧ d4 (d4 F i) k p = 0 ∧ d4 (d4 F k) i p = 0 := by
  apply seedMasterChart_jets_zero_of_shift
  intro q s
  rw [seedMasterSphereScalar,seedMasterSphereScalar,(seedMasterChart_stereo_shift q s hi).1]

theorem seedMasterSphereVector_baseJets (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (a : Index) (p : Four) {i : Index} (hi : i = 0 ∨ i = 1) (k : Index) :
    let F := seedMasterSphereVector H j O a
    d4 F i p = 0 ∧ d4 (d4 F i) k p = 0 ∧ d4 (d4 F k) i p = 0 := by
  apply seedMasterChart_jets_zero_of_shift
  intro q s
  obtain ⟨hN,hT⟩ := seedMasterChart_stereo_shift q s hi
  rw [seedMasterSphereVector,seedMasterSphereVector,hN,hT]

theorem seedMasterSphereTensor_baseJets (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (a b : Index) (p : Four) {i : Index}
    (hi : i = 0 ∨ i = 1) (k : Index) :
    let F := seedMasterSphereTensor H j O a b
    d4 F i p = 0 ∧ d4 (d4 F i) k p = 0 ∧ d4 (d4 F k) i p = 0 := by
  apply seedMasterChart_jets_zero_of_shift
  intro q s
  obtain ⟨hN,hT⟩ := seedMasterChart_stereo_shift q s hi
  simp only [seedMasterSphereTensor,flatRicciTensorChart,hN,hT]

end QG.Scalar.Laboratory
