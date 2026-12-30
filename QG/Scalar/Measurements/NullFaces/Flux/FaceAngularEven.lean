import QG.Scalar.Measurements.NullFaces.Flux.FaceAngularTensor
import QG.Scalar.Measurements.NullFaces.Flux.SeedTraceRadial
import QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients

/-! Fourth-power angular bounds for the original pair of regular even coordinates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff Topology NNReal ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b : ℝ} {z : Label} {D : Diamond e b z} {positive : Bool}
  {τ B : ℝ} {χ : Test} {θ : Param}

open scoped Matrix Matrix.Norms.Frobenius
open private seedTrace_screenBlock_smoothAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular
open private highEnergy_a from QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients

private def evenMultiplier (c : Constants) (j : ModeIndex) :=
  polarA c (angular j) / (angular j * (angular j-2))

private theorem evenMultiplier_bound (c : Constants) (j : ModeIndex) :
    ‖evenMultiplier c j‖ ≤ 1 / Real.sqrt c.gamma := by
  by_cases h : 2 ≤ j.degree
  · have ha := highEnergy_a j h
    let u := angular j * (angular j-2)
    have hu : 1 ≤ u := by dsimp [u]; nlinarith
    have hu' : 0 < u := zero_lt_one.trans_le hu
    have hs : Real.sqrt u ≤ u :=
      (Real.sqrt_le_iff.mpr ⟨hu'.le,by nlinarith⟩)
    change ‖Real.sqrt (u/c.gamma) / u‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.sqrt_div hu'.le,div_right_comm]
    exact div_le_div_of_nonneg_right ((div_le_one hu').mpr hs) (Real.sqrt_nonneg _)
  have hl : j.degree = 0 ∨ j.degree = 1 := by omega
  rcases hl with h₀|h₀ <;> norm_num [evenMultiplier,angular,h₀]

private theorem rawEven_coefficients (P : SeedDiamondRawInputs e z τ b)
    {K : FlatFaceRayPoint → Tensor} {E : FlatFaceRayPoint → ℝ}
    (hK : ∀ a ∈ P.U ×ˢ P.S, 0 ≤ a.2 → ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m K (a,n))
    (hE : ∀ r ∈ Icc 0 P.rim, ∀ n : Angle, ∀ m : ℕ, ContDiffAt ℝ m E ((0,r),n.val)) :
    ∃ f g, FaceAngularSmooth P.rim f ∧ FaceAngularSmooth P.rim g ∧
      ∀ (H : Harmonics) (j : ModeIndex) r, r ∈ Icc 0 P.rim →
        seedTraceRawEven P K E H j r =
          ![evenMultiplier c j * faceAngularCoefficient H g j r,faceAngularCoefficient H f j r] := by
  let L (p : ℝ × Space3) : FlatFaceRayPoint := ((0,p.1),p.2)
  let A (p : ℝ × Space3) : Mat3 := p.1^3 • seedTraceScreenBlock P.q K (L p)
  let f (p : ℝ × Space3) := p.1 * E (L p)
  have hL (p : ℝ × Space3) (m : ℕ) : ContDiffAt ℝ m L p :=
    (contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd
  have hA (i j : Axis) : FaceAngularSmooth P.rim (fun p => A p i j) := by
    intro r hr n m
    have ha : ((0:ℝ),r) ∈ P.U ×ˢ P.S := ⟨P.zero_u,P.arc hr⟩
    have h := seedTrace_screenBlock_smoothAt P ha n.val m (hK _ ha hr.1 _ m) i j
    exact (contDiffAt_fst.pow 3).mul (h.comp (g := fun q => seedTraceScreenBlock P.q K q i j)
      (f := L) (r,n.val) (hL _ m))
  have hf : FaceAngularSmooth P.rim f := fun r hr n m =>
    contDiffAt_fst.mul ((hE r hr n m).comp (r,n.val) (hL _ m))
  obtain ⟨g,hg,hg'⟩ := faceAngular_shear (A := A) hA
  refine ⟨f,g,hf,hg,?_⟩
  intro H j r hr
  have hgEq : faceAngularCoefficient H g j r = r^3 * seedTraceAngularShear P K H j r := by
    rw [hg' H j r hr,seedTraceAngularShear,← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun n => by
      simp only [A,L,dot3,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  have hfEq : faceAngularCoefficient H f j r = r * readScalar H j (fun n => E ((0,r),n)) := by
    unfold faceAngularCoefficient readScalar
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun n => mul_assoc _ _ _
  rw [hgEq,hfEq,seedTraceRawEven,evenMultiplier]
  congr 1
  ring

private theorem evenPair_bound {m u v s A B : ℝ} (hs : 0 < s) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hm : ‖m‖ ≤ 1 / Real.sqrt c.gamma) (hu : ‖u‖ ≤ A/s) (hv : ‖v‖ ≤ B/s) :
    ‖(![m*u,v] : Duo)‖ ≤ (1 / Real.sqrt c.gamma * A + B)/s := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · change ‖m*u‖ ≤ _
    rw [norm_mul,add_div,mul_div_assoc]
    exact (mul_le_mul hm hu (norm_nonneg _) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  · change ‖v‖ ≤ _
    rw [add_div]
    exact hv.trans (le_add_of_nonneg_left (by positivity))

/-- Decompose the two coordinates before differentiating. The original derivatives
at the ends are fixed by uniqueness from the closed radial interval. -/
theorem seedTraceRawEven_decay (P : SeedDiamondRawInputs e z τ b)
    {K : FlatFaceRayPoint → Tensor} {E : FlatFaceRayPoint → ℝ}
    (hK : ∀ a ∈ P.U ×ˢ P.S, 0 ≤ a.2 → ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m K (a,n))
    (hE : ∀ r ∈ Icc 0 P.rim, ∀ n : Angle, ∀ m : ℕ, ContDiffAt ℝ m E ((0,r),n.val))
    (H : Harmonics) :
    ∃ M ≥ (0 : ℝ), ∀ j r, r ∈ Icc 0 P.rim →
      ‖seedTraceRawEven P K E H j r‖ ≤ M/((j.degree:ℝ)+1)^4 ∧
      ‖deriv (seedTraceRawEven P K E H j) r‖ ≤ M/((j.degree:ℝ)+1)^4 := by
  obtain ⟨f,g,hf,hg,he⟩ := rawEven_coefficients P hK hE
  obtain ⟨A,hA,hg'⟩ := hg.coefficient_decay H
  obtain ⟨B,hB,hf'⟩ := hf.coefficient_decay H
  refine ⟨1 / Real.sqrt c.gamma * A + B,by positivity,?_⟩
  intro j r hr
  let U := faceAngularCoefficient H g j
  let V := faceAngularCoefficient H f j
  let m := evenMultiplier c j
  have hU : DifferentiableAt ℝ U r := (hg.coefficient_hasDerivAt H j hr).differentiableAt
  have hV : DifferentiableAt ℝ V r := (hf.coefficient_hasDerivAt H j hr).differentiableAt
  have hPair : HasDerivAt (fun s => (![m*U s,V s] : Duo)) ![m*deriv U r,deriv V r] r := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hU.hasDerivAt.const_mul m
    · exact hV.hasDerivAt
  have hd : deriv (seedTraceRawEven P K E H j) r = ![m*deriv U r,deriv V r] := by
    have hWithin : HasDerivWithinAt (seedTraceRawEven P K E H j)
        ![m*deriv U r,deriv V r] (Icc 0 P.rim) r :=
      hPair.hasDerivWithinAt.congr_of_mem (he H j) hr
    have hUnique := uniqueDiffOn_Icc P.rim_pos r hr
    exact ((P.traceRawEven_smoothAt hK hE H j hr 1).differentiableAt_one.hasDerivAt.hasDerivWithinAt.derivWithin
      hUnique).symm.trans (hWithin.derivWithin hUnique)
  rw [he H j r hr,hd]
  have hs : 0 < ((j.degree:ℝ)+1)^4 := by positivity
  exact ⟨evenPair_bound hs hA hB (evenMultiplier_bound c j) (hg' j r hr).1 (hf' j r hr).1,
    evenPair_bound hs hA hB (evenMultiplier_bound c j) (hg' j r hr).2 (hf' j r hr).2⟩

end QG.Scalar.Measurements.Stations
