import QG.Scalar.Measurements.NullFaces.Operators.FaceCombinedEnergy
import QG.Scalar.Fields.Occupation.LocalizerSum
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! Inclusion and transport of energy cuts in a genuine tensor split. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Recognition QG.Witness

variable {H K Y : Hilbert}

theorem faceProjection_fixed_ae (A : Spectrum H) {E : Set ℝ} (hE : MeasurableSet E) (v : H.E) :
    A.P E v = v ↔ ∀ᵐ x ∂A.law v, x ∈ E := by
  constructor
  · intro hv
    rw [ae_iff]
    apply (lawZero A hE.compl v).mpr
    have he : A.P ∅ v = 0 := (lawZero A MeasurableSet.empty v).mp (measure_empty (μ := A.law v))
    calc
      A.P Eᶜ v = A.P Eᶜ (A.P E v) := congrArg (A.P Eᶜ) hv.symm
      _ = A.P (Eᶜ ∩ E) v := DFunLike.congr_fun (A.inter Eᶜ E hE.compl hE).symm v
      _ = 0 := by rwa [compl_inter_self]
  · exact projectionFixed A hE

theorem faceSpectrum_same_wave_law {A B : Spectrum H}
    (h : ∀ t v, A.bounded (wave t) v = B.bounded (wave t) v) (v : H.E) :
    A.law v = B.law v := by
  let := A.finite v
  let := B.finite v
  apply Measure.ext_of_charFun
  ext t
  rw [← waveChar, ← waveChar, ← boundedDiag A (waveBB t), ← boundedDiag B (waveBB t), h]

theorem faceProjection_eq_of_wave {A B : Spectrum H}
    (h : ∀ t v, A.bounded (wave t) v = B.bounded (wave t) v) {E : Set ℝ}
    (hE : MeasurableSet E) (v : H.E) : A.P E v = B.P E v := by
  have hh := transferBounded (B := B) (L := A) (U := LinearIsometryEquiv.refl ℂ H.E)
    (fun v => faceSpectrum_same_wave_law h v) (indBB hE) v
  change A.bounded _ v = B.bounded _ v at hh
  rwa [boundedInd A hE, boundedInd B hE] at hh

theorem faceCombined_ae_mem {A : Spectrum H} {B : Spectrum K} {x : H.E} {y : K.E}
    {E : Set ℝ} (hE : MeasurableSet E) (h : ∀ᵐ a ∂A.law x, ∀ᵐ b ∂B.law y, a + b ∈ E) :
    ∀ᵐ z ∂faceCombinedLaw A B x y, z ∈ E := by
  let := A.finite x
  let := B.finite y
  have hm : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
  change ∀ᵐ z ∂Measure.map (fun p : ℝ × ℝ => p.1 + p.2) ((A.law x).prod (B.law y)), z ∈ E
  rw [ae_map_iff (μ := (A.law x).prod (B.law y)) hm.aemeasurable
    (show MeasurableSet {z : ℝ | z ∈ E} from hE)]
  exact (Measure.ae_prod_iff_ae_ae (hm hE)).mpr h

private theorem faceProjection_sub_supported (A : Spectrum H) {E : Set ℝ} (hE : MeasurableSet E)
    (v : H.E) : ∀ᵐ x ∂A.law (v - A.P E v), x ∈ Eᶜ := by
  rw [ae_iff]
  change A.law (v - A.P E v) Eᶜᶜ = 0
  rw [compl_compl]
  apply (lawZero A hE _).mpr
  have hPP : A.P E * A.P E = A.P E := by simpa using (A.inter E E hE hE).symm
  rw [map_sub, ← mul_apply_eq_comp, hPP, sub_self]

private theorem faceCombined_cut_factor (J : Split H K Y) (A : Spectrum H) (B : Spectrum K)
    (C : Spectrum Y) (hC : ∀ x y, C.law (J.pair x y) = faceCombinedLaw A B x y)
    (hB : ∀ y, ∀ᵐ b ∂B.law y, 0 ≤ b) (d : ℝ) :
    C.P (Iic d) * J.left.pull (A.P (Iic d)) = C.P (Iic d) := by
  apply onTotal (pairTotal J)
  rintro ⟨x,y⟩
  rw [mul_apply_eq_comp, J.first]
  have hz : C.P (Iic d) (J.pair (x - A.P (Iic d) x) y) = 0 := by
    apply (lawZero C measurableSet_Iic _).mp
    rw [hC]
    have ha := faceProjection_sub_supported A (E := Iic d) measurableSet_Iic x
    have h := faceCombined_ae_mem (hE := measurableSet_Iic.compl)
      (x := x - A.P (Iic d) x) (y := y) (A := A) (B := B) (by
        filter_upwards [ha] with a ha'
        filter_upwards [hB y] with b hb
        exact fun hab => ha' (le_trans (le_add_of_nonneg_right hb) hab))
    rw [ae_iff] at h
    change faceCombinedLaw A B (x - A.P (Iic d) x) y (Iic d)ᶜᶜ = 0 at h
    rwa [compl_compl] at h
  change C.P (Iic d) (pairWith J y (x - A.P (Iic d) x)) = 0 at hz
  rw [map_sub, map_sub, sub_eq_zero] at hz
  exact hz.symm

theorem faceCombined_cut_left (J : Split H K Y) (A : Spectrum H) (B : Spectrum K)
    (C : Spectrum Y) (hC : ∀ x y, C.law (J.pair x y) = faceCombinedLaw A B x y)
    (hB : ∀ y, ∀ᵐ b ∂B.law y, 0 ≤ b) (d : ℝ) (v : Y.E) (hv : C.P (Iic d) v = v) :
    J.left.pull (A.P (Iic d)) v = v := by
  have h := congrArg star (faceCombined_cut_factor J A B C hC hB d)
  rw [star_mul] at h
  simp only [ContinuousLinearMap.star_eq_adjoint] at h
  rw [← pullAdjoint,
    (A.symm _ measurableSet_Iic).adjoint_eq, (C.symm _ measurableSet_Iic).adjoint_eq] at h
  have he := DFunLike.congr_fun h v
  change J.left.pull (A.P (Iic d)) (C.P (Iic d) v) = C.P (Iic d) v at he
  rwa [hv] at he

theorem faceCombined_cut_right (J : Split H K Y) (A : Spectrum H) (B : Spectrum K)
    (C : Spectrum Y) (hC : ∀ x y, C.law (J.pair x y) = faceCombinedLaw A B x y)
    (hA : ∀ x, ∀ᵐ a ∂A.law x, 0 ≤ a) (d : ℝ) (v : Y.E) (hv : C.P (Iic d) v = v) :
    J.right.pull (B.P (Iic d)) v = v := by
  let D := QG.Scalar.Records.swapLegs J
  have hCD (y : K.E) (x : H.E) : C.law (D.pair y x) = faceCombinedLaw B A y x := by
    change C.law (J.pair x y) = _
    let := A.finite x
    let := B.finite y
    have hm : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
    rw [hC, faceCombinedLaw, faceCombinedLaw, ← Measure.prod_swap (μ := A.law x) (ν := B.law y),
      Measure.map_map hm measurable_swap]
    congr 1
    ext p
    exact add_comm _ _
  exact faceCombined_cut_left D B A C hCD hA d v hv

theorem faceProjection_idem (A : Spectrum H) {E : Set ℝ} (hE : MeasurableSet E) (v : H.E) :
    A.P E (A.P E v) = A.P E v := by
  rw [← mul_apply_eq_comp, ← A.inter _ _ hE hE, inter_self]

private theorem faceSplit_left_mul (J : Split H K Y) (A B : Op H) :
    J.left.pull (A * B) = J.left.pull A * J.left.pull B := by
  apply onTotal (pairTotal J)
  rintro ⟨x,y⟩
  simp only [J.first, mul_apply_eq_comp]

private theorem faceSplit_right_mul (J : Split H K Y) (A B : Op K) :
    J.right.pull (A * B) = J.right.pull A * J.right.pull B := by
  apply onTotal (pairTotal J)
  rintro ⟨x,y⟩
  simp only [J.second, mul_apply_eq_comp]

theorem faceSplit_left_fixed (J : Split H K Y) (A B : Op H) (h : ∀ x, B (A x) = A x)
    (v : Y.E) (hv : J.left.pull A v = v) : J.left.pull B v = v := by
  have hMul : B * A = A := by ext x; exact h x
  rw [← hv, ← mul_apply_eq_comp, ← faceSplit_left_mul, hMul]

theorem faceSplit_right_fixed (J : Split H K Y) (A B : Op K) (h : ∀ x, B (A x) = A x)
    (v : Y.E) (hv : J.right.pull A v = v) : J.right.pull B v = v := by
  have hMul : B * A = A := by ext x; exact h x
  rw [← hv, ← mul_apply_eq_comp, ← faceSplit_right_mul, hMul]

theorem faceSplit_right_unit (J : Split H K Y) : J.right.pull 1 = 1 := by
  apply onTotal (pairTotal J)
  rintro ⟨x,y⟩
  rw [J.second, one_apply_eq_self, one_apply_eq_self]

theorem faceCombined_cut_of_factors (J : Split H K Y) (A : Spectrum H) (B : Spectrum K)
    (C : Spectrum Y) (hC : ∀ x y, C.law (J.pair x y) = faceCombinedLaw A B x y)
    {E F G : Set ℝ} (hE : MeasurableSet E) (hF : MeasurableSet F) (hG : MeasurableSet G)
    (hEF : ∀ a ∈ E, ∀ b ∈ F, a + b ∈ G) (v : Y.E)
    (hvE : J.left.pull (A.P E) v = v) (hvF : J.right.pull (B.P F) v = v) : C.P G v = v := by
  let P := J.left.pull (A.P E) * J.right.pull (B.P F)
  have hP : P v = v := by
    dsimp only [P]
    rw [mul_apply_eq_comp, hvF, hvE]
  have hEq : C.P G * P = P := by
    apply onTotal (pairTotal J)
    rintro ⟨x,y⟩
    simp only [P, mul_apply_eq_comp, J.second, J.first]
    apply projectionFixed C hG
    rw [hC]
    apply faceCombined_ae_mem hG
    filter_upwards [(faceProjection_fixed_ae A hE _).mp (faceProjection_idem A hE x)] with a ha
    filter_upwards [(faceProjection_fixed_ae B hF _).mp (faceProjection_idem B hF y)] with b hb
    exact hEF a ha b hb
  have h := DFunLike.congr_fun hEq v
  rwa [mul_apply_eq_comp, hP] at h

private theorem faceSplit_op_eq_of_diag (J : Split H K Y) {A B : Op Y}
    (h : ∀ x y, ⟪J.pair x y, A (J.pair x y)⟫_ℂ = ⟪J.pair x y, B (J.pair x y)⟫_ℂ) :
    A = B := by
  let D := QG.Scalar.Records.swapLegs J
  have hLeft (y : K.E) :
      (pairWith J y).adjoint.comp (A.comp (pairWith J y)) =
        (pairWith J y).adjoint.comp (B.comp (pairWith J y)) := by
    apply operatorDiag
    intro x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    exact h x y
  have hRight (x x' : H.E) :
      (pairWith D x).adjoint.comp (A.comp (pairWith D x')) =
        (pairWith D x).adjoint.comp (B.comp (pairWith D x')) := by
    apply operatorDiag
    intro y
    have hh := congrArg (fun q : H.E => ⟪x, q⟫_ℂ) (DFunLike.congr_fun (hLeft y) x')
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right] at hh ⊢
    exact hh
  have hPair (x x' : H.E) (y y' : K.E) :
      ⟪J.pair x y, A (J.pair x' y')⟫_ℂ = ⟪J.pair x y, B (J.pair x' y')⟫_ℂ := by
    have hh := congrArg (fun q : K.E => ⟪y,q⟫_ℂ) (DFunLike.congr_fun (hRight x x') y')
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right] at hh
    exact hh
  apply onTotal (pairTotal J)
  rintro ⟨x',y'⟩
  exact eqByTotal (pairTotal J) (fun p => hPair p.1 x' p.2 y')

theorem faceCombined_wave_of_law (J : Split H K Y) (A : Spectrum H) (B : Spectrum K)
    (C : Spectrum Y) (hC : ∀ x y, C.law (J.pair x y) = faceCombinedLaw A B x y)
    (t : ℝ) (x : H.E) (y : K.E) :
    C.bounded (wave t) (J.pair x y) =
      J.pair (A.bounded (wave t) x) (B.bounded (wave t) y) := by
  obtain ⟨C', hC', hWave⟩ := faceCombinedEnergy_exists J A B
  have he : C.bounded (wave t) = C'.bounded (wave t) := by
    apply faceSplit_op_eq_of_diag J
    intro v a
    rw [boundedDiag C (waveBB t), boundedDiag C' (waveBB t), hC, hC']
  rw [he, hWave]

end QG.Scalar.Laboratory
