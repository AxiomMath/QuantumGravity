import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickPlanePosition
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCottonInverse

/-! The sequential Cauchy projections with the spectator variable held fixed. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped ComplexConjugate InnerProductSpace
open QG.Scalar.Evaporation.TerminalContractedShell
open QG.Scalar.Evaporation.TerminalCottonInverse (quadrature)

namespace QG.Scalar.Laboratory

open private wick_cis_add from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickOutgoingPhase

private def cauchyNormalization : ℝ := (2 * Real.pi) ^ (-3 / 2 : ℝ)

private theorem cauchyNormalization_sq :
    cauchyNormalization * cauchyNormalization = (2 * Real.pi) ^ (-3 : ℝ) := by
  unfold cauchyNormalization
  rw [← Real.rpow_add (by positivity)]
  norm_num

private def cauchyPhase (q x : Space3) : ℂ := cis (-⟪x, q⟫_ℝ)

private theorem cauchyPhase_norm (q x : Space3) : ‖cauchyPhase q x‖ = 1 := by
  rw [cauchyPhase, cis, Complex.norm_exp]
  simp

private theorem cauchyPhase_neg (q x : Space3) :
    conj (cauchyPhase (-q) x) = cauchyPhase q x := by
  simp [cauchyPhase, cis, ← Complex.exp_conj]

/-- Forward physical Fourier transform in the single active position. -/
def whiteWickCauchyMomentum (f : Space3 → ℂ) (q : Space3) : ℂ :=
  cauchyNormalization • ∫ x, cauchyPhase q x * f x

/-- Reflection acts on the active frequency and conjugates the whole scalar. -/
def whiteWickCauchyQuadrature (b : Bool) (F : Space3 → ℂ) (q : Space3) : ℂ :=
  if b then (Complex.I / 2) * (conj (F (-q)) - F q)
  else (1 / 2) * (F q + conj (F (-q)))

theorem whiteWickCauchyQuadrature_recombine (F : Space3 → ℂ) (q : Space3) :
    whiteWickCauchyQuadrature false F q +
      Complex.I * whiteWickCauchyQuadrature true F q = F q := by
  simp only [whiteWickCauchyQuadrature, Bool.false_eq_true, ite_false, ite_true]
  linear_combination ((conj (F (-q)) - F q) / 2) * Complex.I_sq

theorem whiteWickCauchyQuadrature_reflect (b : Bool) (F : Space3 → ℂ) (q : Space3) :
    conj (whiteWickCauchyQuadrature b F (-q)) = whiteWickCauchyQuadrature b F q := by
  cases b <;> simp [whiteWickCauchyQuadrature, map_ofNat] <;> ring

private theorem cauchyPhase_integrable (q : Space3) {f : Space3 → ℂ} (hf : Integrable f) :
    Integrable (fun x => cauchyPhase q x * f x) := by
  have hC : Continuous (cauchyPhase q) := by unfold cauchyPhase cis; fun_prop
  exact hf.norm.mono' (hC.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun x => by simp [cauchyPhase_norm])

private theorem cauchyMomentum_conj (f : Space3 → ℂ) (q : Space3) :
    whiteWickCauchyMomentum (fun x => conj (f x)) q =
      conj (whiteWickCauchyMomentum f (-q)) := by
  simp only [whiteWickCauchyMomentum, Complex.real_smul, map_mul, Complex.conj_ofReal,
    ← integral_conj]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x => by simp [cauchyPhase_neg])

private theorem cauchyMomentum_mul (f : Space3 → ℂ) (c : ℂ) (q : Space3) :
    whiteWickCauchyMomentum (fun x => c * f x) q = c * whiteWickCauchyMomentum f q := by
  simp only [whiteWickCauchyMomentum, mul_left_comm (cauchyPhase q _), integral_const_mul,
    Complex.real_smul]
  ring

private theorem cauchyMomentum_add {f g : Space3 → ℂ} (hf : Integrable f) (hg : Integrable g)
    (q : Space3) :
    whiteWickCauchyMomentum (f + g) q =
      whiteWickCauchyMomentum f q + whiteWickCauchyMomentum g q := by
  simp only [whiteWickCauchyMomentum, Pi.add_apply, mul_add,
    integral_add (cauchyPhase_integrable q hf) (cauchyPhase_integrable q hg), smul_add]

private theorem cauchyMomentum_sub {f g : Space3 → ℂ} (hf : Integrable f) (hg : Integrable g)
    (q : Space3) :
    whiteWickCauchyMomentum (f - g) q =
      whiteWickCauchyMomentum f q - whiteWickCauchyMomentum g q := by
  simp only [whiteWickCauchyMomentum, Pi.sub_apply, mul_sub,
    integral_sub (cauchyPhase_integrable q hf) (cauchyPhase_integrable q hg), smul_sub]

/-- Fourier transforming the actual real position branch gives exactly
the reflected-conjugated momentum branch of that active slot. -/
theorem whiteWickCauchyMomentum_quadrature (b : Bool) {f : Space3 → ℂ} (hf : Integrable f)
    (q : Space3) :
    whiteWickCauchyMomentum (fun x => (quadrature b (f x) : ℂ)) q =
      whiteWickCauchyQuadrature b (whiteWickCauchyMomentum f) q := by
  have hfc : Integrable (fun x => conj (f x)) := by
    apply hf.norm.mono' (Complex.continuous_conj.aestronglyMeasurable.comp_aemeasurable hf.aemeasurable)
    exact ae_of_all _ fun x => by simp
  cases b
  · have h (x : Space3) : (quadrature false (f x) : ℂ) = (1 / 2) * (f x + conj (f x)) := by
      simp [quadrature, Complex.ext_iff, div_eq_mul_inv, Complex.mul_re, Complex.mul_im]
      ring
    simp_rw [h]
    rw [cauchyMomentum_mul]
    change (1 / 2 : ℂ) * whiteWickCauchyMomentum (f + fun x => conj (f x)) q = _
    rw [cauchyMomentum_add hf hfc, cauchyMomentum_conj]
    rfl
  · have h (x : Space3) :
        (quadrature true (f x) : ℂ) = (Complex.I / 2) * (conj (f x) - f x) := by
      simp [quadrature, Complex.ext_iff, div_eq_mul_inv, Complex.mul_re, Complex.mul_im]
      ring
    simp_rw [h]
    rw [cauchyMomentum_mul]
    change (Complex.I / 2) * whiteWickCauchyMomentum ((fun x => conj (f x)) - f) q = _
    rw [cauchyMomentum_sub hfc hf, cauchyMomentum_conj]
    rfl

/-- Apply both position cuts and real branches in sequence. The first branches
are recombined with the original complex coefficient before the second
real projection is taken. -/
theorem whiteWickCauchySequential_recombine (χ₁ χ₂ : Test) (U : Plane → ℂ)
    (h₁ : ∀ y, Integrable (fun x => (χ₁ x : ℂ) * U (x, y)))
    {q : Plane}
    (h₂ : Integrable (fun y => (χ₂ y : ℂ) *
      whiteWickCauchyMomentum (fun x => (χ₁ x : ℂ) * U (x, y)) q.1)) :
    let A (b : Bool) (y : Space3) := whiteWickCauchyMomentum
      (fun x => ((χ₁ x * quadrature b (U (x, y)) : ℝ) : ℂ)) q.1
    let B (b : Bool) := whiteWickCauchyMomentum (fun y =>
      ((χ₂ y * quadrature b (A false y + Complex.I * A true y) : ℝ) : ℂ)) q.2
    B false + Complex.I * B true =
      whiteWickCauchyMomentum (fun y => (χ₂ y : ℂ) *
        whiteWickCauchyMomentum (fun x => (χ₁ x : ℂ) * U (x, y)) q.1) q.2 := by
  have hMove (r : ℝ) (z : ℂ) (b : Bool) :
      r * quadrature b z = quadrature b ((r : ℂ) * z) := by
    rw [← Complex.real_smul, map_smul, smul_eq_mul]
  dsimp only
  simp_rw [hMove, whiteWickCauchyMomentum_quadrature _ (h₁ _),
    whiteWickCauchyQuadrature_recombine, whiteWickCauchyMomentum_quadrature _ h₂]
  exact whiteWickCauchyQuadrature_recombine _ _

private theorem cauchyPairPhase_integrable {F : Plane → ℂ}
    (hF : Integrable F whiteWickPlaneVolume) (q : Plane) :
    Integrable (fun x => cauchyPhase q.2 x.2 * (cauchyPhase q.1 x.1 * F x))
      whiteWickPlaneVolume := by
  have hC (k : Space3) : Continuous (cauchyPhase k) := by unfold cauchyPhase cis; fun_prop
  exact hF.norm.mono' (((hC q.2).comp continuous_snd).aestronglyMeasurable.mul
    (((hC q.1).comp continuous_fst).aestronglyMeasurable.mul hF.aestronglyMeasurable))
    (ae_of_all _ fun x => by simp [cauchyPhase_norm])

/-- The literal transform in the sealed omitted-pair estimate is the
composition of the two active Cauchy transforms, with the same normalization. -/
theorem whiteWickPlaneMomentum_iterated {F : Plane → ℂ}
    (hF : Integrable F whiteWickPlaneVolume) (q : Plane) :
    whiteWickCauchyMomentum (fun y => whiteWickCauchyMomentum (fun x => F (x, y)) q.1) q.2 =
      whiteWickPlaneMomentum F q := by
  let G (x : Plane) := cauchyPhase q.2 x.2 * (cauchyPhase q.1 x.1 * F x)
  have hG : Integrable G whiteWickPlaneVolume := cauchyPairPhase_integrable hF q
  have hEq (y : Space3) :
      cauchyPhase q.2 y * (cauchyNormalization • (∫ x, cauchyPhase q.1 x * F (x, y))) =
        cauchyNormalization • (∫ x, G (x, y)) := by
    rw [Complex.real_smul, Complex.real_smul, mul_left_comm (cauchyPhase q.2 y),
      ← integral_const_mul]
  unfold whiteWickCauchyMomentum whiteWickPlaneMomentum whiteWickPlanePosition
  simp_rw [hEq]
  rw [integral_smul, smul_smul, ← integral_prod_symm G hG, cauchyNormalization_sq]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  unfold G cauchyPhase
  rw [← mul_assoc, ← wick_cis_add]
  simp only [Prod.fst_neg, Prod.snd_neg, inner_neg_right]
  congr 2
  ring

private theorem cauchyCut_integrable_spectator (χ₁ χ₂ : Test) (U : Plane → ℂ) (q : Space3)
    (hU : Integrable (fun xy => ((χ₁ xy.1 : ℂ) * (χ₂ xy.2 : ℂ)) * U xy)
      whiteWickPlaneVolume) :
    Integrable (fun y => (χ₂ y : ℂ) *
      whiteWickCauchyMomentum (fun x => (χ₁ x : ℂ) * U (x, y)) q) := by
  let G (xy : Plane) := cauchyPhase q xy.1 * (((χ₁ xy.1 : ℂ) * (χ₂ xy.2 : ℂ)) * U xy)
  have hC : Continuous (cauchyPhase q) := by unfold cauchyPhase cis; fun_prop
  have hG : Integrable G whiteWickPlaneVolume := hU.norm.mono'
    ((hC.comp continuous_fst).aestronglyMeasurable.mul hU.aestronglyMeasurable)
    (ae_of_all _ fun x => by simp [G, cauchyPhase_norm])
  have hEq (y : Space3) :
      (χ₂ y : ℂ) * whiteWickCauchyMomentum (fun x => (χ₁ x : ℂ) * U (x, y)) q =
        cauchyNormalization • (∫ x, G (x, y)) := by
    rw [whiteWickCauchyMomentum, Complex.real_smul, Complex.real_smul,
      mul_left_comm (χ₂ y : ℂ), ← integral_const_mul]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp only [G]; ring
  simp_rw [hEq]
  exact hG.integral_prod_right.smul cauchyNormalization

/-- The sequential real reconstruction with the physical masks is exactly
the bilateral forward transform of the cutoff potential. -/
theorem whiteWickCauchySequential_plane (χ₁ χ₂ : Test) (U : Plane → ℂ)
    (h₁ : ∀ y, Integrable (fun x => (χ₁ x : ℂ) * U (x, y)))
    (hU : Integrable (fun xy => ((χ₁ xy.1 : ℂ) * (χ₂ xy.2 : ℂ)) * U xy)
      whiteWickPlaneVolume) (q : Plane) :
    let A (b : Bool) (y : Space3) := whiteWickCauchyMomentum
      (fun x => ((χ₁ x * quadrature b (U (x, y)) : ℝ) : ℂ)) q.1
    let B (b : Bool) := whiteWickCauchyMomentum (fun y =>
      ((χ₂ y * quadrature b (A false y + Complex.I * A true y) : ℝ) : ℂ)) q.2
    B false + Complex.I * B true =
      whiteWickPlaneMomentum (fun x => ((χ₁ x.1 : ℂ) * (χ₂ x.2 : ℂ)) * U x) q := by
  rw [← whiteWickPlaneMomentum_iterated hU q]
  refine (whiteWickCauchySequential_recombine χ₁ χ₂ U h₁
    (cauchyCut_integrable_spectator χ₁ χ₂ U q.1 hU)).trans ?_
  congr 1
  funext y
  rw [← cauchyMomentum_mul]
  congr 1
  funext x
  ring

end QG.Scalar.Laboratory
