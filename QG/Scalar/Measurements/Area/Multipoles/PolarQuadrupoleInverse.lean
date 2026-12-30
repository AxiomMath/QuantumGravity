import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleMatchedTrace
import QG.Scalar.Measurements.Area.Multipoles.PolarQuadrupoleRotation
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleModeEnergy
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleAdmission

/-! The explicit polar quadrupole inverse at the certified physical mark. -/

noncomputable section
open Filter Matrix MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped ComplexConjugate ContDiff Matrix Topology

namespace QG.Scalar.Laboratory

open private norm_momentumDirection amplitude_neg_column from QG.Scalar.Measurements.Area.Multipoles.PolarQuadrupoleRotation
open private polarQuadrupole_tensorHarmonic_eq from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleOpticalPlane
open private compact_iteratedDeriv from QG.Scalar.Measurements.Area.Modular.AreaInverse
open private fourierFactor dipole_mark_characteristic_eq from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private dipole_compact_profile from QG.Scalar.Measurements.Area.Multipoles.DipoleAdmission
open private dipoleRadial from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction
open private conj_cis dipole_density_constant dipole_fourier_constant from QG.Scalar.Measurements.Area.Multipoles.DipolePairing
open private oddQuadrupoleDirection oddQuadrupoleLift from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleInverse
open private oddQuadrupolePhysicalWeight_zero from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupolePhysicalWeight

set_option maxHeartbeats 800000

/-- A shape with one of the five canonical polar quadrupole rows. -/
def polarQuadrupoleProfile (j : Fin 5) (g : ℝ → ℝ) : Profile := by
  classical
  exact fun i => if i = polarQuadrupoleMode j then g else 0

theorem smoothList_polarQuadrupoleProfile (j : Fin 5) {I : Band} {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    smoothList (polarQuadrupoleProfile j g) I.range := by
  classical
  have hc := dipole_compact_profile hs
  refine ⟨⟨tsupport g, hc, hs, ?_⟩, ?_, ?_⟩
  · intro i
    by_cases hi : i = polarQuadrupoleMode j <;> simp [polarQuadrupoleProfile, hi]
  · intro i n
    by_cases hi : i = polarQuadrupoleMode j
    · simp only [polarQuadrupoleProfile, hi, ite_true]
      exact hg.of_le (by simp)
    · rw [polarQuadrupoleProfile, ite_eq_right hi]
      exact contDiff_const
  · intro n m
    rw [tsum_eq_single (polarQuadrupoleMode j)]
    · simp only [polarQuadrupoleProfile, ite_true]
      have hi : Integrable (fun r => (iteratedDeriv n g r)^2) := by
        apply ((hg.continuous_iteratedDeriv n (by simp)).pow 2).integrable_of_hasCompactSupport
        simpa only [pow_two] using
          (compact_iteratedDeriv hc n).mul_right (f' := iteratedDeriv n g)
      exact (hi.const_mul ((((polarQuadrupoleMode j).degree : ℝ) + 1)^m)).lintegral_lt_top
    · intro i hi
      simp [polarQuadrupoleProfile, hi]

private def polarQuadrupoleDirection (H : Harmonics) (j : Fin 5) (k : Space3) : Mat3 :=
  tensorHarmonic H (polarQuadrupoleMode j) (‖k‖⁻¹ • k)

private def polarQuadrupoleLift (H : Harmonics) (j : Fin 5) (R : ℝ → ℂ) : Amp :=
  fun k => Sum.elim (fun i => (polarQuadrupoleDirection H j k i.1 i.2 : ℂ) * R ‖k‖)
    (fun _ => 0)

/-- The polar quadrupole amplitude reconstructed at the mark of the original band. -/
def polarQuadrupoleAmplitude (c : Constants) (H : Harmonics) (I : Band) (j : Fin 5)
    (g : ℝ → ℝ) : Amp :=
  polarQuadrupoleLift H j (dipoleRadial c I (transform1 (oddQuadrupoleLine I g)))

/-- The TT coordinates retain the positive phase of the original marked band. -/
theorem polarQuadrupoleAmplitude_tt (c : Constants) (H : Harmonics) (I : Band) (j : Fin 5)
    (g : ℝ → ℝ) (k : Space3) (a b : Axis) :
    polarQuadrupoleAmplitude c H I j g k (tt a b) =
      (tensorHarmonic H (polarQuadrupoleMode j) (‖k‖⁻¹ • k) a b : ℂ) *
        (4 * (Complex.I * cis (‖k‖ * (2 * I.center))) *
          transform1 (oddQuadrupoleLine I g) (2 * ‖k‖) / Real.sqrt (2 * c.hbar * ‖k‖)) :=
  rfl

theorem polarQuadrupoleAmplitude_sc (c : Constants) (H : Harmonics) (I : Band) (j : Fin 5)
    (g : ℝ → ℝ) (k : Space3) :
    polarQuadrupoleAmplitude c H I j g k sc = 0 :=
  rfl

private theorem polarQuadrupole_transformedRow (j : Fin 5) (g : ℝ → ℝ) :
    transformShape (polarQuadrupoleProfile j g) (polarQuadrupoleMode j) = tensorT g := by
  classical
  have hn : (polarQuadrupoleMode j).type ≠ .scalar := by change Species.polar ≠ Species.scalar; decide
  simp only [transformShape, polarQuadrupoleProfile, ite_true, hn, ite_false]

private theorem polarQuadrupole_transformedRow_zero (j : Fin 5) (g : ℝ → ℝ)
    {i : ModeIndex} (hi : i ≠ polarQuadrupoleMode j) :
    transformShape (polarQuadrupoleProfile j g) i = 0 := by
  classical
  have h0 : tensorT (0 : ℝ → ℝ) = 0 := by funext r; simp [tensorT]
  simp [transformShape, polarQuadrupoleProfile, hi, h0]

private theorem polarQuadrupoleMode_eq_iff {i j : Fin 5} : polarQuadrupoleMode i = polarQuadrupoleMode j ↔ i = j := by
  constructor
  · intro h
    exact Fin.ext (congrArg (fun m : ModeIndex => m.component.val) h)
  · exact congrArg polarQuadrupoleMode

private theorem polarQuadrupole_project (H : Harmonics) (j : Fin 5) {n : Space3}
    (hn : ‖n‖ = 1) :
    Project n * tensorHarmonic H (polarQuadrupoleMode j) n =
      tensorHarmonic H (polarQuadrupoleMode j) n := by
  rw [polarQuadrupole_tensorHarmonic_eq, Matrix.mul_smul, project_mul_ttproject n hn]

private theorem rotateLift_entry (k : Space3) (S : Mat3) (R : ℂ) (a b : Axis) :
    (∑ i : Axis, (crossMatrix (‖k‖⁻¹ • k) a i : ℂ) * ((S i b : ℂ) * R)) =
      (((crossMatrix (‖k‖⁻¹ • k) * S) a b : ℝ) : ℂ) * R := by
  simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc]

private theorem rotate_polarQuadrupoleLift (H : Harmonics) (j : Fin 5) (R : ℝ → ℂ) :
    rotateTensorAmplitude (polarQuadrupoleLift H j R) =ᵐ[volume] oddQuadrupoleLift H j R := by
  filter_upwards [(volume : Measure Space3).ae_ne 0] with k hk
  funext a
  rcases a with ⟨a,b⟩ | ⟨⟩
  · let n := ‖k‖⁻¹ • k
    let S := tensorHarmonic H (polarQuadrupoleMode j) n
    let O := tensorHarmonic H (oddQuadrupoleMode j) n
    change (∑ i : Axis, (crossMatrix n a i : ℂ) * ((S i b : ℂ) * R ‖k‖)) = (O a b : ℂ) * R ‖k‖
    rw [rotateLift_entry, ← oddQuadrupole_tensorHarmonic_eq_rotate_polar H j n
      (norm_momentumDirection hk)]
  · rfl

private theorem neg_rotate_oddQuadrupoleLift (H : Harmonics) (j : Fin 5) (R : ℝ → ℂ) :
    -rotateTensorAmplitude (oddQuadrupoleLift H j R) =ᵐ[volume] polarQuadrupoleLift H j R := by
  filter_upwards [(volume : Measure Space3).ae_ne 0] with k hk
  funext a
  rcases a with ⟨a,b⟩ | ⟨⟩
  · let n := ‖k‖⁻¹ • k
    let S := tensorHarmonic H (polarQuadrupoleMode j) n
    let O := tensorHarmonic H (oddQuadrupoleMode j) n
    have hn : ‖n‖ = 1 := norm_momentumDirection hk
    have h : -(crossMatrix n * O) = S := by
      rw [← neg_mul, ← crossMatrix_transpose, show O = crossMatrix n * S from
        oddQuadrupole_tensorHarmonic_eq_rotate_polar H j n hn, ← Matrix.mul_assoc,
        crossMatrix_transpose_mul n hn, polarQuadrupole_project H j hn]
    change -(∑ i : Axis, (crossMatrix n a i : ℂ) * ((O i b : ℂ) * R ‖k‖)) = (S a b : ℂ) * R ‖k‖
    rw [rotateLift_entry, ← neg_mul, ← Complex.ofReal_neg]
    exact congrArg (fun M : Mat3 => (M a b : ℂ) * R ‖k‖) h
  · simp [rotateTensorAmplitude, polarQuadrupoleLift]

private theorem amplitude_congr_column {f g : Amp} (he : f =ᵐ[volume] g) (hf : Amplitude f) :
    Amplitude g :=
  ⟨fun a => (hf.1 a).ae_eq (he.fun_comp fun v => v a),
    (hf.2.and he).mono fun _ ⟨hk,heq⟩ => heq ▸ hk⟩

private theorem polarQuadrupoleLift_amplitude_iff (H : Harmonics) (j : Fin 5) (R : ℝ → ℂ) :
    Amplitude (polarQuadrupoleLift H j R) ↔ Amplitude (oddQuadrupoleLift H j R) :=
  ⟨fun h => amplitude_congr_column (rotate_polarQuadrupoleLift H j R)
      (rotateTensorAmplitude_amplitude h),
    fun h => amplitude_congr_column (neg_rotate_oddQuadrupoleLift H j R)
      (amplitude_neg_column (rotateTensorAmplitude_amplitude h))⟩

theorem polarQuadrupoleAmplitude_amplitude (c : Constants) (H : Harmonics) (I : Band) (j : Fin 5)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ I.range) :
    Amplitude (polarQuadrupoleAmplitude c H I j g) :=
  (polarQuadrupoleLift_amplitude_iff H j _).2 (oddQuadrupoleAmplitude_amplitude c H I j hg hs)

private theorem polarQuadrupoleAmplitude_integrand (c : Constants) (H : Harmonics)
    (I : Band) (j : Fin 5) (z : Amp) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ I.range) {k : Space3} (hk : k ≠ 0) :
    polarQuadrupolePhysicalWeight c H j (2 * I.center) z k * oddQuadrupolePositiveTransform g k =
      (c.hbar : ℂ) * Complex.I *
        conj (∑ i : Component, conj (z k i) * polarQuadrupoleAmplitude c H I j g k i) := by
  let ρ := ‖k‖
  let T := 2 * I.center
  let D : ℂ := Real.sqrt (2 * c.hbar * ρ)
  let F := transform1 (oddQuadrupoleLine I g) (2 * ρ)
  let S := polarQuadrupoleDirection H j k
  let M := ∑ a : Axis, ∑ b : Axis, z k (tt a b) * (S a b : ℂ)
  have hρ : 0 < ρ := norm_pos_iff.mpr hk
  have hc := congrArg Complex.ofReal dipole_fourier_constant
  push_cast at hc
  have hd := congrArg Complex.ofReal (dipole_density_constant c ρ hρ)
  push_cast at hd
  have hL : polarQuadrupolePhysicalWeight c H j T z k * oddQuadrupolePositiveTransform g k =
        4 * ((c.hbar : ℂ) / D) * M * cis (-(ρ*T)) * conj F := by
    rw [polarQuadrupolePhysicalWeight, oddQuadrupolePositiveTransform_eq_line I hg hs,
      dipole_mark_characteristic_eq]
    change (fourierFactor : ℂ) * ((solid.real univ : ℂ) * cis (ρ * (-T))) *
      (Real.sqrt (c.hbar*ρ) / (Real.sqrt 2 * ρ) : ℝ) * M *
      ((Real.sqrt (2 * Real.pi) : ℂ) * conj F) = _
    simp only [Complex.ofReal_div, Complex.ofReal_mul]
    rw [hd, mul_neg]
    calc
      _ = ((fourierFactor : ℂ) * (solid.real univ : ℂ) * Real.sqrt (2 * Real.pi)) *
          ((c.hbar : ℂ) / D) * M * cis (-(ρ*T)) * conj F := by ring
      _ = _ := by rw [hc]
  have hR : conj (∑ i : Component, conj (z k i) * polarQuadrupoleAmplitude c H I j g k i) =
      M * (4 * (-Complex.I * cis (-(ρ*T))) * conj F / D) := by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, map_sum,
      polarQuadrupoleAmplitude, polarQuadrupoleLift, Sum.elim_inl, Sum.elim_inr,
      mul_zero, Finset.sum_const_zero, add_zero, map_mul, starRingEnd_self_apply,
      Complex.conj_ofReal, dipoleRadial, map_div₀, map_ofNat, Complex.conj_I, conj_cis]
    dsimp only [M, S, D, F, T, ρ]
    simp only [Finset.sum_mul, ← mul_assoc, tt]
  rw [hL, hR]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem polarQuadrupoleAmplitude_modeFlux (c : Constants) (H : Harmonics) (I : Band) (j : Fin 5)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ I.range)
    {z : Amp} (hz : Annular z) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U) :
    let flux := fun r => deriv (Canonical.FlatCone.profile c H z U (polarQuadrupoleMode j)) r *
      tensorT g r
    IntegrableOn flux (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), flux r) =
      c.hbar * (pairAmp z (polarQuadrupoleAmplitude c H I j g)).im := by
  intro flux
  obtain ⟨s,t,hs₀,hst,hSupp⟩ := hz.2.2
  let w := polarQuadrupolePhysicalWeight c H j (2 * I.center) z
  have hwSupp (k : Space3) (hk : k ∉ momentumAnnulus s t) : w k = 0 :=
    (oddQuadrupolePhysicalWeight_rotate_eq_polar c H j (2 * I.center) z k).symm.trans
      (oddQuadrupolePhysicalWeight_zero c H j (2 * I.center) (rotateTensorAmplitude z)
        (rotateTensorAmplitude_zero (hSupp k hk)))
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hleft (r : ℝ) (hr : r ≤ I.A) : g r = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => (hs h).1.not_ge hr)
  have hright (r : ℝ) (hr : I.B ≤ r) : g r = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => (hs h).2.not_ge hr)
  obtain ⟨hInt, hFlux⟩ := polarQuadrupoleMatchedFlux_of_annularTrace hz U H j hs₀ hst hSupp
    (polarQuadrupoleProfile_eq_annularTrace hz hU H j hs₀ hSupp) hg.continuous hA hleft hright
  refine ⟨hInt, hFlux.trans ?_⟩
  have hfull : (∫ k in momentumAnnulus s t, w k * oddQuadrupolePositiveTransform g k) =
      ∫ k, w k * oddQuadrupolePositiveTransform g k := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    exact fun k hk => by rw [hwSupp k hk, zero_mul]
  rw [hfull, integral_congr_ae ((volume : Measure Space3).ae_ne 0 |>.mono
    (fun k hk => polarQuadrupoleAmplitude_integrand c H I j z hg hs hk)),
    integral_const_mul, integral_conj]
  simp only [pairAmp, mul_assoc, Complex.mul_re, Complex.mul_im, Complex.conj_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, neg_neg, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero]

private theorem hasSum_polarQuadrupole_flux (c : Constants) (H : Harmonics) (I : Band)
    (j : Fin 5) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ I.range)
    {z : Amp} (hz : Annular z) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U) :
    HasSum (fun i => ∫ r in Ioi 0, deriv (Canonical.FlatCone.profile c H z U i) r *
        transformShape (polarQuadrupoleProfile j g) i r)
      (c.hbar * (pairAmp z (polarQuadrupoleAmplitude c H I j g)).im) := by
  classical
  rw [← (polarQuadrupoleAmplitude_modeFlux c H I j hg hs hz hU).2]
  have h0 : tensorT (0 : ℝ → ℝ) = 0 := by funext r; simp [tensorT]
  have hNot : (polarQuadrupoleMode j).type ≠ .scalar := by change Species.polar ≠ Species.scalar; decide
  simpa only [transformShape, polarQuadrupoleProfile, ite_true,
    hNot, ite_false] using
    (hasSum_single (polarQuadrupoleMode j) (f := fun i => ∫ r in Ioi 0,
      deriv (Canonical.FlatCone.profile c H z U i) r *
        transformShape (polarQuadrupoleProfile j g) i r)
      (fun i hi => by simp [transformShape, polarQuadrupoleProfile, hi, h0]))

/-- The certified inverse has the explicit canonical polar quadrupole column,
with amplitude equality almost everywhere in Lebesgue momentum. -/
theorem polarQuadrupoleAmplitude_inverse_eq {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (j : Fin 5) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    B.test (polarQuadrupoleProfile j g) =ᵐ[volume] polarQuadrupoleAmplitude c H I j g := by
  have hY := smoothList_polarQuadrupoleProfile j hg hs
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by simp)
  apply amplitude_eq_of_annular_im (B.finite _ hY).1 (polarQuadrupoleAmplitude_amplitude c H I j hg₁ hs)
  intro z hz
  obtain ⟨U, hU, hB⟩ := B.duality z hz
  exact mul_left_cancel₀ c.quantum.ne'
    ((hB _ hY).2.unique (hasSum_polarQuadrupole_flux c H I j hg₁ hs hz hU))



end QG.Scalar.Laboratory
