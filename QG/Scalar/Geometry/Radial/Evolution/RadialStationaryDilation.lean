import QG.Scalar.Geometry.Dirichlet.DilationFourierEnvelope
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
import QG.Scalar.Geometry.Dirichlet.Descent

/-! Physical dilation on the unsourced canonical stationary equations. -/

noncomputable section
open MeasureTheory Filter Matrix
open scoped Topology ComplexConjugate InnerProductSpace

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical
open QG.Canonical.BH.FractionSymbol (scalar)
open QG.ScalarModel.BH (units)

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 2048

open private inverseReal_of_dilate from QG.Scalar.Geometry.Dirichlet.DilationFourierEnvelope
open private native_scalar_energy scalarAmp_toEnergy_eq_ae dilate_fourier_bound
  from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification

/-- Energy coordinates for the native amplitude under a positive spatial dilation. -/
def dilatedEnergy (L : ℝ) (y : Amp) : Amp := fun k i => (L : ℂ) ^ 2 * y (L • k) i

private theorem realMate_dilatedEnergy (L : ℝ) (y : Amp) (k : Space3) (i : Component) :
    realMate (dilatedEnergy L y) k i = (L : ℂ) ^ 2 * realMate y (L • k) i := by
  simp [realMate, dilatedEnergy, smul_neg]

private theorem inverseReal_scale (b : ℝ) (f : Space3 → ℂ) (x : Space3) :
    inverseReal (fun k => (b : ℂ) * f k) x = b * inverseReal f x := by
  unfold inverseReal
  have he : (fun k : Space3 => cis ⟪k, x⟫_ℝ * ((b : ℂ) * f k)) =
      fun k => (b : ℂ) * (cis ⟪k, x⟫_ℝ * f k) := funext fun k => by ring
  rw [he, integral_const_mul, Complex.re_ofReal_mul]
  ring

theorem dilatedEnergy_position {L : ℝ} (hL : 0 < L) (y : Amp) (i : Component) (x : Space3) :
    position (dilatedEnergy L y) i x = position y i (L⁻¹ • x) := by
  let S (k : Space3) := (y k i + realMate y k i) / (Real.sqrt 2 * ‖k‖ : ℝ)
  have he (k : Space3) :
      (dilatedEnergy L y k i + realMate (dilatedEnergy L y) k i) /
        (Real.sqrt 2 * ‖k‖ : ℝ) = (L : ℂ) * ((L : ℂ)^2 * S (L • k)) := by
    simp only [dilatedEnergy, realMate_dilatedEnergy, ← mul_add, S, norm_smul,
      Real.norm_of_nonneg hL.le, Complex.ofReal_mul]
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    by_cases hk : k = 0
    · simp [hk]
    · have hkn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
      have hs : (↑(Real.sqrt 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      field_simp
  unfold position
  simp_rw [he]
  rw [inverseReal_scale, inverseReal_of_dilate S hL x, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

theorem dilatedEnergy_velocity {L : ℝ} (hL : 0 < L) (y : Amp) (i : Component) (x : Space3) :
    velocity (dilatedEnergy L y) i x = L⁻¹ * velocity y i (L⁻¹ • x) := by
  let S (k : Space3) := -Complex.I * (y k i - realMate y k i) / Real.sqrt 2
  have he (k : Space3) :
      -Complex.I * (dilatedEnergy L y k i - realMate (dilatedEnergy L y) k i) /
        Real.sqrt 2 = (L : ℂ)^2 * S (L • k) := by
    simp only [dilatedEnergy, realMate_dilatedEnergy, S]
    ring
  unfold velocity
  simp_rw [he]
  exact inverseReal_of_dilate S hL x

theorem native_scalarEnergy_eq_dilated {L : ℝ} (hL : 0 < L) {y : Amp} (hy : ScalarOnly y) :
    toEnergy units (scalar (L • dilate L (toAmp units y))) =ᵐ[volume] dilatedEnergy L y := by
  rw [native_scalar_energy _ hL]
  have h := scalarAmp_toEnergy_eq_ae hy
  have hp := (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae h
  filter_upwards [hp] with k hk
  change toEnergy units (scalar (toAmp units y)) (L • k) = y (L • k) at hk
  funext i
  simp only [Pi.smul_apply, dilate, hk, dilatedEnergy, Complex.real_smul]
  have hpow : Real.sqrt L * L ^ (3/2 : ℝ) = L ^ (2 : ℕ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL, show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, Real.rpow_two]
  rw [← mul_assoc, ← Complex.ofReal_mul, hpow, Complex.ofReal_pow]

/-- The scalar potentials and both spatial vector potentials are pulled
back with the inverse spatial scale. The vectors carry no additional
length factor because their spatial derivatives already scale. -/
def dilatedAux (L : ℝ) (a : Aux) : Aux :=
  (((fun x => a.1.1 (L⁻¹ • x)), fun i x => a.1.2 i (L⁻¹ • x)),
    (fun x => a.2.1 (L⁻¹ • x)), fun i x => a.2.2 i (L⁻¹ • x))

private theorem partialD_dilation (b : ℝ) (f : Function3) (i : Axis) :
    partialD (fun x => f (b • x)) i = fun x => b * partialD f i (b • x) := by
  funext x
  simp only [partialD, fderiv_comp_smul, _root_.smul_apply, smul_eq_mul]

private theorem metric_dilation {L : ℝ} (hL : 0 < L) (c : Constants) (y : Amp) (a : Aux) :
    spatialMetric c (dilatedEnergy L y) (dilatedAux L a) =
      fun x => spatialMetric c y a (L⁻¹ • x) := by
  funext x
  simp only [spatialMetric, dilatedAux, dilatedEnergy_position hL]

private theorem momentum_dilation {L : ℝ} (hL : 0 < L) (c : Constants) (y : Amp) (a : Aux) :
    spatialMomentum c (dilatedEnergy L y) (dilatedAux L a) =
      fun x => L⁻¹ • spatialMomentum c y a (L⁻¹ • x) := by
  ext x i j
  simp only [spatialMomentum, dilatedAux, Matrix.of_apply, partialD_dilation, Matrix.smul_apply,
    smul_eq_mul, dilatedEnergy_velocity hL, ← Finset.mul_sum]
  ring

private theorem gamma_dilation (b : ℝ) (h : Metric3) (i j k : Axis) (x : Space3) :
    gamma3 (fun z => h (b • z)) x i j k = b * gamma3 h (b • x) i j k := by
  have hD (a d j : Axis) : partialD (fun y => h (b • y) a d) j x =
      b * partialD (fun y => h y a d) j (b • x) :=
    congrFun (partialD_dilation b (fun y => h y a d) j) x
  simp only [gamma3, hD]
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

private theorem position_dilation' {L : ℝ} (hL : 0 < L) (y : Amp) (i : Component) :
    position (dilatedEnergy L y) i = fun x => position y i (L⁻¹ • x) :=
  funext (dilatedEnergy_position hL y i)

private theorem energy_density_dilation {L : ℝ} (hL : 0 < L) (c : Constants) (y : Amp)
    (a : Aux) (x : Space3) :
    let n := Energy.data (dilatedEnergy L y)
    let p := Energy.potentials (dilatedAux L a)
    let m := Energy.multipliers (dilatedAux L a)
    let z := Energy.data y
    let p₀ := Energy.potentials a
    let m₀ := Energy.multipliers a
    (Energy.bulk c n p x = L⁻¹ ^ 2 * Energy.bulk c z p₀ (L⁻¹ • x)) ∧
    (Energy.lapse c n p m.u x = L⁻¹ ^ 2 * Energy.lapse c z p₀ m₀.u (L⁻¹ • x)) ∧
    ∀ i, Energy.shift c n p i (m.Y i) x = L⁻¹ ^ 2 * Energy.shift c z p₀ i (m₀.Y i) (L⁻¹ • x) := by
  intro n p m z p₀ m₀
  have hmetric : n.metric c p = fun x => z.metric c p₀ (L⁻¹ • x) := by
    dsimp only [n,p,z,p₀]
    rw [Energy.metric_data, Energy.metric_data, metric_dilation hL]
  have hmomentum : n.momentum c p = fun x => L⁻¹ • z.momentum c p₀ (L⁻¹ • x) := by
    dsimp only [n,p,z,p₀]
    rw [Energy.momentum_data, Energy.momentum_data, momentum_dilation hL]
  have hφ : n.phi = fun x => z.phi (L⁻¹ • x) := position_dilation' hL y sc
  have hπ : ∀ x, n.pi x = L⁻¹ * z.pi (L⁻¹ • x) := dilatedEnergy_velocity hL y sc
  have hgrad (i : Axis) : partialD n.phi i x = L⁻¹ * partialD z.phi i (L⁻¹ • x) := by
    rw [hφ, partialD_dilation]
  have hFlux (k : Axis) : Energy.flux (n.metric c p) k x =
      L⁻¹ * Energy.flux (z.metric c p₀) k (L⁻¹ • x) := by
    simp only [Energy.flux, hmetric, gamma_dilation, densInv, connFlux, mul_sub, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hK : n.kinetic c p x = L⁻¹ ^ 2 * z.kinetic c p₀ (L⁻¹ • x) := by
    have hD (A B : Mat3) : dot3 A (L⁻¹ • B) = L⁻¹ * dot3 A B := by
      rw [dot3_comm, dot3_scale, dot3_comm B A]
    simp only [Fields.kinetic, hmetric, hmomentum, hπ, hgrad, dot3_scale, Matrix.mul_smul,
      Matrix.smul_mul, hD, mul_pow]
    have hS : (∑ i, ∑ j, (z.metric c p₀ (L⁻¹ • x))⁻¹ i j *
        (L⁻¹ * partialD z.phi i (L⁻¹ • x)) * (L⁻¹ * partialD z.phi j (L⁻¹ • x))) =
        L⁻¹ ^ 2 * ∑ i, ∑ j, (z.metric c p₀ (L⁻¹ • x))⁻¹ i j *
          partialD z.phi i (L⁻¹ • x) * partialD z.phi j (L⁻¹ • x) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hS]
    ring
  have hC : connBulk (densInv (n.metric c p) x) (gamma3 (n.metric c p) x) =
      L⁻¹ ^ 2 * connBulk (densInv (z.metric c p₀) (L⁻¹ • x))
        (gamma3 (z.metric c p₀) (L⁻¹ • x)) := by
    simp only [hmetric, densInv, connBulk, gamma_dilation, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hBulk : Energy.bulk c n p x = L⁻¹ ^ 2 * Energy.bulk c z p₀ (L⁻¹ • x) := by
    simp only [Energy.bulk, hK, hC]
    ring
  refine ⟨hBulk, ?_, fun i => ?_⟩
  · have hm : m.u = fun x => m₀.u (L⁻¹ • x) := rfl
    simp only [Energy.lapse, hBulk, hFlux, hm, partialD_dilation]
    rw [show (∑ k, (L⁻¹ * partialD m₀.u k (L⁻¹ • x)) *
        (L⁻¹ * Energy.flux (z.metric c p₀) k (L⁻¹ • x))) =
        L⁻¹ ^ 2 * ∑ k, partialD m₀.u k (L⁻¹ • x) * Energy.flux (z.metric c p₀) k (L⁻¹ • x) by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring]
    ring
  · have hm : m.Y i = fun x => m₀.Y i (L⁻¹ • x) := rfl
    have hV (k : Axis) : momentumVector (n.metric c p) (n.momentum c p) i k x =
        L⁻¹ * momentumVector (z.metric c p₀) (z.momentum c p₀) i k (L⁻¹ • x) := by
      simp only [momentumVector, hmetric, hmomentum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hD (k l : Axis) : entryD (n.metric c p) i k l x =
        L⁻¹ * entryD (z.metric c p₀) i k l (L⁻¹ • x) := by
      rw [entryD, entryD, hmetric]
      exact congrFun (partialD_dilation L⁻¹ (fun y => z.metric c p₀ y k l) i) x
    have hP : (∑ k, ∑ l, n.momentum c p x k l * entryD (n.metric c p) i k l x) =
        L⁻¹ ^ 2 * ∑ k, ∑ l, z.momentum c p₀ (L⁻¹ • x) k l *
          entryD (z.metric c p₀) i k l (L⁻¹ • x) := by
      simp only [hD, hmomentum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hM : (∑ k, partialD (m.Y i) k x * momentumVector (n.metric c p) (n.momentum c p) i k x) =
        L⁻¹ ^ 2 * ∑ k, partialD (m₀.Y i) k (L⁻¹ • x) *
          momentumVector (z.metric c p₀) (z.momentum c p₀) i k (L⁻¹ • x) := by
      simp only [hm, hV, partialD_dilation, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Energy.shift, Energy.shift, hM]
    simp only [hπ, hgrad, hP, hm]
    ring

private theorem finite_dilated {L : ℝ} (hL : 0 < L) {c : Constants} {y : Amp} {a : Aux}
    (ha : Energy.finite c y 0 a) : Energy.finite c (dilatedEnergy L y) 0 (dilatedAux L a) := by
  obtain ⟨hb, hn, hv, _⟩ := ha
  refine ⟨?_, ?_, fun i => ?_, ?_⟩
  · change Integrable (Energy.bulk c (Energy.data (dilatedEnergy L y)) (Energy.potentials (dilatedAux L a))) volume
    rw [funext fun x => (energy_density_dilation hL c y a x).1]
    exact (hb.comp_smul (inv_ne_zero hL.ne')).const_mul _
  · change Integrable (Energy.lapse c (Energy.data (dilatedEnergy L y))
      (Energy.potentials (dilatedAux L a)) (Energy.multipliers (dilatedAux L a)).u) volume
    rw [funext fun x => (energy_density_dilation hL c y a x).2.1]
    exact (hn.comp_smul (inv_ne_zero hL.ne')).const_mul _
  · change Integrable (Energy.shift c (Energy.data (dilatedEnergy L y))
      (Energy.potentials (dilatedAux L a)) i ((Energy.multipliers (dilatedAux L a)).Y i)) volume
    rw [funext fun x => (energy_density_dilation hL c y a x).2.2 i]
    exact ((hv i).comp_smul (inv_ne_zero hL.ne')).const_mul _
  · change Integrable (Energy.source c (dilatedEnergy L y) 0 (dilatedAux L a)) volume
    rw [show Energy.source c (dilatedEnergy L y) 0 (dilatedAux L a) = 0 from
      funext fun x => Energy.source_off c _ _ _ x rfl]
    exact integrable_zero _ _ _

private theorem integrate_dilated {L : ℝ} (hL : 0 < L) (f : Function3) :
    (∫ x, L⁻¹ ^ 2 * f (L⁻¹ • x)) = L * ∫ x, f x := by
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume f hL.le,
    finrank_euclideanSpace_fin, smul_eq_mul]
  field_simp

/-- The literal first-order action at zero source is homogeneous of
degree one in the physical dilation, including away from its critical point. -/
theorem action_dilated {L : ℝ} (hL : 0 < L) (c : Constants) (y : Amp) (a : Aux) :
    Energy.action c (dilatedEnergy L y) 0 (dilatedAux L a) = L * Energy.action c y 0 a := by
  simp only [Energy.action, Energy.functional, Energy.source, Pi.zero_apply, add_zero, sub_self,
    integral_zero, (energy_density_dilation hL c y a _).1, (energy_density_dilation hL c y a _).2.1,
    (energy_density_dilation hL c y a _).2.2, integrate_dilated hL, mul_add, Finset.mul_sum]

private theorem dilatedAux_affine (L : ℝ) (a v w : Aux) (t r : ℝ) :
    dilatedAux L (a + t • v + r • w) =
      dilatedAux L a + t • dilatedAux L v + r • dilatedAux L w := rfl

private theorem dilatedAux_inv {L : ℝ} (hL : 0 < L) (v : Aux) :
    dilatedAux L (dilatedAux L⁻¹ v) = v := by
  rcases v with ⟨⟨u, Y⟩, n, V⟩
  simp only [dilatedAux, inv_inv, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]

private theorem auxFields_dilated (L : ℝ) (a : Aux) :
    auxFields (dilatedAux L a) = (auxFields a).map (fun f x => f (L⁻¹ • x)) := by
  simp only [auxFields, dilatedAux, List.map_append, List.map_cons, List.map_nil, List.map_ofFn]
  rfl

private theorem variation_dilated {L : ℝ} (hL : 0 < L) {v : Aux} (hv : variation v) :
    variation (dilatedAux L v) := by
  intro f hf
  rw [auxFields_dilated] at hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  exact ⟨(hv g hg).1.comp_smul (inv_ne_zero hL.ne'), fun k =>
    ((hv g hg).2 k).comp (show ContDiff ℝ k (fun x : Space3 => L⁻¹ • x) by fun_prop)⟩

private theorem memLp_dilation {f : Function3} {p : ENNReal} (hf : MemLp f p volume)
    {b : ℝ} (hb : b ≠ 0) : MemLp (fun x => f (b • x)) p volume := by
  have hm := (Homeomorph.smulOfNeZero (α := Space3) b hb).measurableEmbedding
  apply hm.memLp_map_measure_iff.mp
  change MemLp f p (Measure.map (fun x : Space3 => b • x) volume)
  rw [Measure.map_addHaar_smul volume hb]
  exact hf.smul_measure ENNReal.ofReal_ne_top

/-- The entire unsourced stationary proposition, including its compact
test lines and two-parameter planes, is preserved by physical dilation. -/
theorem stationary_dilated {L : ℝ} (hL : 0 < L) {c : Constants} {y : Amp} {a : Aux}
    (ha : Energy.Stationary c y 0 a) :
    Energy.Stationary c (dilatedEnergy L y) 0 (dilatedAux L a) := by
  have hInv : 0 < L⁻¹ := inv_pos.mpr hL
  have htransport (f : Function3) (hf : f ∈ auxFields (dilatedAux L a)) :
      ∃ g ∈ auxFields a, f = fun x => g (L⁻¹ • x) := by
    rw [auxFields_dilated] at hf
    obtain ⟨g, hg, hg'⟩ := List.mem_map.mp hf
    exact ⟨g, hg, hg'.symm⟩
  have hmargin (x : Space3) :
      liftMetric c (dilatedEnergy L y) (dilatedAux L a) x = liftMetric c y a (L⁻¹ • x) := by
    unfold liftMetric
    rw [metric_dilation hL]
    rfl
  refine ⟨?_, ?_, ?_, finite_dilated hL ha.defined, ?_, ?_⟩
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := htransport f hf
    obtain ⟨hs, hdec, hmem⟩ := ha.regular g hg
    have hAtInf : Tendsto (fun x : Space3 => L⁻¹ • x)
        (Bornology.cobounded Space3) (Bornology.cobounded Space3) := by
      rw [Metric.cobounded_eq_cocompact]
      exact (Homeomorph.smulOfNeZero (α := Space3) L⁻¹ hInv.ne').isClosedEmbedding.tendsto_cocompact
    refine ⟨fun k => (hs k).comp (show ContDiff ℝ k (fun x : Space3 => L⁻¹ • x) by fun_prop), hdec.comp hAtInf, fun i => ?_⟩
    rw [partialD_dilation]
    exact (memLp_dilation (hmem i) hInv.ne').const_mul _
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := htransport f hf
    exact memLp_dilation (ha.dirichlet g hg) hInv.ne'
  · intro x
    rw [metric_dilation hL, hmargin]
    exact ha.margins (L⁻¹ • x)
  · intro v hv
    let V := dilatedAux L⁻¹ v
    have hV : variation V := variation_dilated hInv hv
    have hVV : dilatedAux L V = v := dilatedAux_inv hL v
    have he (t : ℝ) : dilatedAux L (a + t • V) = dilatedAux L a + t • v := by
      have h := dilatedAux_affine L a V (0 : Aux) t 0
      rwa [zero_smul, add_zero, hVV, zero_smul, add_zero] at h
    have hd := (ha.critical V hV).const_mul L
    rw [mul_zero] at hd
    apply hd.congr_of_eventuallyEq
    exact .of_forall fun t => by
      change Energy.action c (dilatedEnergy L y) 0 (dilatedAux L a + t • v) =
        L * Energy.action c y 0 (a + t • V)
      rw [← he, action_dilated hL]
  · intro v w hv hw
    let V := dilatedAux L⁻¹ v
    let W := dilatedAux L⁻¹ w
    have hV : variation V := variation_dilated hInv hv
    have hW : variation W := variation_dilated hInv hw
    have he (t : ℝ × ℝ) :
        dilatedAux L (a + t.1 • V + t.2 • W) = dilatedAux L a + t.1 • v + t.2 • w := by
      rw [dilatedAux_affine, dilatedAux_inv hL, dilatedAux_inv hL]
    obtain ⟨hfin, hdiff⟩ := ha.planes V W hV hW
    refine ⟨hfin.mono fun t ht => ?_, ?_⟩
    · change Energy.finite c (dilatedEnergy L y) 0 (dilatedAux L a + t.1 • v + t.2 • w)
      rw [← he t]
      exact finite_dilated hL ht
    · refine ((contDiffAt_const (c := L)).mul hdiff).congr_of_eventuallyEq (.of_forall fun t => ?_)
      change Energy.action c (dilatedEnergy L y) 0 (dilatedAux L a + t.1 • v + t.2 • w) =
        L * Energy.action c y 0 (a + t.1 • V + t.2 • W)
      rw [← he, action_dilated hL]

/-- The transported continuation solve is stationary at the actual native
amplitude. Its two scalar slots and six vector components are explicit. -/
theorem continuation_native_stationary {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : QG.Canonical.BH.Continuation g J) (t : ℝ) {L : ℝ} (hL : 0 < L) :
    Energy.Stationary units (toEnergy units (scalar (L • dilate L (toAmp units (A.y t)))))
      0 (dilatedAux L (A.a t)) := by
  have h := A.lift t
  exact stationary_congr (native_scalarEnergy_eq_dilated hL h.1).symm
    (stationary_dilated hL h.2.2.2.2.2.1)

/-- Identify the transported native solve on a supplied small stationary
chart, at inputs and auxiliaries in its actual uniqueness domain. -/
theorem continuation_native_eq_small_solve
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : QG.Canonical.BH.Continuation g J) (t : ℝ) {L : ℝ} (hL : 0 < L)
    {radius : ℝ} {solve : Amp → Aux} (B : SmallBranch.StationaryClass units radius solve)
    (hy : let y := toEnergy units (scalar (L • dilate L (toAmp units (A.y t))))
      inBall radius y ∧ SmoothEnergy y)
    (ha : SmallBranch.smallAux B.auxRadius (dilatedAux L (A.a t))) :
    dilatedAux L (A.a t) = solve (toEnergy units (scalar (L • dilate L (toAmp units (A.y t))))) :=
  B.unique _ hy.1 hy.2 _ (continuation_native_stationary A t hL) ha

/-- The wide chart identifies the transported native solve provided it
has uniqueness for stationary solutions in a specified admissible class. -/
theorem continuation_native_eq_chart_solve
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : QG.Canonical.BH.Continuation g J) (t : ℝ) {L : ℝ} (hL : 0 < L)
    {center : Amp} {aux : Aux} {m : ℕ} {d : ℝ} {bounds : ℕ → ℝ} {solve : Amp → Aux}
    (chart : QG.Canonical.BH.onBranch center aux m d bounds solve)
    (admissible : Aux → Prop)
    (unique : ∀ u, SmoothEnergy u → xNorm m (u - center) < d → ∀ b b',
      admissible b → admissible b' →
      Energy.Stationary units u 0 b → Energy.Stationary units u 0 b' → b = b')
    (hy : let y := toEnergy units (scalar (L • dilate L (toAmp units (A.y t))))
      SmoothEnergy y ∧ xNorm m (y - center) < d)
    (ha : admissible (dilatedAux L (A.a t)))
    (hb : admissible (solve (toEnergy units (scalar (L • dilate L (toAmp units (A.y t))))))) :
    dilatedAux L (A.a t) = solve (toEnergy units (scalar (L • dilate L (toAmp units (A.y t))))) :=
  unique _ hy.1 hy.2 _ _ ha hb (continuation_native_stationary A t hL) (chart.2 _ hy.1 hy.2).1

private theorem dilatedEnergy_inv {L : ℝ} (hL : 0 < L) (y : Amp) :
    dilatedEnergy L (dilatedEnergy L⁻¹ y) = y := by
  funext k i
  simp only [dilatedEnergy, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  rw [← mul_assoc, ← mul_pow, ← Complex.ofReal_mul, mul_inv_cancel₀ hL.ne',
    Complex.ofReal_one, one_pow, one_mul]

/-- Transport a chart's selected solve to the scaled variables by
solving on the inverse-dilated input. -/
def dilatedSolve (L : ℝ) (solve : Amp → Aux) (u : Amp) : Aux :=
  dilatedAux L (solve (dilatedEnergy L⁻¹ u))

/-- The transported chart solves the unsourced stationary equation on
the inverse image of the original chart domain under inverse dilation. -/
theorem dilatedSolve_stationary {L : ℝ} (hL : 0 < L)
    {center u : Amp} {aux : Aux} {m : ℕ} {d : ℝ} {bounds : ℕ → ℝ} {solve : Amp → Aux}
    (chart : QG.Canonical.BH.onBranch center aux m d bounds solve)
    (hs : SmoothEnergy (dilatedEnergy L⁻¹ u))
    (hd : xNorm m (dilatedEnergy L⁻¹ u - center) < d) :
    Energy.Stationary units u 0 (dilatedSolve L solve u) := by
  have h := stationary_dilated hL (chart.2 _ hs hd).1
  rwa [dilatedEnergy_inv hL] at h

/-- The transported chart has exactly the transported auxiliary at its
scaled centre, in the representative used to define that chart. -/
theorem dilatedSolve_center {L : ℝ} (hL : 0 < L)
    {center : Amp} {aux : Aux} {m : ℕ} {d : ℝ} {bounds : ℕ → ℝ} {solve : Amp → Aux}
    (chart : QG.Canonical.BH.onBranch center aux m d bounds solve) :
    dilatedSolve L solve (dilatedEnergy L center) = dilatedAux L aux := by
  have h := dilatedEnergy_inv (inv_pos.mpr hL) center
  rw [inv_inv] at h
  rw [dilatedSolve, h, chart.1]

/-- At the scaled reference itself, the transported conformal slot is
radial directly from the continuation's surface representation. -/
theorem continuation_dilated_conformal_radial
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : QG.Canonical.BH.Continuation g J) (t L : ℝ) {x x' : Space3} (h : ‖x‖ = ‖x'‖) :
    (dilatedAux L (A.a t)).1.1 x = (dilatedAux L (A.a t)).1.1 x' := by
  have hx := (A.lift t).2.2.2.1 (L⁻¹ • x)
  have hx' := (A.lift t).2.2.2.1 (L⁻¹ • x')
  change (A.a t).1.1 (L⁻¹ • x) = (A.a t).1.1 (L⁻¹ • x')
  rw [hx.1, hx'.1]
  simp only [norm_smul, h]

private theorem dilatedEnergy_eq_weighted {L : ℝ} (hL : 0 < L) (y : Amp) :
    dilatedEnergy L y = Real.sqrt L • dilate L y := by
  funext k i
  simp only [dilatedEnergy, dilate, Pi.smul_apply, Complex.real_smul]
  have hpow : Real.sqrt L * L ^ (3 / 2 : ℝ) = L ^ (2 : ℕ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL, show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, Real.rpow_two]
  rw [← mul_assoc, ← Complex.ofReal_mul, hpow, Complex.ofReal_pow]

/-- The physical energy dilation is bounded on each Fourier X_m space
over the full active ratio interval. -/
theorem dilatedEnergy_X_active {L : ℝ} (hL : L ∈ Set.Icc (1 / 4 : ℝ) 4)
    {m : ℕ} {y : Amp} (hy : X m y) :
    X m (dilatedEnergy L y) ∧ xNorm m (dilatedEnergy L y) ≤ 2 * 4^m * xNorm m y := by
  have hpos : 0 < L := lt_of_lt_of_le (by norm_num) hL.1
  have hs : Real.sqrt L ≤ 2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : 0 ≤ (2 : ℝ))).mp
    rw [Real.sq_sqrt hpos.le]
    norm_num
    exact hL.2
  obtain ⟨hdy, hN⟩ := dilate_fourier_bound hL hy
  rw [dilatedEnergy_eq_weighted hpos]
  refine ⟨x_smul _ hdy, ?_⟩
  rw [xNorm_smul _ hdy, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  exact mul_le_mul hs hN (Real.sqrt_nonneg _) (by norm_num)

private theorem dilatedEnergy_sub (L : ℝ) (y z : Amp) :
    dilatedEnergy L (y - z) = dilatedEnergy L y - dilatedEnergy L z := by
  funext k i
  exact mul_sub _ _ _

/-- Order-m overlap with the actual native reference places the inverse
dilation of a smooth perturbed input inside the original chart radius. -/
theorem continuation_inverse_dilated_overlap
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : QG.Canonical.BH.Continuation g J) (t : ℝ)
    {L : ℝ} (hL : L ∈ Set.Icc (1 / 4 : ℝ) 4)
    {u : Amp} (hu : SmoothEnergy u)
    {m : ℕ} {d : ℝ}
    (hoverlap : xNorm m (u - toEnergy units (scalar (L • dilate L (toAmp units (A.y t))))) <
      d / (2 * 4^m)) :
    SmoothEnergy (dilatedEnergy L⁻¹ u) ∧ xNorm m (dilatedEnergy L⁻¹ u - A.y t) < d := by
  have hp : 0 < L := lt_of_lt_of_le (by norm_num) hL.1
  have hLi : L⁻¹ ∈ Set.Icc (1 / 4 : ℝ) 4 := by
    constructor
    · rw [← one_div, le_div_iff₀ hp]
      linarith [hL.2]
    · rw [← one_div, div_le_iff₀ hp]
      linarith [hL.1]
  have hs : SmoothEnergy (dilatedEnergy L⁻¹ u) := fun j => (dilatedEnergy_X_active hLi (hu j)).1
  have hn : dilatedEnergy L⁻¹ u - A.y t = dilatedEnergy L⁻¹ (u - dilatedEnergy L (A.y t)) := by
    have he := dilatedEnergy_inv (inv_pos.mpr hp) (A.y t)
    rw [inv_inv] at he
    rw [dilatedEnergy_sub, he]
  have he := native_scalarEnergy_eq_dilated hp (A.lift t).1
  rw [xNorm_eq_of_ae m ((EventuallyEq.rfl (f := u)).sub he)] at hoverlap
  have hdiff : X m (u - dilatedEnergy L (A.y t)) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ]
    exact x_add (hu m) (x_smul _ (dilatedEnergy_X_active hL ((A.lift t).2.1 m)).1)
  refine ⟨hs, ?_⟩
  rw [hn]
  apply ((dilatedEnergy_X_active hLi hdiff).2).trans_lt
  rw [mul_comm]
  exact (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * 4^m)).mp hoverlap

/-- The transported chart solves the stationary equation on the smooth
inputs covered by the overlap estimate for actual native references. -/
theorem continuation_dilatedSolve_stationary_of_overlap
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : QG.Canonical.BH.Continuation g J) (t : ℝ)
    {L : ℝ} (hL : L ∈ Set.Icc (1 / 4 : ℝ) 4)
    {u : Amp} (hu : SmoothEnergy u)
    {m : ℕ} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (chart : QG.Canonical.BH.onBranch (A.y t) (A.a t) m d B solve)
    (hoverlap : xNorm m (u - toEnergy units (scalar (L • dilate L (toAmp units (A.y t))))) <
      d / (2 * 4^m)) :
    Energy.Stationary units u 0 (dilatedSolve L solve u) := by
  obtain ⟨hs, hd⟩ := continuation_inverse_dilated_overlap A t hL hu hoverlap
  exact dilatedSolve_stationary (lt_of_lt_of_le (by norm_num) hL.1) chart hs hd

end QG.Scalar.Geometry
