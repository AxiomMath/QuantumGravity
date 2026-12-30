import QG.Scalar.Fields.Energy.Traces.PhysicalTraceEulerFourier
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceEulerSlices
import QG.Scalar.Geometry.Radial.Mesh.RadialCompactNativeEuler
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshLogChart

/-! The exact native radial representative and its all-order log derivatives. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (r units)
open private sliceProfile physicalEnergy physicalEnergy_eq physicalEnergy_continuousOn flux
  flux_on_ray flux_norm_le native_normalization from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private physicalForward from QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared
open private angularUnit angularFactor from QG.Scalar.Geometry.Dirichlet.Plancherel

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048

private def physicalTraceSliceLogJet (y : Amp) (k : Option Axis) (v : Space3) (p : ℕ) (u : ℝ) : ℂ :=
  let f (x : Space3) : ℂ := sliceProfile y k x
  (angularFactor⁻¹ * (angularUnit ^ 3)⁻¹) •
    (𝓕 (physicalTraceEulerIterate f p) (Real.exp u • (angularUnit⁻¹ • v)))

private def physicalTraceEnergyLogJet (y : Amp) (v : Space3) (p : ℕ) (u : ℝ) : ℂ :=
  (Complex.I / (Real.sqrt 2 : ℂ)) *
    (physicalTraceSliceLogJet y none v p u -
      ∑ i : Axis, (flux i v : ℂ) * physicalTraceSliceLogJet y (some i) v p u)

private theorem physicalTraceEnergyLogJet_zero (y : Amp) (v : Space3) (u : ℝ) :
    physicalTraceEnergyLogJet y v 0 u = physicalEnergy y (Real.exp u • v) := by
  simp only [physicalTraceEnergyLogJet, physicalTraceSliceLogJet, physicalTraceEulerIterate,
    physicalEnergy, physicalForward, flux_on_ray _ v (Real.exp_pos u)]
  rw [smul_comm angularUnit⁻¹ (Real.exp u)]

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem physicalTraceSliceLogJet_hasDerivAt (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) {t : ℝ} (ht : t ∈ I)
    (k : Option Axis) (v : Space3) (p : ℕ) (u : ℝ) :
    HasDerivAt (physicalTraceSliceLogJet (A.y t) k v p)
      (physicalTraceSliceLogJet (A.y t) k v (p + 1) u) u := by
  obtain ⟨hs, hB⟩ := continuation_compact_slice_euler_spatial_decay A hI
  let F (t : ℝ) (x : Space3) : ℂ := sliceProfile (A.y t) k x
  have hF (n : ℕ) : ∃ B ≥ (0 : ℝ), ∀ t ∈ I, ∀ x,
      ‖iteratedFDeriv ℝ n (F t) x‖ ≤ B / ScalarModel.bracket x ^ (4 + n) := by
    obtain ⟨B, h₀, h₁⟩ := hB n
    exact ⟨B, h₀, fun t ht => h₁ t ht k⟩
  have hJ (n : ℕ) := physicalTraceEulerIterate_spatial_decay (fun t _ => hs t k) hF n
  obtain ⟨B, hB₀, h₀⟩ := (hJ p).2 0
  obtain ⟨C, hC₀, h₁⟩ := (hJ (p+1)).2 0
  have hb₀ (x : Space3) : ‖physicalTraceEulerIterate (F t) p x‖ ≤ B / ScalarModel.bracket x ^ 4 := by
    simpa only [norm_iteratedFDeriv_zero, Nat.add_zero] using h₀ t ht x
  have hb₁ (x : Space3) : ‖physicalTraceEuler (physicalTraceEulerIterate (F t) p) x‖ ≤
      C / ScalarModel.bracket x ^ 4 := by
    simpa only [norm_iteratedFDeriv_zero, Nat.add_zero, physicalTraceEulerIterate] using h₁ t ht x
  exact (physicalTrace_fourier_log_hasDerivAt (((hJ p).1 t ht).of_le (by simp))
    hB₀ hC₀ hb₀ hb₁ (angularUnit⁻¹ • v) u).const_smul
      (angularFactor⁻¹ * (angularUnit ^ 3)⁻¹ : ℝ)

private theorem physicalTraceEnergyLogJet_hasDerivAt (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) {t : ℝ} (ht : t ∈ I)
    (v : Space3) (p : ℕ) (u : ℝ) :
    HasDerivAt (physicalTraceEnergyLogJet (A.y t) v p)
      (physicalTraceEnergyLogJet (A.y t) v (p + 1) u) u := by
  have h := (physicalTraceSliceLogJet_hasDerivAt A hI ht none v p u).sub
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (physicalTraceSliceLogJet_hasDerivAt A hI ht (some i) v p u).const_mul (flux i v : ℂ))
  exact h.const_mul _

private theorem physicalTraceEnergyLogJet_bound (A : Continuation g J) {I : Set ℝ}
    (hI : IsCompact I) (p : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ I, ∀ (v : Space3), ‖v‖ = 1 → ∀ u,
      ‖physicalTraceEnergyLogJet (A.y t) v p u‖ ≤ C := by
  obtain ⟨B, hB, hInt⟩ := continuation_compact_slice_euler_integrable A hI p
  let K := ‖angularFactor⁻¹ * (angularUnit ^ 3)⁻¹‖ * B
  have hK : 0 ≤ K := mul_nonneg (norm_nonneg _) hB
  refine ⟨‖Complex.I / (Real.sqrt 2 : ℂ)‖ * (K + ∑ _ : Axis, K), by positivity,
    fun t ht v hv u => ?_⟩
  have hb (k : Option Axis) : ‖physicalTraceSliceLogJet (A.y t) k v p u‖ ≤ K := by
    rw [physicalTraceSliceLogJet, norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans (hInt t ht k).2
  rw [physicalTraceEnergyLogJet, norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hb none) ?_)) (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (flux_norm_le i hv)).trans (hb (some i))

private theorem physicalTraceEnergy_radial (A : Continuation g J) (t : ℝ)
    (v : Space3) (hv : ‖v‖ = 1) {k : Space3} (hk : k ≠ 0) :
    physicalEnergy (A.y t) k = physicalEnergy (A.y t) (‖k‖ • v) := by
  obtain ⟨w, _, _, hrad, hws, hwae⟩ := continuation_scalar_fourier_representative A t
  let W (k : Space3) := Real.sqrt (units.hbar * ‖k‖) • w k sc
  have hAE : physicalEnergy (A.y t) =ᵐ[volume] W := by
    filter_upwards [physicalEnergy_eq A t, hwae, Measure.ae_ne volume (0 : Space3)] with k hk hw hn
    have hs : Real.sqrt (units.hbar * ‖k‖) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos units.quantum (norm_pos_iff.mpr hn))).ne'
    change physicalEnergy (A.y t) k = Real.sqrt (units.hbar * ‖k‖) • w k sc
    rw [hk, hw]
    change _ = Real.sqrt (units.hbar * ‖k‖) •
      (Real.sqrt (units.hbar * ‖k‖))⁻¹ • A.y t k sc
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  have hW (x : Space3) (hx : x ≠ 0) : ContDiffAt ℝ 1 W x := by
    have hn : ContDiffAt ℝ 1 (fun x : Space3 => ‖x‖) x := contDiffAt_norm ℝ hx
    have hp := (contDiffAt_const (c := units.hbar)).mul hn
    exact (hp.sqrt (mul_pos units.quantum (norm_pos_iff.mpr hx)).ne').smul (hws x hx 1)
  have hEq : EqOn (physicalEnergy (A.y t)) W ({0}ᶜ : Set Space3) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hAE) isClosed_singleton.isOpen_compl
      (physicalEnergy_continuousOn A t)
      (fun k hk => (hW k hk).continuousAt.continuousWithinAt)
  have hvk : ‖‖k‖ • v‖ = ‖k‖ := by simp only [norm_smul, Real.norm_of_nonneg (norm_nonneg k), hv, mul_one]
  have hvk' : ‖k‖ • v ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hvk]
    exact norm_ne_zero_iff.mpr hk
  rw [hEq (show k ∈ ({0}ᶜ : Set Space3) from hk),
    hEq (show ‖k‖ • v ∈ ({0}ᶜ : Set Space3) from hvk')]
  simp only [W, hvk, hrad _ _ hvk.symm]

/-- The exact native scalar reference comes from a common radial profile
with every real log derivative uniformly bounded on compact continuation
dates. The a.e. identification uses physical Fourier Lebesgue measure,
for every positive dilation. The log derivative family can be composed
with the actual log-base-two window chart. -/
theorem continuation_compact_native_radial_log_jets (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) :
    ∃ (F : ℝ → ℝ → ℂ) (G : ℝ → ℕ → ℝ → ℂ),
      (∀ t ∈ I, ∀ u, G t 0 u = F t (Real.exp u)) ∧
      (∀ t ∈ I, ∀ p u, HasDerivAt (G t p) (G t (p + 1) u) u) ∧
      (∀ p, ∃ C ≥ (0 : ℝ), ∀ t ∈ I, ∀ u, ‖G t p u‖ ≤ C) ∧
      ∀ t ∈ I, ∀ R j, 0 < R / r j →
        ∀ᵐ k ∂(volume : Measure Space3),
          native R j (A.y t) k sc =
            ((R / r j) ^ 2 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) •
              F t ((R / r j) * ‖k‖) := by
  let v := axis (0 : Axis)
  have hv : ‖v‖ = 1 := by simp [v, axis, EuclideanSpace.single, PiLp.norm_single]
  let F (t u : ℝ) := physicalEnergy (A.y t) (u • v)
  let G (t : ℝ) := physicalTraceEnergyLogJet (A.y t) v
  refine ⟨F, G, fun t _ u => physicalTraceEnergyLogJet_zero (A.y t) v u,
    fun t ht => physicalTraceEnergyLogJet_hasDerivAt A hI ht v,
    fun p => ?_, fun t _ R j hL => ?_⟩
  · obtain ⟨C, hC, hBound⟩ := physicalTraceEnergyLogJet_bound A hI p
    exact ⟨C, hC, fun t ht => hBound t ht v hv⟩
  · let L := R / r j
    have hQ := Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne'
    filter_upwards [hQ.ae (physicalEnergy_eq A t), Measure.ae_ne volume (0 : Space3)] with k he hk
    have hn := norm_pos_iff.mpr hk
    have hLk : L • k ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [norm_smul, Real.norm_of_nonneg hL.le]
      exact (mul_pos hL hn).ne'
    rw [native_normalization R j _ k hL hn, ← he]
    change (L ^ 2 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) • physicalEnergy (A.y t) (L • k) = _
    rw [physicalTraceEnergy_radial A t v hv hLk, norm_smul, Real.norm_of_nonneg hL.le]

/-- The radial factor extracted by the installed coefficient transport
has uniformly bounded jets in the original unwrapped base-two coordinate.
The bounds are uniform over all positive dilations before the explicit
normalization proportional to the squared dilation. -/
theorem continuation_compact_native_mesh_radial_log_jets (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) :
    ∃ (F : ℝ → ℝ → ℂ) (D : ℝ → ℝ → ℕ → ℝ → ℂ),
      (∀ t ∈ I, ∀ L > 0, ∀ u, D t L 0 u = F t (L * radialMeshRadius u)) ∧
      (∀ t ∈ I, ∀ L > 0, ∀ p u, HasDerivAt (D t L p) (D t L (p + 1) u) u) ∧
      (∀ p, ∃ C ≥ (0 : ℝ), ∀ t ∈ I, ∀ L > 0, ∀ u, ‖D t L p u‖ ≤ C) ∧
      ∀ t ∈ I, ∀ R j, 0 < R / r j →
        ∀ᵐ k ∂(volume : Measure Space3),
          native R j (A.y t) k sc =
            ((R / r j) ^ 2 / Real.sqrt units.hbar * (Real.sqrt ‖k‖)⁻¹) •
              F t ((R / r j) * ‖k‖) := by
  obtain ⟨F, G, hZero, hDiff, hBound, hNative⟩ :=
    continuation_compact_native_radial_log_jets A hI
  let q (L u : ℝ) := Real.log L + Real.log 2 * u
  let D (t L : ℝ) (p : ℕ) (u : ℝ) := Real.log 2 ^ p • G t p (q L u)
  refine ⟨F, D, fun t ht L hL u => ?_, fun t ht L _ p u => ?_, fun p => ?_, hNative⟩
  · simp only [D, pow_zero, one_smul, hZero t ht, q, Real.exp_add, Real.exp_log hL, radialMeshRadius]
  · have hq : HasDerivAt (q L) (Real.log 2) u := by
      simpa only [q, id_eq, mul_one] using
        ((hasDerivAt_id u).const_mul (Real.log 2)).const_add (Real.log L)
    have h := ((hDiff t ht p (q L u)).scomp u hq).const_smul (Real.log 2 ^ p)
    simpa only [Function.comp_def, Pi.smul_def, D, pow_succ, smul_smul] using h
  · obtain ⟨C, hC, h⟩ := hBound p
    refine ⟨‖Real.log 2 ^ p‖ * C, mul_nonneg (norm_nonneg _) hC, fun t ht L _ u => ?_⟩
    exact (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left (h t ht (q L u)) (norm_nonneg _))

end QG.Scalar.Geometry
