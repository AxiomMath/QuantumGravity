import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicReducedField
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitial
import QG.Canonical.Slab

/-! The simultaneous space and time rescaling on the carrier's exterior balls. -/

noncomputable section

open Matrix QG.ScalarModel QG.Canonical
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.Scalar.Geometry.Gauge
open private metricJet ricciBilinear ricciBilinear_apply ricciRateProduct_diag
  from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients

/-- Components of the same development in exterior coordinates, with
the common squared length factor removed from the metric. -/
def carrierExteriorZoom (F : Development) (r : ℝ) (x : Space3) : Development :=
  (fun p => F.1 ((0,x) + r • p), fun p => F.2 ((0,x) + r • p))

private theorem d4_exteriorZoom (f : Function4) (r : ℝ) (q p : Four) (i : Index) :
    d4 (fun u => f (q + r • u)) i p = r * d4 f i (q + r • p) := by
  unfold d4
  have hd := fderiv_comp_smul r (f := fun v => f (q + v)) (x := p)
  rw [fderiv_comp_add_left q] at hd
  exact congrArg (fun D : Four →L[ℝ] ℝ => D (unit4 i)) hd

private theorem d4_d4_exteriorZoom (f : Function4) {r : ℝ} (hr : r ≠ 0) (q p : Four) (i j : Index) :
    d4 (d4 (fun u => f (q + r • u)) j) i p = r ^ 2 * d4 (d4 f j) i (q + r • p) := by
  rw [show d4 (fun u => f (q + r • u)) j = r • (fun u => d4 f j (q + r • u)) from
    funext fun u => d4_exteriorZoom f r q u j]
  let _ : Invertible r := invertibleOfNonzero hr
  unfold d4
  rw [fderiv_const_smul_of_invertible r]
  change r * d4 (fun u => d4 f j (q + r • u)) i p = r ^ 2 * d4 (d4 f j) i (q + r • p)
  rw [d4_exteriorZoom]
  ring

/-- The affine change of exterior coordinates preserves the harmonic condition. -/
theorem waveGauge_carrierExteriorZoom (F : Development) (r : ℝ) (x : Space3) (p : Four)
    (h : waveGauge F.1 ((0,x) + r • p)) :
    waveGauge (carrierExteriorZoom F r x).1 p := by
  let q : Four := (0,x) + r • p
  let g := (carrierExteriorZoom F r x).1
  have hΓ (a i j : Index) : connection g p a i j = r * connection F.1 q a i j := by
    change (∑ b, (F.1 q)⁻¹ a b *
      (d4 (fun z => F.1 ((0,x) + r • z) b j) i p +
       d4 (fun z => F.1 ((0,x) + r • z) b i) j p -
       d4 (fun z => F.1 ((0,x) + r • z) i j) b p)) / 2 = _
    unfold connection
    rw [← mul_div_assoc]
    apply congrArg (· / 2)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by
      rw [d4_exteriorZoom (fun z => F.1 z b j),d4_exteriorZoom (fun z => F.1 z b i),
        d4_exteriorZoom (fun z => F.1 z i j)]
      dsimp only [q]
      ring
  intro a
  change (∑ i, ∑ j, (F.1 q)⁻¹ i j * connection g p a i j) = 0
  rw [show (∑ i, ∑ j, (F.1 q)⁻¹ i j * connection g p a i j) =
      r * ∑ i, ∑ j, (F.1 q)⁻¹ i j * connection F.1 q a i j from by
    simp only [hΓ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring]
  rw [h a, mul_zero]

private theorem harmonicRicciRemainder_exteriorZoom (B : Tensor) (U : Index → Tensor)
    (r : ℝ) (i j : Index) :
    harmonicRicciRemainder B (r • U) i j = r ^ 2 * harmonicRicciRemainder B U i j := by
  let w : ReducedRate → ℝ := fun k => k.2.elim (fun ij => U k.1 ij.1 ij.2) (fun _ => 0)
  have hw : metricJet w = U := funext fun k => Matrix.ext fun i j => rfl
  have hrw : metricJet (r • w) = r • U := funext fun k => Matrix.ext fun i j => rfl
  have h := ricciBilinear_apply B i j (r • w) (r • w)
  rw [hrw, ricciRateProduct_diag] at h
  rw [← h, map_smul, map_smul, LinearMap.smul_apply, ricciBilinear_apply, hw,
    ricciRateProduct_diag]
  simp only [smul_eq_mul]
  ring

/-- The reduced Einstein and scalar equations retain exactly the same
coupling after rescaling the time and all three spatial axes together. -/
theorem reducedEinsteinScalar_carrierExteriorZoom {c : Constants} {F : Development}
    {r : ℝ} (hr : r ≠ 0) (x : Space3) (p : Four)
    (h : ReducedEinsteinScalar c F.1 F.2 ((0,x) + r • p)) :
    ReducedEinsteinScalar c (carrierExteriorZoom F r x).1 (carrierExteriorZoom F r x).2 p := by
  let q : Four := ((0,x) + r • p)
  have hm : (fun i => matrixD (carrierExteriorZoom F r x).1 i p) =
      r • (fun i => matrixD F.1 i q) := by
    funext i
    apply Matrix.ext
    intro a b
    exact d4_exteriorZoom (fun u => F.1 u a b) r (0,x) p i
  constructor
  · intro i j
    rw [hm, harmonicRicciRemainder_exteriorZoom]
    change metricWaveTerm (carrierExteriorZoom F r x).1 i j p =
      2 * (r ^ 2 * harmonicRicciRemainder (F.1 q)⁻¹ (fun i => matrixD F.1 i q) i j) -
        c.gamma * (d4 (carrierExteriorZoom F r x).2 i p * d4 (carrierExteriorZoom F r x).2 j p)
    have hWave : metricWaveTerm (carrierExteriorZoom F r x).1 i j p =
        r ^ 2 * metricWaveTerm F.1 i j q := by
      simp only [metricWaveTerm, carrierExteriorZoom, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [d4_d4_exteriorZoom (fun u => F.1 u i j) hr]
        dsimp [q]
        ring
    rw [hWave, h.1 i j]
    simp only [carrierExteriorZoom, d4_exteriorZoom]
    dsimp only [q]
    ring
  · have hWave : (∑ a, ∑ b, ((carrierExteriorZoom F r x).1 p)⁻¹ a b *
      d4 (d4 (carrierExteriorZoom F r x).2 b) a p) =
        r ^ 2 * ∑ a, ∑ b, (F.1 q)⁻¹ a b * d4 (d4 F.2 b) a q := by
      simp only [carrierExteriorZoom, d4_d4_exteriorZoom _ hr, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by dsimp [q]; ring
    rw [hWave, h.2, mul_zero]

/-- The exterior estimate on unit-scale first and second coordinate jets
becomes quadratic and cubic physical decay, respectively. The comparison
point has rescaled time (t/(1+\|x\|)) and spatial coordinate zero. -/
theorem carrierExteriorZoom_rates (F : Development) (t : ℝ) (x : Space3)
    (j : ReducedComponent) (i k : Index) (C : ℝ) :
    let r := 1 + ‖x‖
    let p : Four := (t / r, 0)
    let f := carrierField (carrierExteriorZoom F r x) j
    (‖d4 f k p‖ ≤ C / r → ‖d4 (carrierField F j) k (t,x)‖ ≤ C * r⁻¹ ^ 2) ∧
    (‖d4 (d4 f k) i p‖ ≤ C / r →
      ‖d4 (d4 (carrierField F j) k) i (t,x)‖ ≤ C * r⁻¹ ^ 3) := by
  intro r p f
  have hr : 0 < r := by dsimp [r]; positivity
  have hp : (0,x) + r • p = (t,x) := by
    ext <;> simp [p, div_eq_mul_inv, mul_comm r, hr.ne']
  have hf : f = fun u => carrierField F j ((0,x) + r • u) := by
    funext u
    cases j <;> rfl
  rw [hf, d4_exteriorZoom, d4_d4_exteriorZoom _ hr.ne', hp, norm_mul, norm_mul,
    Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (sq_nonneg r)]
  constructor
  · intro h
    apply (mul_le_mul_iff_right₀ hr).mp
    convert h using 1
    field_simp [hr.ne']
  · intro h
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp
    convert h using 1
    field_simp [hr.ne']

/-- Spatial derivatives on an affine exterior ball, in its unit coordinates. -/
theorem iteratedFDeriv_exteriorZoom {f : Function3} {n : ℕ} {x y : Space3} {r : ℝ}
    (hf : ContDiff ℝ n f) :
    iteratedFDeriv ℝ n (fun v => f (x + r • v)) y =
      r ^ n • iteratedFDeriv ℝ n f (x + r • y) := by
  let A : Space3 →L[ℝ] Space3 := r • ContinuousLinearMap.id ℝ Space3
  have hA (v : Space3) : A v = r • v := by simp [A]
  let fₓ (v : Space3) := f (x + v)
  have hfx : ContDiff ℝ n fₓ := hf.comp (contDiff_const.add contDiff_id)
  have hcomp : (fun v => f (x + r • v)) = fₓ ∘ A := funext fun v => by simp [fₓ,hA]
  rw [hcomp,A.iteratedFDeriv_comp_right hfx y le_rfl]
  have ht : iteratedFDeriv ℝ n fₓ (A y) = iteratedFDeriv ℝ n f (x + r • y) := by
    simpa only [fₓ,hA] using iteratedFDeriv_comp_add_left (f := f) n x (A y)
  rw [ht]
  ext v
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,hA,
    _root_.smul_apply,smul_eq_mul]
  rw [← show (∏ _ : Fin n, r) = r ^ n by simp]
  exact (iteratedFDeriv ℝ n f (x + r • y)).map_smul_univ (fun _ => r) v

private theorem exteriorZoom_bracket (x y : Space3) (hy : ‖y‖ ≤ 1 / 2) :
    (1 + ‖x‖) / 4 ≤ QG.Geometry.bracket (x + (1 + ‖x‖) • y) := by
  let z := x + (1 + ‖x‖) • y
  have hr : 0 ≤ 1 + ‖x‖ := by positivity
  have hz : ‖x‖ ≤ ‖z‖ + (1 + ‖x‖) / 2 := by
    have h := norm_sub_le z ((1 + ‖x‖) • y)
    have hx : z - (1 + ‖x‖) • y = x := add_sub_cancel_right _ _
    rw [hx,norm_smul,Real.norm_of_nonneg hr] at h
    exact h.trans (by linarith [mul_le_mul_of_nonneg_left hy hr])
  have hn : ‖z‖ ≤ QG.Geometry.bracket z := by
    rw [QG.Geometry.bracket]
    exact (Real.le_sqrt (norm_nonneg z) (by positivity)).mpr (by linarith)
  linarith [QG.Geometry.one_le_bracket z]

/-- The prescribed weighted spatial decay is small in the rescaled
coordinates, uniformly on the half-radius ball. -/
theorem carrierExteriorZoom_spatialEntrance {f : Function3} {k : ℕ}
    (hf : ContDiff ℝ ∞ f) (hd : Lab.decays k f) (n : ℕ) :
    ∃ C ≥ 0, ∀ x y : Space3, ‖y‖ ≤ 1 / 2 →
      ‖iteratedFDeriv ℝ n (fun v => f (x + (1 + ‖x‖) • v)) y‖ ≤
        C * (1 + ‖x‖)⁻¹ ^ k := by
  obtain ⟨C,hC⟩ := hd n
  refine ⟨4 ^ (n + k) * max 0 C,by positivity,fun x y hy => ?_⟩
  let r := 1 + ‖x‖
  let z := x + r • y
  have hr : 0 < r := by dsimp [r]; positivity
  have hb := exteriorZoom_bracket x y hy
  have hpow : (r / 4) ^ (n + k) ≤ QG.Geometry.bracket z ^ (n + k) :=
    pow_le_pow_left₀ (by positivity) hb _
  have hWeighted := (mul_le_mul_of_nonneg_right hpow
    (norm_nonneg (iteratedFDeriv ℝ n f z))).trans ((hC z).trans (le_max_right 0 C))
  rw [iteratedFDeriv_exteriorZoom (hf.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)),
    norm_smul,Real.norm_of_nonneg (pow_nonneg hr.le _)]
  change r ^ n * ‖iteratedFDeriv ℝ n f z‖ ≤ 4 ^ (n + k) * max 0 C * r⁻¹ ^ k
  have hR : r ^ (n + k) * ‖iteratedFDeriv ℝ n f z‖ ≤ 4 ^ (n + k) * max 0 C := by
    rw [div_pow] at hWeighted
    calc
      _ = 4 ^ (n + k) * (r ^ (n + k) / 4 ^ (n + k) *
          ‖iteratedFDeriv ℝ n f z‖) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hWeighted (by positivity)
  calc
    _ = (r ^ (n + k) * ‖iteratedFDeriv ℝ n f z‖) * r⁻¹ ^ k := by
      rw [pow_add, inv_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hR (by positivity)

end QG.Scalar.Geometry.AuxiliaryPrice
