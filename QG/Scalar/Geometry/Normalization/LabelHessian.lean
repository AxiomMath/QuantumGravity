import QG.Scalar.Geometry.Flow.LabelHessianEnergy
import QG.Scalar.Geometry.Dirichlet.StationaryEnergy
import QG.Geometry.Hamiltonian.QuadraticVertex

/-! The vacuum Hessian of the reduced stationary energy on canonical label directions. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow QG.Boson

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem energyData_add (c : Constants) (z w : Label) :
    energyData c (z + w) = energyData c z + energyData c w := by
  funext k
  simp only [energyData, amplitude_add_label, toEnergy, weightedAmp, Pi.add_apply, smul_add]

private theorem energyData_amplitude (c : Constants) (z : Label) : Amplitude (energyData c z) := by
  have h := Canonical.CarrierLabels.smoothLabels c z 0
  change Amplitude (fun k => ScalarModel.bracket k ^ (0 : ℕ) • energyData c z k) at h
  simpa only [pow_zero, one_smul] using h

private theorem energyData_ray_ball {c : Constants} (B : StationaryEnergy c) (z : Label) :
    ∀ᶠ t : ℝ in 𝓝 0, inBall B.radius (energyData c (t • z)) := by
  let y := energyData c z
  have hy : X 2 y := Canonical.CarrierLabels.smoothLabels c z 2
  have hcont : ContinuousAt (fun t : ℝ => |t| * xNorm 2 y) 0 := by fun_prop
  have h0 : (fun t : ℝ => |t| * xNorm 2 y) 0 < B.radius := by simpa using B.positive
  filter_upwards [hcont.eventually_lt_const h0] with t ht
  rw [energyData_smul]
  exact ⟨x_smul t hy, (xNorm_smul t hy).trans_lt ht⟩

private theorem energyData_ray_chart (c : Constants) (z : Label) :
    ∀ᶠ t : ℝ in 𝓝 0, smallData (einsteinChart c).radius (t • z) := by
  have h : ContinuousAt (fun t : ℝ => t • z) 0 := by fun_prop
  have ht : Tendsto (fun t : ℝ => t • z) (𝓝 0) (𝓝 0) := by simpa using h.tendsto
  exact ht.eventually (smallData_nhds (einsteinChart c).radii.1)

/-- The vacuum Hessian on a label direction equals twice its physical energy pairing. -/
theorem labelHessian_diagonal {c : Constants} (B : StationaryEnergy c) (z : Label) :
    fderiv ℝ (fderiv ℝ B.e) 0 (coordinates 2 (energyData c z)) (coordinates 2 (energyData c z)) =
      2 * (pairAmp (energyData c z) (energyData c z)).re := by
  let x := coordinates 2 (energyData c z)
  have hx : X 2 (energyData c z) := Canonical.CarrierLabels.smoothLabels c z 2
  have he : (fun t : ℝ => B.e (t • x)) =ᶠ[𝓝 0] fun t => (einsteinChart c).energy (t • z) := by
    filter_upwards [energyData_ray_chart c z, energyData_ray_ball B z] with t hchart hball
    have h := B.agrees (t • z) hchart hball
    rwa [energyData_smul, coordinates_smul t hx] at h
  have hE : AnalyticAt ℝ B.e 0 := B.energy_analytic _ (by simpa using B.positive)
  have h := energy_ray_coeff (einsteinChart c) z (n := 2) (by decide)
  simp only [rayCoeff, ← he.iteratedDeriv_eq 2, iteratedDeriv_ray hE] at h
  have hf : (fun _ : Fin 2 => x) = ![x, x] := by
    funext i
    fin_cases i <;> rfl
  rw [hf, iteratedFDeriv_two_apply, freeEnergy_eq_normAmp_sq c z] at h
  have hnorm : normAmp (energyData c z) ^ 2 = (pairAmp (energyData c z) (energyData c z)).re := by
    rw [pair_norm_sq (energyData_amplitude c z), ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hnorm] at h
  norm_num at h
  change fderiv ℝ (fderiv ℝ B.e) 0 x x = _
  linarith only [h]

/-- Polarization gives the vacuum Hessian on every pair of label directions. -/
theorem labelHessian_pair {c : Constants} (B : StationaryEnergy c) (z w : Label) :
    fderiv ℝ (fderiv ℝ B.e) 0 (coordinates 2 (energyData c z)) (coordinates 2 (energyData c w)) =
      2 * (pairAmp (energyData c z) (energyData c w)).re := by
  let y := energyData c z
  let v := energyData c w
  let x := coordinates 2 y
  let p := coordinates 2 v
  let H := fderiv ℝ (fderiv ℝ B.e) 0
  have hE : AnalyticAt ℝ B.e 0 := B.energy_analytic _ (by simpa using B.positive)
  have hc : ContDiffAt ℝ 2 B.e 0 := hE.contDiffAt
  have hs : H p x = H x p := (hc.isSymmSndFDerivAt (by simp)).eq p x
  have hz : H x x = 2 * (pairAmp y y).re := labelHessian_diagonal B z
  have hw : H p p = 2 * (pairAmp v v).re := labelHessian_diagonal B w
  have hxy : X 2 y := Canonical.CarrierLabels.smoothLabels c z 2
  have hxv : X 2 v := Canonical.CarrierLabels.smoothLabels c w 2
  have hay : Amplitude y := energyData_amplitude c z
  have hav : Amplitude v := energyData_amplitude c w
  have hsum : H (x + p) (x + p) = 2 * (pairAmp (y + v) (y + v)).re := by
    have h := labelHessian_diagonal B (z + w)
    rw [energyData_add, coordinates_add hxy hxv] at h
    exact h
  have hpq : (pairAmp v y).re = (pairAmp y v).re := by
    rw [← pair_conj]
    exact Complex.conj_re _
  simp only [map_add, add_apply, hz, hw, hs,
    pair_add_left hay hav (amplitude_add hay hav), pair_add_right hay hav hay,
    pair_add_right hay hav hav, Complex.add_re, hpq] at hsum
  change H x p = _
  linarith only [hsum]

end QG.Scalar.Geometry.Dirichlet
