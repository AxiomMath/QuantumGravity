import QG.Scalar.Geometry.Spacetime.MetricSecondJetLimit
import QG.Scalar.Geometry.MassVariation.MixedVacuumMomentum

/-! Passage of the actual stationary ADM lapse test through a metric
two-jet limit with positive determinant. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Canonical

open private shiftFun ricci3_shiftFun from QG.Geometry.Constraints.TranslateEquations

private def admLapseAt (c : Constants) (H : Metric3) (P : Mat3) (π : ℝ)
    (dφ : Axis → ℝ) (x : Space3) : ℝ :=
  let v := Real.sqrt (H x).det
  c.gamma / v * (dot3 P (H x * P * H x) - (dot3 (H x) P)^2 / 2) -
    v / c.gamma * scalar3 H x + π^2 / (2 * v) +
    v / 2 * (∑ i, ∑ j, (H x)⁻¹ i j * dφ i * dφ j)

theorem translated_stationary_lapse {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (ha : Energy.Stationary c y 0 a) (s x : Space3) :
    admLapseAt c (fun z => spatialMetric c y a (z + s)) (spatialMomentum c y a (x + s))
      (velocity y sc (x + s)) (fun i => partialD (position y sc) i (x + s)) x = 0 := by
  have hR (i j : Axis) : ricci3 (fun z => spatialMetric c y a (z + s)) x i j =
      ricci3 (spatialMetric c y a) (x + s) i j :=
    congrFun (ricci3_shiftFun s (spatialMetric c y a) i j) x
  have he := (stationary_adm_equations hy ha (x + s)).1
  change SpatialSimilarity.scalarResidual c (Energy.data y) (Energy.potentials a) (x + s) = 0 at he
  unfold SpatialSimilarity.scalarResidual at he
  rw [Energy.metric_data, Energy.momentum_data] at he
  simpa only [admLapseAt, scalar3, hR, Energy.data] using he

theorem vacuumLapse_eq_zero_of_jet_limit (c : Constants)
    {H : ℕ → Metric3} {G : Metric3} {x : Space3}
    {P : ℕ → Mat3} {Q : Mat3} {π : ℕ → ℝ} {dφ : ℕ → Axis → ℝ}
    (hH : ∀ n, MatSmooth 2 (H n)) (hG : MatSmooth 2 G) (hx : 0 < (G x).det)
    (h₀ : ∀ i j, Tendsto (fun n => H n x i j) atTop (𝓝 (G x i j)))
    (h₁ : ∀ k i j, Tendsto (fun n => entryD (H n) k i j x) atTop (𝓝 (entryD G k i j x)))
    (h₂ : ∀ k l i j, Tendsto (fun n => partialD (entryD (H n) l i j) k x)
      atTop (𝓝 (partialD (entryD G l i j) k x)))
    (hP : ∀ i j, Tendsto (fun n => P n i j) atTop (𝓝 (Q i j)))
    (hπ : Tendsto π atTop (𝓝 0)) (hφ : ∀ i, Tendsto (fun n => dφ n i) atTop (𝓝 0))
    (hEq : ∀ n, admLapseAt c (H n) (P n) (π n) (dφ n) x = 0) :
    admLapseAt c G Q 0 0 x = 0 := by
  let v (n : ℕ) := Real.sqrt (H n x).det
  let V := Real.sqrt (G x).det
  have hV : 0 < V := Real.sqrt_pos.2 hx
  have hMat : Tendsto (fun n => H n x) atTop (𝓝 (G x)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h₀ i)
  have hInv : Tendsto (fun n => (H n x)⁻¹) atTop (𝓝 ((G x)⁻¹)) := by
    apply (continuousAt_matrix_inv (G x) ?_).tendsto.comp hMat
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hx.ne'
  have hVlim : Tendsto v atTop (𝓝 V) :=
    (Real.continuous_sqrt.tendsto _).comp (continuous_id.matrix_det.continuousAt.tendsto.comp hMat)
  have hI (i j : Axis) := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hInv i) j)
  have hD : Tendsto (fun n => dot3 (H n x) (P n)) atTop (𝓝 (dot3 (G x) Q)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (h₀ i j).mul (hP i j)
  have hQ : Tendsto (fun n => dot3 (P n) (H n x * P n * H n x)) atTop
      (𝓝 (dot3 Q (G x * Q * G x))) := by
    simp only [dot3, Matrix.mul_apply]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hP i j).mul
      (tendsto_finsetSum _ fun l _ =>
        (tendsto_finsetSum _ fun k _ => (h₀ i k).mul (hP k l)).mul (h₀ l j))
  have hR := scalar3_tendsto_of_metric_jet hH hG hx.ne' h₀ h₁ h₂
  have hπlim : Tendsto (fun n => (π n)^2 / (2 * v n)) atTop (𝓝 0) := by
    have h := (hπ.pow 2).div (hVlim.const_mul 2) (mul_ne_zero (by norm_num) hV.ne')
    change Tendsto (fun n => (π n)^2 / (2 * v n)) atTop (𝓝 ((0 : ℝ)^2 / (2 * V))) at h
    rwa [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] at h
  have hφlim : Tendsto (fun n => v n / 2 * ∑ i, ∑ j, (H n x)⁻¹ i j * dφ n i * dφ n j)
      atTop (𝓝 0) := by
    simpa only [mul_zero, Finset.sum_const_zero] using
      (hVlim.div_const 2).mul (tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ => ((hI i j).mul (hφ i)).mul (hφ j))
  have hLim : Tendsto (fun n => admLapseAt c (H n) (P n) (π n) (dφ n) x)
      atTop (𝓝 (admLapseAt c G Q 0 0 x)) := by
    simp only [admLapseAt, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
    exact (((tendsto_const_nhds.div hVlim hV.ne').mul
      (hQ.sub ((hD.pow 2).div_const 2))).sub ((hVlim.div_const c.gamma).mul hR)).add hπlim |>.add hφlim
  exact tendsto_nhds_unique hLim (tendsto_const_nhds.congr fun n => (hEq n).symm)

end QG.Scalar.Geometry
