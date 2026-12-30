import QG.Scalar.Measurements.Stations.AngularModes.StationAngularCross
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularExpansionPoly
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularLattice
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularRaw

/-! Rapid cross-band decay of the true Gram entries. The order-four
operator exactly balances the two factors N⁻² before using separation. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private solid_continuous_integrable from QG.Scalar.Measurements.Area.Focusing.AngularGreen

set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem stationAngularGram_integral {ι : Type} {g : ι → Function3}
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (i j : ι) :
    stationAngularGram g i j =
      ∫ n : Angle, g i n.val * QG.Scalar.Laboratory.applyAngularPoly QG.Scalar.Laboratory.angularFactorPoly (g j) n.val ∂solid := by
  have h := stationOddColumn_gram 1 (hg i).continuous (hg j)
  simp only [Polynomial.eval_one,one_mul] at h
  exact h.tsum_eq

/-- Uniform in the scale, embedding and chosen indices, for every fixed
power, on the whole reciprocal lattice aperture. -/
theorem StationAngularCutoff.gram_rate {O : Disk} {p : ℕ} (T : StationAngularCutoff O p)
    (l₀ A u : ℝ) {D : ℝ} (hD : 0 < D) (r : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ {N : ℕ}, 2 ≤ N → ∀ {k : Scale N}
      (G : StationAngularLattice k p l₀ A u D) (i j : Fin k.cols × Fin k.s),
      i.2 ≠ j.2 → (N:ℝ)^r * |stationAngularGram (fun t => T.raw N (G.m t)) i j| ≤ K := by
  obtain ⟨J,_,B,hB,hExp⟩ :=
    StationAngularExpansion.oddFactor T.bump_smooth T.bump_nonzero_first
  choose C hC hCross using fun t =>
    stationAngularCross T.bump_smooth T.bump_nonzero_first (hB t).1 hD r
  let R := 1+l₀+A+u+D
  refine ⟨∑ t, R^4 * C t,Finset.sum_nonneg (fun t _ => mul_nonneg (by positivity) (hC t)),?_⟩
  intro N hN k G i j hij
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr G.scale
  let l (a : Fin k.cols × Fin k.s) := (p:ℝ) * (G.m a).1
  let v (a : Fin k.cols × Fin k.s) := (p:ℝ) * (G.m a).2
  obtain ⟨ψ,b,hb,he⟩ := hExp (fun _ : Unit => G.m j) G.bounds.1
    (fun _ => G.bounds.2 j) 0 (fun _ => ((N:ℝ)^2)⁻¹)
  let c (t : J) := ((N:ℝ)^2)⁻¹ * b t ()
  let F (t : J) : Function3 := fun x =>
    (T.bump x * stationAngularOsc (l i) (v i) 0 x) *
    (B t x * stationAngularOsc (l j) (v j) (ψ t ()) x)
  have hc (t : J) : |c t| ≤ R^4 := by
    dsimp only [c]
    rw [abs_mul,abs_of_pos (by positivity : 0 < ((N:ℝ)^2)⁻¹)]
    refine (mul_le_mul_of_nonneg_left (hb t ()) (by positivity)).trans_eq ?_
    rw [abs_of_pos (by positivity : 0 < ((N:ℝ)^2)⁻¹)]
    change ((N:ℝ)^2)⁻¹ * ((R*N)^4 * ((N:ℝ)^2)⁻¹) = R^4
    field_simp
  have hi (t : J) : Integrable (fun n : Angle => c t * F t n.val) solid := by
    have hS : ∀ x ∈ tsupport (B t), x 0 ≠ 0 :=
      fun x hx => T.bump_nonzero_first x ((hB t).2 hx)
    have hf : Continuous (F t) :=
      (stationAngularOsc_smooth T.bump_smooth T.bump_nonzero_first _ _ _).continuous.mul
        (stationAngularOsc_smooth (hB t).1 hS _ _ _).continuous
    exact (solid_continuous_integrable hf).const_mul (c t)
  have hFormula (x : Space3) :
      T.raw N (G.m i) x * QG.Scalar.Laboratory.applyAngularPoly QG.Scalar.Laboratory.angularFactorPoly (T.raw N (G.m j)) x =
        ∑ t, c t * F t x := by
    rw [T.raw_apply,StationAngularCutoff.raw,he,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [stationAngularWave,stationAngularPacket,Fintype.sum_unique,
      stationAngularPhase,stationAngularOsc,c,F,l,v]
    ring
  rw [stationAngularGram_integral (fun t => (T.raw_supported N (G.m t)).1)]
  simp_rw [hFormula]
  rw [integral_finsetSum _ (fun t _ => hi t)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  have hF : (N:ℝ)^r * |∫ n : Angle, F t n.val ∂solid| ≤ C t :=
    hCross t hN k hij u (l i) (v i) 0 (l j) (v j) (ψ t ())
      (by dsimp [v]; positivity) (by dsimp [v]; positivity)
      (G.freq i).2.2 (G.freq j).2.2
  rw [integral_const_mul,abs_mul,mul_left_comm]
  exact mul_le_mul (hc t) hF (by positivity) (by positivity)

end QG.Scalar.Measurements.Stations
