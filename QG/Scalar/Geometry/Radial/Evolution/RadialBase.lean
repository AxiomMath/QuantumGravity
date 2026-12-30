import QG.Canonical.BlackHoles.FractionSymbol
import QG.Canonical.RadialFields
import QG.Canonical.StrongFields
import QG.Geometry.Constraints.VectorRotation

/-! Conformal regularity and the longitudinal momentum on scalar data. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical
open QG.Canonical.BH.FractionSymbol

private theorem scalar_tensor_fields {y : Amp} (hy : ScalarOnly y) (i j : Axis) :
    position y (tt i j) = 0 ∧ velocity y (tt i j) = 0 := by
  have hn : ∀ᵐ k ∂volume, ∀ i j, y (-k) (tt i j) = 0 :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hy
  constructor <;> funext x
  · unfold position inverseReal
    have he : (∫ k, cis ⟪k,x⟫_ℝ * ((y k (tt i j) + realMate y k (tt i j)) /
        (Real.sqrt 2 * ‖k‖ : ℝ))) = ∫ _ : Space3, (0 : ℂ) := by
      apply integral_congr_ae
      filter_upwards [hy, hn] with k hk hnk
      simp [realMate, hk i j, hnk i j]
    rw [he]
    simp
  · unfold velocity inverseReal
    have he : (∫ k, cis ⟪k,x⟫_ℝ * (-Complex.I * (y k (tt i j) - realMate y k (tt i j)) /
        Real.sqrt 2)) = ∫ _ : Space3, (0 : ℂ) := by
      apply integral_congr_ae
      filter_upwards [hy, hn] with k hk hnk
      simp [realMate, hk i j, hnk i j]
    rw [he]
    simp

def radialLongitudinal (Y : Vector3) (x : Space3) : Mat3 :=
  Matrix.of fun i j => partialD (Y i) j x + partialD (Y j) i x -
    2 / 3 * kr i j * ∑ k, partialD (Y k) k x

theorem scalar_momentum_longitudinal (c : Constants) {y : Amp} (hy : ScalarOnly y) (a : Aux) :
    spatialMomentum c y a = radialLongitudinal a.1.2 := by
  funext x i j
  simp [spatialMomentum, radialLongitudinal, (scalar_tensor_fields hy i j).2]

theorem radialLongitudinal_trace (Y : Vector3) (x : Space3) :
    (radialLongitudinal Y x).trace = 0 := by
  simp only [radialLongitudinal, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, kr,
    Fin.sum_univ_three]
  norm_num
  ring

theorem radialLongitudinal_symm (Y : Vector3) (x : Space3) :
    (radialLongitudinal Y x).IsSymm := by
  ext i j
  change (radialLongitudinal Y x) j i = (radialLongitudinal Y x) i j
  simp only [radialLongitudinal, Matrix.of_apply, kr, eq_comm (a := j) (b := i)]
  ring

theorem scalar_momentum_trace (c : Constants) {y : Amp} (hy : ScalarOnly y) (a : Aux) (x : Space3) :
    (spatialMomentum c y a x).trace = 0 := by
  rw [scalar_momentum_longitudinal c hy, radialLongitudinal_trace]

theorem conformal_stationary_geometry {c : Constants} {y : Amp} {a : Aux} {u : Function3}
    (h : Energy.Stationary c y 0 a) (hy : ScalarOnly y)
    (hu : ∀ x, a.1.1 x = u x ^ 4 - 1) (hn : ∀ x, 0 ≤ u x) :
    spatialMetric c y a = Energy.conformalMetric u ∧ (∀ x, 0 < u x) ∧
      (∀ k : ℕ, ContDiff ℝ k u) ∧ Tendsto u (Bornology.cobounded Space3) (𝓝 1) := by
  have hm := Energy.spatialMetric_conformal_of_scalarOnly (c := c) hy hu
  have hp (x : Space3) : 0 < u x := by
    have hdiag := (h.margins x).1.2 (x := Finsupp.single (0 : Axis) (1 : ℝ)) (by simp)
    have hpow : 0 < (u x)^4 := by
      simpa [hm, Energy.conformalMetric, Matrix.smul_apply] using hdiag
    exact lt_of_le_of_ne (hn x) (by rintro heq; simp [← heq] at hpow)
  have hreg := h.regular a.1.1 (by simp [auxFields])
  have hfour (x : Space3) : 1 + a.1.1 x = u x ^ 4 := by rw [hu]; ring
  have hroot : (fun x => (1 + a.1.1 x) ^ ((4 : ℝ)⁻¹)) = u := by
    funext x
    rw [hfour]
    exact Real.pow_rpow_inv_natCast (hn x) (n := 4) (by decide)
  refine ⟨hm, hp, fun k => ?_, ?_⟩
  · rw [← hroot]
    exact (contDiff_const.add (hreg.1 k)).rpow_const_of_ne
      fun x => by rw [hfour]; exact pow_ne_zero 4 (hp x).ne'
  · rw [← hroot]
    have ht : Tendsto (fun x => (1 : ℝ) + a.1.1 x) (Bornology.cobounded Space3) (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hreg.2.1
    have hc : ContinuousAt (fun r : ℝ => r ^ ((4 : ℝ)⁻¹)) 1 :=
      Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
    have he := hc.tendsto.comp ht
    change Tendsto (fun x => (1 + a.1.1 x) ^ ((4 : ℝ)⁻¹)) _ (𝓝 ((1 : ℝ) ^ ((4 : ℝ)⁻¹))) at he
    simpa only [Real.one_rpow] using he

private theorem inverseReal_radial {f : Space3 → ℂ}
    (hf : ∀ U : Space3 ≃ₗᵢ[ℝ] Space3, ∀ p, f (U p) = f p)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) :
    inverseReal f (U x) = inverseReal f x := by
  unfold inverseReal
  congr 1
  apply congrArg Complex.re
  calc
    (∫ k, cis ⟪k, U x⟫_ℝ * f k) =
        ∫ k, cis ⟪U k, U x⟫_ℝ * f (U k) :=
      (U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
        (fun k => cis ⟪k, U x⟫_ℝ * f k)).symm
    _ = _ := by simp [hf, U.inner_map_map]

theorem radial_scalar_fields {q : Amp} (hq : radialScalar q)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) :
    position (toEnergy units q) sc (U x) = position (toEnergy units q) sc x ∧
    velocity (toEnergy units q) sc (U x) = velocity (toEnergy units q) sc x := by
  have hy (V : Space3 ≃ₗᵢ[ℝ] Space3) (k : Space3) :
      toEnergy units q (V k) sc = toEnergy units q k sc := by
    simp [toEnergy, weightedAmp, hq _ _ (V.norm_map k)]
  have hm (V : Space3 ≃ₗᵢ[ℝ] Space3) (k : Space3) :
      realMate (toEnergy units q) (V k) sc = realMate (toEnergy units q) k sc := by
    rw [realMate, realMate, ← map_neg, hy]
  constructor
  · exact inverseReal_radial (fun V k => by rw [hy, hm, V.norm_map]) U x
  · exact inverseReal_radial (fun V k => by rw [hy, hm]) U x

theorem spherical_is_radial (q : Amp) : radialScalar (spherical q) := by
  intro k k' h
  simp [spherical, sc, h]

theorem scalarOnly_spherical_energy (q : Amp) : ScalarOnly (toEnergy units (spherical q)) :=
  Eventually.of_forall fun x i j => by simp [toEnergy, weightedAmp, spherical, tt]

end QG.Scalar.Geometry
