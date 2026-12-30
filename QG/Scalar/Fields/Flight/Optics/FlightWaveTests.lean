import QG.Scalar.Fields.Flight.Optics.FlightWavePair

/-! The real wave test identity extends from the annular radial core. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem flight_wave_tests {I : Band} {a b l t : ℝ} {X g : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (P : StationWaveProbes I X b t a l u v g) (c : Constants) (T : Tangent)
    (ha : a < l) (K : StationWaveColumns)
    (h : ∀ i (y : flightRadialCore), ∃ U V,
      FlightWavePair c T (fun w => ⟪stationWaveCoeff ha (P.path w) i,y.val⟫_ℂ) U V ∧
      K i y.val = U + Complex.I • V) :
    P.tests c T ha K := by
  have hInnerConj (f z : Lp ℂ 2 (volume : Measure ℝ)) :
      ⟪stationWaveConj f, stationWaveConj z⟫_ℂ = conj ⟪f,z⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def, ← integral_conj]
    apply integral_congr_ae
    filter_upwards [stationWaveConj_apply f, stationWaveConj_apply z] with r hf hz
    rw [hf, hz, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_conj]
  have hDense : DenseRange flightRadialCore.subtype :=
    stationWaveAnnular_dense.mono (fun z hz => ⟨⟨z, hz⟩, rfl⟩)
  intro w i y
  let lhs (z : Lp ℂ 2 (volume : Measure ℝ)) :=
    (⟪stationWaveTest c T w,K i z⟫_ℂ).im +
      (⟪stationWaveTest c T w,K (i.1,-i.2) (stationWaveConj z)⟫_ℂ).im
  let rhs (z : Lp ℂ 2 (volume : Measure ℝ)) :=
    (⟪stationWaveCoeff ha (P.path w) i,z⟫_ℂ).re
  have hLhs : Continuous lhs :=
    (Complex.continuous_im.comp (continuous_const.inner (K i).continuous)).add
      (Complex.continuous_im.comp
        (continuous_const.inner ((K (i.1,-i.2)).continuous.comp stationWaveConj.continuous)))
  have hRhs : Continuous rhs :=
    Complex.continuous_re.comp (continuous_const.inner continuous_id)
  refine congrFun (hDense.equalizer hLhs hRhs ?_) y
  funext z
  let z' : flightRadialCore := ⟨stationWaveConj z.val, flight_radial_conj z.property⟩
  obtain ⟨U, V, hPair, hK⟩ := h i z
  obtain ⟨U', V', hPair', hK'⟩ := h (i.1,-i.2) z'
  have hReflected (q : Label) :
      ⟪stationWaveCoeff ha (P.path q) (i.1,-i.2),z'.val⟫_ℂ =
        conj ⟪stationWaveCoeff ha (P.path q) i,z.val⟫_ℂ := by
    have hCoeff :
        stationWaveConj (stationWaveCoeff ha (P.path q) i) =
          stationWaveCoeff ha (P.path q) (i.1,-i.2) :=
      stationWaveConj_coeff ha (P.continuous q i.1) i.2
    rw [← hCoeff]
    exact hInnerConj _ _
  have hU : U' = U := flight_wave_unique c T fun q => by
    rw [(hPair' q).1]
    dsimp only
    rw [hReflected q, Complex.conj_re]
    exact (hPair q).1.symm
  have hV : V' = -V := flight_wave_unique c T fun q => by
    rw [(hPair' q).2]
    dsimp only
    rw [hReflected q, Complex.conj_im, inner_neg_right, Complex.neg_im, ← (hPair q).2]
    ring
  have hKConj : K (i.1,-i.2) (stationWaveConj z.val) = U + Complex.I • (-V) := by
    change K (i.1,-i.2) z'.val = _
    rw [hK', hU, hV]
  change lhs z.val = rhs z.val
  calc
    _ = 2 * (⟪stationWaveTest c T w,U⟫_ℂ).im := by
      simp only [lhs, hK, hKConj, smul_neg, inner_add_right, inner_neg_right, Complex.add_im,
        Complex.neg_im]
      ring
    _ = _ := (hPair w).1

end QG.Scalar.Fields
