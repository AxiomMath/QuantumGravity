import QG.Scalar.Scattering.Trees.Vertices.JetMetric

/-! Metric coefficient recursions commute with coefficient-ring evaluation. -/

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι K L : Type} [DecidableEq ι]

section Rings

variable [CommRing K] [CommRing L]

theorem map_metricEta (f : K →+* L) :
    f.mapMatrix (metricEta : Matrix Index Index K) = metricEta := by
  simp only [RingHom.mapMatrix_apply, metricEta, Matrix.diagonal_map (map_zero f)]
  apply congrArg Matrix.diagonal
  funext i
  by_cases h : i = 0 <;> simp [h]

/-- The inverse-metric recursion commutes with entrywise ring homomorphisms. -/
theorem map_inverseMetricJet (f : K →+* L) (g : Finset ι → Matrix Index Index K) (A : Finset ι) :
    f.mapMatrix (inverseMetricJet g A) = inverseMetricJet (fun B => f.mapMatrix (g B)) A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain rfl | hA := A.eq_empty_or_nonempty
    · simp only [inverseMetricJet_empty, map_metricEta]
    rw [inverseMetricJet_nonempty g A hA, inverseMetricJet_nonempty _ A hA,
      map_mul, map_neg, map_metricEta, map_sum]
    apply congrArg (fun M : Matrix Index Index L => -M * metricEta)
    exact Finset.sum_congr rfl fun B hB => by rw [map_mul, ih B (Finset.mem_ssubsets.mp hB)]

/-- The determinant convolution commutes with entrywise ring homomorphisms. -/
theorem map_metricDeterminantJet (f : K →+* L) (g : Finset ι → Matrix Index Index K) (A : Finset ι) :
    f (metricDeterminantJet g A) = metricDeterminantJet (fun B => f.mapMatrix (g B)) A := by
  simp only [metricDeterminantJet, map_sum, map_mul, map_intCast, RingHom.mapMatrix_apply, Matrix.map_apply]

/-- Evaluation of the volume recursion also evaluates its supplied multiplier. -/
theorem map_volumeFactorJetWithHalf (f : K →+* L) (half : K) (d : Finset ι → K) (A : Finset ι) :
    f (volumeFactorJetWithHalf half d A) = volumeFactorJetWithHalf (f half) (fun B => f (d B)) A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain rfl | hA := A.eq_empty_or_nonempty
    · simp only [volumeFactorJetWithHalf_empty, map_one]
    rw [volumeFactorJetWithHalf_nonempty half d A hA, volumeFactorJetWithHalf_nonempty _ _ A hA,
      map_mul, map_sub, map_neg, map_sum]
    apply congrArg (fun s : L => (-f (d A) - s) * f half)
    refine Finset.sum_congr rfl fun B hB => ?_
    obtain ⟨hB0, hBproper⟩ := Finset.mem_erase.mp hB
    have hBA := Finset.mem_ssubsets.mp hBproper
    have hcomplement := Finset.sdiff_ssubset hBA.subset (Finset.nonempty_iff_ne_empty.mpr hB0)
    rw [map_mul, ih B hBA, ih (A \ B) hcomplement]

end Rings

/-- A field homomorphism preserves the reciprocal of `2` used by the volume recursion. -/
theorem map_volumeFactorJet [Field K] [Field L] (f : K →+* L) (d : Finset ι → K) (A : Finset ι) :
    f (volumeFactorJet d A) = volumeFactorJet (fun B => f (d B)) A := by
  simp only [volumeFactorJet_eq_withHalf, map_volumeFactorJetWithHalf, map_inv₀, map_ofNat]

end QG.Scalar.Scattering
