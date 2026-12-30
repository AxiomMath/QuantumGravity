import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilationOrbit
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization

/-! The physical exterior read across the common dilation of the original occupation chart. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped Classical

namespace QG.Scalar.Binding.PressureFillingDilatedExterior

open PressureFillingDilation (momentumDilation)
open PressureFillingDilationOrbit (dilation_visitOccupation dilation_physicalAmp)
open PressureFillingOneParticle (screened physicalAmp physicalAmp_pair spatialRead embed)
open PressureFillingSemiclassical (exteriorProjection)
open PressureFillingNeutralSpectral (rotation translation spatial rotation_translation)
open PressureFillingOccupationLocalization (column orbit orbit_apply read read_coherent test
  test_short_flight_span_norm)
open QG.Scalar.Microscopic (visitSectors)
open private orbitScreenIso orbit_column occupation_congr
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization
open private actualSectors restLorentz boost_eq charges_bounded_eq spatial_mul spatial_one
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral

variable {c : Constants} (x : Realized c)

private theorem rotation_free (g : VacancySO3) (T : ℝ) (v : x.H.E) :
    rotation x g (x.F.free T v) = x.F.free T (rotation x g v) := by
  let S := actualSectors x
  have hf (u : x.H.E) : x.F.free T u = (freeOrbit (S.fock c.hbar) c.quantum).V (-T, 0) u := by
    rw [← translations_time x.F T, translations_spectral, (freeOrbit _ c.quantum).spectral,
      charges_bounded_eq x (charBB _ _)]
  simp only [hf, PressureFillingNeutralSpectral.rotation, boost_eq x]
  have h := S.boost_translates c.quantum (restLorentz g) (-T, 0) v
  have hTime : (restLorentz g).L (-T, 0) = (-T, 0) := Prod.ext rfl (map_zero (spatial g))
  rwa [hTime] at h

/-- Rotation first is equivalent to rotation last with the spatial offset
pulled back by the same rotation. The free time is unchanged. -/
theorem orbit_rotate_first (g : VacancySO3) (T : ℝ) (y : Space3) (v : x.H.E) :
    translation x y (x.F.free T (rotation x g v)) = orbit x T (g, spatial g⁻¹ y) v := by
  rw [orbit_apply, rotation_translation, ← spatial_mul, mul_inv_cancel, spatial_one, rotation_free]

variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable (W : EuclideanSpace ℂ κ →ₗᵢ[ℂ] screened) {a s : ℝ} (ha : 0 < a) (hs : 0 < s)

/-- The exact same occupation numbers index the chart of length `a / s`. -/
theorem dilation_column (m : κ →₀ ℕ) :
    momentumDilation x s (column x ha W m) = column x (div_pos ha hs) W m := by
  unfold column
  rw [dilation_visitOccupation x hs]
  exact occupation_congr (visitSectors x) _ _ _ _ _ _
    (fun i => EventuallyEq.of_eq (dilation_physicalAmp ha hs (W (EuclideanSpace.basisFun κ ℂ i)))) m

private theorem read_column_dilation {n : ℕ} (m : κ →₀ ℕ)
    (h : m.sum (fun _ k => k) = n) :
    read x (div_pos ha hs) n (column x (div_pos ha hs) W m) = read x ha n (column x ha W m) := by
  let occ : Unit → κ →₀ ℕ := fun _ => m
  let u (i : κ) := W (EuclideanSpace.basisFun κ ℂ i)
  have hN (i : Unit) : (occ i).sum (fun _ k => k) = n := h
  have hRead (a' : ℝ) (ha' : 0 < a') :=
    read_coherent x ha' ({()} : Finset Unit) (fun _ => 1) occ hN u (fun i j => by
      rw [physicalAmp_pair ha', ← Submodule.coe_inner, W.inner_map_map]
      exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun κ ℂ).orthonormal) i j)
  have hLeft := hRead (a / s) (div_pos ha hs)
  have hRight := hRead a ha
  simpa only [Finset.sum_singleton, one_smul, u, occ, column, Function.comp_def] using hLeft.trans hRight.symm

/-- On the entire coherent span after any fixed physical orbit, the exterior
read in the contracted chart is exactly the original read at the same
coordinate radius. This is physical radius `(a / s) * r` after dilation. -/
theorem test_dilation_orbit {ι : Type} {n : ℕ} (T r : ℝ) (q : VacancySO3 × Space3)
    (occ : ι → κ →₀ ℕ) (hn : ∀ j, (occ j).sum (fun _ m => m) = n)
    {v : x.H.E} (hv : v ∈ Submodule.span ℂ (Set.range (fun i => column x ha W (occ i)))) :
    test x (div_pos ha hs) r n (momentumDilation x s (orbit x T q v)) =
      test x ha r n (orbit x T q v) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i, rfl⟩
    rw [orbit_column x ha c.quantum, dilation_column x _ ha hs]
    apply congrArg (PressureFillingOccupationLocalization.exterior r n)
    exact read_column_dilation x _ ha hs (occ i) (hn i)
  · simp only [map_zero]
  · intro u v _ _ hu hv
    simp only [map_add, hu, hv]
  · intro z u _ hu
    simp only [map_smul, hu]

/-- The entire originally occupied span obeys the one-particle short-flight
bound in the contracted physical chart, with only degree and spin losses. -/
theorem test_dilated_short_flight {ι : Type} {n : ℕ} (T r : ℝ) (g : VacancySO3) (y : Space3)
    {b ε : ℝ} (hε : 0 ≤ ε) (hr : b + ‖(-(c.length / a) • y : Space3)‖ ≤ r)
    (occ : ι → κ →₀ ℕ) (hn : ∀ j, (occ j).sum (fun _ m => m) = n)
    (hOne : ∀ u i, ‖exteriorProjection b (spatialRead x a (x.F.free T (embed x ha (W u))) i)‖
      ≤ ε * ‖u‖)
    {v : x.H.E} (hv : v ∈ Submodule.span ℂ (Set.range (fun i => column x ha W (occ i)))) :
    ‖test x (div_pos ha hs) r n (momentumDilation x s (translation x y
      (x.F.free T (rotation x g v))))‖ ≤
      ((n : ℝ) * Real.sqrt (Fintype.card Component : ℝ) *
        (Real.sqrt (Fintype.card Component : ℝ) * ε)) * ‖v‖ := by
  let q := (g, spatial g⁻¹ y)
  have hShift : b + ‖(-(c.length / a) • q.2 : Space3)‖ ≤ r := by
    simpa only [q, norm_smul, LinearIsometryEquiv.norm_map] using hr
  rw [orbit_rotate_first, test_dilation_orbit x W ha hs T r q occ hn hv]
  exact (((test x ha r n).comp ((orbit x T q).toLinearIsometry.toContinuousLinearMap.comp
    (Submodule.span ℂ (Set.range (fun i => column x ha W (occ i)))).subtypeL)).le_of_opNorm_le
      (test_short_flight_span_norm x ha c.quantum T q hShift occ hn W hε hOne) ⟨v, hv⟩)

end QG.Scalar.Binding.PressureFillingDilatedExterior
