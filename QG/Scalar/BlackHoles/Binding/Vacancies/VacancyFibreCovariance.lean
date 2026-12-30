import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Orthogonal covariance of the explicit fixed-total vacancy fibres. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel
open scoped BigOperators ENNReal InnerProductSpace Pointwise Classical

namespace QG.Scalar.Binding

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def sphereMap (L : E ≃ₗᵢ[ℝ] E) (u : Metric.sphere (0 : E) 1) :
    Metric.sphere (0 : E) 1 :=
  ⟨L u.val, by simpa only [Metric.mem_sphere, dist_zero_right, L.norm_map] using u.property⟩

private theorem sphereMap_measurable (L : E ≃ₗᵢ[ℝ] E) : Measurable (sphereMap L) :=
  (L.continuous.measurable.comp measurable_subtype_coe).subtype_mk

omit [MeasurableSpace E] [BorelSpace E] in
private theorem sphereMap_radial_preimage (L : E ≃ₗᵢ[ℝ] E) (S : Set (Metric.sphere (0 : E) 1)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereMap L ⁻¹' S)) =
      L ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' S)) := by
  ext x
  constructor
  · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨r, hr, L u.val, ⟨sphereMap L u, hu, rfl⟩, (L.map_smul r u.val).symm⟩
  · rintro ⟨r, hr, y, ⟨v, hv, rfl⟩, he⟩
    let u := sphereMap L.symm v
    have hu : sphereMap L u = v := Subtype.ext (L.apply_symm_apply v.val)
    refine ⟨r, hr, u.val, ⟨u, ?_, rfl⟩, L.injective ?_⟩
    · change sphereMap L u ∈ S
      rwa [hu]
    · rw [L.map_smul]
      simpa only [show L u.val = v.val from L.apply_symm_apply _] using he

/-- Any volume-preserving real linear isometry preserves the angular measure
obtained by polar disintegration of that volume. -/
private theorem sphereMap_measurePreserving (L : E ≃ₗᵢ[ℝ] E) {μ : Measure E}
    (hL : MeasurePreserving L μ μ) :
    MeasurePreserving (sphereMap L) μ.toSphere μ.toSphere := by
  refine ⟨sphereMap_measurable L, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply (sphereMap_measurable L) hS,
    μ.toSphere_apply' (sphereMap_measurable L hS), μ.toSphere_apply' hS,
    sphereMap_radial_preimage L]
  have hrad := congrArg (fun ν : Measure E =>
    ν (Ioo (0 : ℝ) 1 • (Subtype.val '' S))) hL.map_eq
  let e : E ≃ᵐ E := ⟨L.toEquiv, L.continuous.measurable, L.symm.continuous.measurable⟩
  change (μ.map e) (Ioo (0 : ℝ) 1 • (Subtype.val '' S)) = _ at hrad
  rw [e.map_apply] at hrad
  exact congrArg (fun m : ℝ≥0∞ => (Module.finrank ℝ E : ℝ≥0∞) * m) hrad

end Sphere

/-- Apply a single spatial linear isometry to every labelled momentum leg. -/
def vacancyShellIsometry (L : Space3 ≃ₗᵢ[ℝ] Space3) (n : ℕ) :
    Shell n ≃ₗᵢ[ℝ] Shell n where
  toLinearEquiv := LinearEquiv.piCongrRight fun _ : Fin n => L.toLinearEquiv
  norm_map' k := by
    simp only [Pi.norm_def, LinearEquiv.piCongrRight_apply]
    change (↑(Finset.univ.sup fun i => ‖L (k i)‖₊) : ℝ) = _
    simp only [L.nnnorm_map]

@[simp] theorem vacancyShellIsometry_apply {n : ℕ} (L : Space3 ≃ₗᵢ[ℝ] Space3)
    (k : Shell n) (i : Fin n) :
    vacancyShellIsometry L n k i = L (k i) := rfl

theorem vacancyShellIsometry_measurePreserving (L : Space3 ≃ₗᵢ[ℝ] Space3) (n : ℕ) :
    MeasurePreserving (vacancyShellIsometry L n) volume volume :=
  measurePreserving_pi _ _ (fun _ : Fin n => L.measurePreserving)

/-- The same spatial action on the angular variable of the Cartesian
relative-momentum chart. -/
def vacancyDirectionIsometry (L : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} :
    VacancyDirection n → VacancyDirection n :=
  sphereMap (vacancyShellIsometry L n)

theorem vacancyDirectionIsometry_measurePreserving (L : Space3 ≃ₗᵢ[ℝ] Space3) (n : ℕ) :
    MeasurePreserving (vacancyDirectionIsometry L)
      (vacancyDirectionMeasure n) (vacancyDirectionMeasure n) :=
  sphereMap_measurePreserving _ (vacancyShellIsometry_measurePreserving L n)

/-- The simultaneous spatial action fixes physical energy and transforms
the total spatial momentum by the same isometry as each leg. -/
def vacancyIsometryTotals (L : Space3 ≃ₗᵢ[ℝ] Space3) (z : ℝ × Space3) : ℝ × Space3 :=
  (z.1, L z.2)

private theorem vacancyRestClose_isometry {n : ℕ} (L : Space3 ≃ₗᵢ[ℝ] Space3) (q : Shell n) :
    vacancyRestClose (vacancyShellIsometry L n q) =
      vacancyShellIsometry L (n + 1) (vacancyRestClose q) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [vacancyRestClose, Fin.snoc_last, vacancyShellIsometry_apply, map_neg, map_sum]
  · simp only [vacancyRestClose, Fin.snoc_castSucc, vacancyShellIsometry_apply]

private theorem vacancyMoved_isometry {n : ℕ} (c : Constants) (L : Space3 ≃ₗᵢ[ℝ] Space3)
    (p : Space3) (r : ℝ) (y : Shell (n + 1)) :
    vacancyMoved c (L p) r (vacancyShellIsometry L (n + 1) y) =
      vacancyShellIsometry L (n + 1) (vacancyMoved c p r y) := by
  funext i
  simp only [vacancyMoved, vacancyCentre, vacancyShellIsometry_apply, map_add, map_smul]

theorem vacancyTotals_isometry {n : ℕ} (c : Constants) (L : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell n) :
    vacancyTotals c (vacancyShellIsometry L n k) = vacancyIsometryTotals L (vacancyTotals c k) := by
  apply Prod.ext
  · simp only [vacancyTotals, vacancyIsometryTotals, BH.Body.energy, BH.frequency,
      vacancyShellIsometry_apply, L.norm_map]
  · simp only [vacancyTotals, vacancyIsometryTotals, BH.Body.momentum, vacancyShellIsometry_apply,
      map_smul, map_sum]

private theorem vacancyMovingEnergy_isometry {n : ℕ} (c : Constants)
    (L : Space3 ≃ₗᵢ[ℝ] Space3) (p : Space3) (r : ℝ) (y : Shell (n + 1)) :
    vacancyMovingEnergy c (L p) (vacancyShellIsometry L (n + 1) y) r =
      vacancyMovingEnergy c p y r := by
  simpa only [vacancyMovingEnergy, vacancyMoved_isometry, vacancyIsometryTotals, vacancyTotals] using
    congrArg Prod.fst (vacancyTotals_isometry c L (vacancyMoved c p r y))

theorem vacancyMovingRadius_isometry {n : ℕ} (c : Constants) (L : Space3 ≃ₗᵢ[ℝ] Space3)
    (z : ℝ × Space3) (u : VacancyDirection n) :
    vacancyMovingRadius c (vacancyIsometryTotals L z) (vacancyDirectionIsometry L u) =
      vacancyMovingRadius c z u := by
  have hd : ‖(vacancyIsometryTotals L z).2‖ < (vacancyIsometryTotals L z).1 ↔
      ‖z.2‖ < z.1 := by simp [vacancyIsometryTotals]
  by_cases hz : ‖z.2‖ < z.1
  · let v := vacancyDirectionIsometry L u
    obtain ⟨r, _, hr⟩ := vacancyMovingRadius_exists c (vacancyIsometryTotals L z).2
      (vacancyRestClose v.val) (vacancyRestRate_pos c v) (hd.2 hz)
    refine (hr _ (vacancyMovingRadius_spec c (hd.2 hz) v)).trans (hr _
      ⟨(vacancyMovingRadius_spec c hz u).1, ?_⟩).symm
    change vacancyMovingEnergy c (L z.2)
      (vacancyRestClose (vacancyShellIsometry L n u.val)) (vacancyMovingRadius c z u) = z.1
    rw [vacancyRestClose_isometry, vacancyMovingEnergy_isometry]
    exact (vacancyMovingRadius_spec c hz u).2
  · simp only [vacancyMovingRadius, hd, dite_eq_right hz]

theorem vacancyMovingAtTotals_isometry {n : ℕ} (c : Constants) (L : Space3 ≃ₗᵢ[ℝ] Space3)
    (z : ℝ × Space3) (u : VacancyDirection n) :
    vacancyMovingAtTotals c (vacancyIsometryTotals L z) (vacancyDirectionIsometry L u) =
      vacancyShellIsometry L (n + 1) (vacancyMovingAtTotals c z u) := by
  unfold vacancyMovingAtTotals
  rw [vacancyMovingRadius_isometry]
  change vacancyMoved c (L z.2) (vacancyMovingRadius c z u)
    (vacancyRestClose (vacancyShellIsometry L n u.val)) =
      vacancyShellIsometry L (n + 1) (vacancyMoved c z.2 (vacancyMovingRadius c z u) (vacancyRestClose u.val))
  rw [vacancyRestClose_isometry, vacancyMoved_isometry]

theorem vacancyMovingDensity_isometry {n : ℕ} (c : Constants) (L : Space3 ≃ₗᵢ[ℝ] Space3)
    (z : ℝ × Space3) (u : VacancyDirection n) :
    vacancyMovingDensity c (vacancyIsometryTotals L z) (vacancyDirectionIsometry L u) =
      vacancyMovingDensity c z u := by
  have hrest : vacancyRestClose (vacancyDirectionIsometry L u).val =
      vacancyShellIsometry L (n + 1) (vacancyRestClose u.val) :=
    vacancyRestClose_isometry L u.val
  unfold vacancyMovingDensity
  rw [vacancyMovingAtTotals_isometry, vacancyMovingRadius_isometry, hrest]
  have hdom : (‖(vacancyIsometryTotals L z).2‖ < (vacancyIsometryTotals L z).1 ∧
      ∀ i, vacancyShellIsometry L (n + 1) (vacancyMovingAtTotals c z u) i ≠ 0) ↔
      (‖z.2‖ < z.1 ∧ ∀ i, vacancyMovingAtTotals c z u i ≠ 0) := by
    simp only [vacancyIsometryTotals, L.norm_map, vacancyShellIsometry_apply]
    exact and_congr_right (fun _ => forall_congr' (fun _ => not_congr L.map_eq_zero_iff))
  by_cases hz : ‖z.2‖ < z.1 ∧ ∀ i, vacancyMovingAtTotals c z u i ≠ 0
  · rw [ite_eq_left (hdom.2 hz), ite_eq_left hz]
    congr 2
    change (c.length * ∑ i, ⟪L (vacancyMovingAtTotals c z u i), L (vacancyRestClose u.val i)⟫_ℝ /
        ‖L (vacancyMovingAtTotals c z u i)‖) =
      c.length * ∑ i, ⟪vacancyMovingAtTotals c z u i, vacancyRestClose u.val i⟫_ℝ /
        ‖vacancyMovingAtTotals c z u i‖
    simp only [L.inner_map_map, L.norm_map]
  · rw [ite_eq_right (fun h => hz (hdom.1 h)), ite_eq_right hz]

/-- Pushforward under simultaneous spatial isometries carries the actual
moving fibre to the fibre at the transformed totals, at every energy and
momentum. This uses the explicit radial density on each angular direction. -/
theorem vacancyMovingFibre_isometry {n : ℕ} (c : Constants) (L : Space3 ≃ₗᵢ[ℝ] Space3)
    (z : ℝ × Space3) :
    Measure.map (vacancyShellIsometry L (n + 1)) (vacancyMovingFibre c z) =
      vacancyMovingFibre c (vacancyIsometryTotals L z) := by
  apply Measure.ext_of_lintegral
  intro f hf
  let z' := vacancyIsometryTotals L z
  let g := fun u : VacancyDirection n => vacancyMovingDensity c z' u * f (vacancyMovingAtTotals c z' u)
  have hK (w : ℝ × Space3) : Measurable (vacancyMovingAtTotals c (n := n) w) :=
    (vacancyMovingAtTotals_measurable c n).comp (measurable_const.prodMk measurable_id)
  have hW (w : ℝ × Space3) : Measurable (vacancyMovingDensity c (n := n) w) :=
    Measurable.of_uncurry_left (f := fun w (u : VacancyDirection n) => vacancyMovingDensity c w u)
      (vacancyMovingDensity_measurable c n)
  have hL := (vacancyShellIsometry L (n + 1)).continuous.measurable
  have hfL : Measurable (fun k : Shell (n + 1) => f (vacancyShellIsometry L (n + 1) k)) :=
    hf.comp hL
  have hfK : Measurable (fun u : VacancyDirection n =>
      f (vacancyShellIsometry L (n + 1) (vacancyMovingAtTotals c z u))) :=
    hfL.comp (hK z)
  have hfK' : Measurable (fun u : VacancyDirection n => f (vacancyMovingAtTotals c z' u)) :=
    hf.comp (hK z')
  have hg : Measurable g := (hW z').mul (hf.comp (hK z'))
  rw [lintegral_map hf hL]
  simp only [vacancyMovingFibre, lintegral_smul_measure]
  rw [lintegral_map hfL (hK z), lintegral_map hf (hK z'),
    lintegral_withDensity_eq_lintegral_mul _ (hW z) hfK,
    lintegral_withDensity_eq_lintegral_mul _ (hW z') hfK']
  change _ = ENNReal.ofReal ((c.length ^ 3)⁻¹) •
    ∫⁻ u, g u ∂vacancyDirectionMeasure n
  rw [← (vacancyDirectionIsometry_measurePreserving L n).lintegral_comp hg]
  congr 1
  apply lintegral_congr
  intro u
  simp only [Pi.mul_apply, g, z', vacancyMovingDensity_isometry, vacancyMovingAtTotals_isometry]

/-- Reflection covariance of the constructed physical fibre, including the
zero extension at totals outside the future timelike cone. -/
theorem vacancyMovingFibre_reflect {n : ℕ} (c : Constants) (z : ℝ × Space3) :
    Measure.map (fun k : Shell (n + 1) => -k) (vacancyMovingFibre c z) =
      vacancyMovingFibre c (vacancyReflectTotals z) :=
  vacancyMovingFibre_isometry c (LinearIsometryEquiv.neg ℝ (E := Space3)) z

/-- Simultaneous proper rotations carry the actual fibre to the rotated
total spatial momentum at the same physical energy. -/
theorem vacancyMovingFibre_rotate {n : ℕ} (c : Constants) (R : VacancyRotation) (z : ℝ × Space3) :
    Measure.map (vacancyAct (n := n + 1) R (Equiv.refl _)) (vacancyMovingFibre c z) =
      vacancyMovingFibre c (z.1, R.val z.2) :=
  vacancyMovingFibre_isometry c R.val z

theorem vacancyPhysicalDisintegration_reflect (c : Constants) (n : ℕ) [NeZero n]
    (z : ℝ × Space3) :
    Measure.map (fun k : Shell (n + 1) => -k) ((vacancyPhysicalDisintegration c n).atTotals z) =
      (vacancyPhysicalDisintegration c n).atTotals (vacancyReflectTotals z) :=
  vacancyMovingFibre_reflect c z

/-- The coarea-normalized physical wave intertwines conjugation and
momentum reflection for reflection-symmetric coefficients and two
reflected patch sides. -/
theorem vacancyPhysicalCopyWave_reflect {c : Constants} {n : ℕ} [NeZero n]
    {S : Set (Shell (n + 1))} (hS : MeasurableSet S) {f : ℝ × Space3 → ℂ}
    (hf : ∀ z, f (vacancyReflectTotals z) = star (f z)) (k : Shell (n + 1)) :
    vacancyCopyWave (vacancyPhysicalDisintegration c n) S ((fun q : Shell (n + 1) => -q) '' S) f (-k) =
      star (vacancyCopyWave (vacancyPhysicalDisintegration c n) S
        ((fun q : Shell (n + 1) => -q) '' S) f k) :=
  vacancyCopyWave_reflect (vacancyPhysicalDisintegration c n)
    (vacancyPhysicalDisintegration_reflect c n) hS hf k

end QG.Scalar.Binding
