import QG.Scalar.Fields.Energy.Traces.PhysicalTraceMeshComplement
import QG.Scalar.Geometry.Flow.CutCompact

/-! Energy stability of the same complementary map on the fitted paths. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule activation active units r)
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_sub_le_add)
open private native_project_sub from QG.Scalar.Geometry.Radial.Mesh.RadialNativeScalarStrong
open private native_sub energy_translate from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeMeshEnergy
open private regularEnergy_translate_sub from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsTranslation
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private toEnergy_native_ae from QG.Scalar.Geometry.CalibrationNative.NativeFreeLowSlope
open private dilatedEnergy_eq_weighted from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private amplitude_congr xWeight_congr from QG.Scalar.Geometry.Spacetime.Restart

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private theorem physicalTrace_toEnergy_sub (u v : Amp) :
    toEnergy units (u - v) = toEnergy units u - toEnergy units v := by
  funext k
  exact smul_sub _ _ _

private theorem physicalTrace_highBand_sub (b : ℝ) (u v : Amp) :
    registeredTrace_highBand b (u - v) =
      registeredTrace_highBand b u - registeredTrace_highBand b v := by
  funext k
  by_cases hk : ‖k‖ ≤ b ^ 2 <;> simp [registeredTrace_highBand, hk]

private theorem physicalTrace_highBand_toEnergy (b : ℝ) (u : Amp) :
    toEnergy units (registeredTrace_highBand b u) =
      registeredTrace_highBand b (toEnergy units u) := by
  funext k
  by_cases hk : ‖k‖ ≤ b ^ 2 <;> simp [toEnergy, weightedAmp, registeredTrace_highBand, hk]

/-- The original high cutoff minus the whole mesh is Lipschitz in
weighted Fourier energy. This bound is uniform in the mesh and stage. -/
theorem physicalTrace_native_complement_sub_le (s : Schedule) (j m : ℕ) {u v : Amp}
    (hu : Amplitude u) (hv : Amplitude v) (hE : X m (toEnergy units (u - v))) :
    let Q (z : Amp) := registeredTrace_highBand (s.band j) z - nativeRadialPhysicalProject s j z
    X m (toEnergy units (Q u - Q v)) ∧
      xNorm m (toEnergy units (Q u - Q v)) ≤
        (1 + 2 * 4 ^ m) * xNorm m (toEnergy units (u - v)) := by
  intro Q
  have hDiff : Q u - Q v = Q (u - v) := by
    dsimp only [Q]
    rw [physicalTrace_highBand_sub, native_project_sub s j hu hv]
    abel
  obtain ⟨hP, hPNorm⟩ := nativeRadialPhysicalProject_toEnergy_le s j m (amplitude_sub hu hv) hE
  obtain ⟨hH, hHNorm⟩ := physicalTrace_highBand_energy_le (s.band j) m hE
  rw [hDiff]
  dsimp only [Q]
  rw [physicalTrace_toEnergy_sub, physicalTrace_highBand_toEnergy]
  exact ⟨x_sub hH hP, (xNorm_sub_le_add hH hP).trans
    ((add_le_add hHNorm hPNorm).trans_eq (by ring))⟩

/-- The fitted and reference paths share the complementary estimate
up to the existing arbitrarily high physical-scale fitting accuracy. -/
theorem fittedPath_native_complement_energy_error {J : ℝ}
    {a : QG.Canonical.BH.Pair J} {s : Schedule} (P : FittedPath s a) (i : Bool) (m n : ℕ) :
    ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ j, active R j →
      ∀ x : Space3,
        let v := DS.translate x (native R j (P.z i R t))
        let w := DS.translate x (native R j (referencePath a i t))
        let Q (z : Amp) := registeredTrace_highBand (s.band j) z - nativeRadialPhysicalProject s j z
        X m (toEnergy units (Q v - Q w)) ∧
          xNorm m (toEnergy units (Q v - Q w)) ≤
            ((1 + 2 * 4 ^ m) * (2 * 4 ^ m)) * (R ^ n)⁻¹ := by
  filter_upwards [P.follows i, P.accuracy i m n, eventually_gt_atTop (0 : ℝ)]
    with R hFollows hAccuracy hR t ht j hj x v w Q
  let z := P.z i R t
  let A := (a.ref i).evolution
  let date := A.launch 8 + t
  let y := referencePath a i t
  let f := DS.translate x (native R j (z - y))
  have hz := NativePlaneLocality.amplitude_native hR j (hFollows t ht).2.1
  have hy : Amplitude (native R j y) := NativePlaneLocality.amplitude_native hR j (A.lift date).2.2.1
  have hf : f = v - w := by
    dsimp only [f, v, w, z, y]
    rw [native_sub R, regularEnergy_translate_sub]
  have hL := active_ratio R j hj
  have hL₀ : 0 < R / r j := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hL.1
  have hD := dilatedEnergy_X_active hL
    (x_sub ((hFollows t ht).1 m) ((A.lift date).2.1 m))
  have hEnergy : toEnergy units f =ᵐ[volume] DS.translate x (dilatedEnergy (R / r j) (z - y)) := by
    dsimp only [f]
    rw [energy_translate, dilatedEnergy_eq_weighted hL₀]
    exact (toEnergy_native_ae hR j (z - y)).mono (fun k hk => by simp only [DS.translate, hk])
  have hX : X m (toEnergy units f) :=
    (amplitude_congr (xWeight_congr hEnergy)).mpr (X_translate hD.1 x)
  have hNorm : xNorm m (toEnergy units f) ≤ (2 * 4 ^ m) * (R ^ n)⁻¹ := by
    rw [xNorm_eq_of_ae m hEnergy, xNorm_translate]
    exact hD.2.trans (mul_le_mul_of_nonneg_left (hAccuracy t ht) (by positivity))
  rw [hf] at hX hNorm
  obtain ⟨hV, hB⟩ := physicalTrace_native_complement_sub_le s j m
    (amplitude_translated hz x) (amplitude_translated hy x) hX
  exact ⟨hV, hB.trans
    ((mul_le_mul_of_nonneg_left hNorm (by positivity)).trans_eq (by ring))⟩

end QG.Scalar.Fields
