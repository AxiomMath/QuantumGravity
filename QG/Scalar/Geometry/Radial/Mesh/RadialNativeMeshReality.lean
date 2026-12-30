import QG.Scalar.Geometry.Radial.Mesh.RadialMeshPhysicalMode
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshStageInstallPhysical

/-! The exact native scalar and Cartesian TT matrix commutes with reality. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH Boson QG.Scalar.Barriers QG.Canonical.BH.FractionSymbol
open private nativeModeProfile from QG.Scalar.Geometry.Radial.Mesh.RadialMeshPhysicalMode

set_option maxHeartbeats 950000
set_option synthInstance.maxSize 2048

private def flipLogFrequency : Equiv.Perm RadialMeshIndex where
  toFun q := (-q.1, q.2)
  invFun q := (-q.1, q.2)
  left_inv q := by simp
  right_inv q := by simp

private def flipWindowFrequency (s : Schedule) (j : ℕ) :
    Equiv.Perm (Fin (nativeRadialMeshWindows s j).count × (nativeRadialMeshWindows s j).Cutoff) :=
  (Equiv.refl _).prodCongr (flipLogFrequency.subtypeEquiv fun q => by
    change q ∈ radialMeshCutoff _ ↔ flipLogFrequency q ∈ radialMeshCutoff _
    simp only [radialMesh_mem_cutoff, logAngularOrder, flipLogFrequency, Equiv.coe_fn_mk,
      Int.natAbs_neg])

private def phase (l : ℕ) : ℂ := (-1 : ℂ) ^ l

private theorem phase_unit (l : ℕ) : conj (phase l) * phase l = 1 := by
  simp only [phase, map_pow, map_neg, map_one]
  rw [← mul_pow]
  norm_num

private theorem nativeModeProfile_mate (m : ℤ) (q : RadialMeshIndex) (k : Space3) :
    conj (nativeModeProfile m q (-k)) = phase q.2.1 * nativeModeProfile m (flipLogFrequency q) k := by
  have hy : modes.Y q.2.1 q.2.2 (-(‖k‖⁻¹ • k)) =
      (-1 : ℝ) ^ q.2.1 * modes.Y q.2.1 q.2.2 (‖k‖⁻¹ • k) := by
    simpa only [neg_one_smul] using modes.homogeneous q.2.1 q.2.2 (-1) (‖k‖⁻¹ • k)
  simp only [nativeModeProfile, flipLogFrequency, Equiv.coe_fn_mk, norm_neg, smul_neg, hy,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    map_mul, Complex.conj_ofReal, ← fourier_neg, phase, map_pow, map_neg, map_one]
  ring

private theorem native_window_mode_mate {s : Schedule} {j : ℕ}
    (q : Fin (nativeRadialMeshWindows s j).count × (nativeRadialMeshWindows s j).Cutoff) :
    realMate ((nativeRadialMeshWindows s j).mode q) =
      phase q.2.val.2.1 • (nativeRadialMeshWindows s j).mode (flipWindowFrequency s j q) := by
  funext k a
  rcases a with a | ⟨⟩
  · simp [realMate, RadialMeshWindows.mode, radialMeshWindowMode, sc]
  · change conj ((nativeRadialMeshWindows s j).mode q (-k) sc) =
      phase q.2.val.2.1 * (nativeRadialMeshWindows s j).mode (flipWindowFrequency s j q) k sc
    rw [nativeRadialMeshWindowMode_scalar_formula, nativeRadialMeshWindowMode_scalar_formula]
    exact nativeModeProfile_mate _ _ _

private theorem polar_neg (b a : Component) (k : Space3) :
    DS.polar b (-k) a = DS.polar b k a := by
  have hP : Project (-k) = Project k := by
    ext i j
    simp [Project, PiLp.neg_apply]
  cases b <;> cases a <;> simp [DS.polar, TTproject, hP]

private def flipTTFrequency (s : Schedule) (j : ℕ) : Equiv.Perm (NativeRadialMeshTTIndex s j) :=
  (flipWindowFrequency s j).prodCongr (Equiv.refl _)

private theorem native_tt_mode_mate {s : Schedule} {j : ℕ} (q : NativeRadialMeshTTIndex s j) :
    realMate (nativeRadialMeshTTMode q) =
      phase q.1.2.val.2.1 • nativeRadialMeshTTMode (flipTTFrequency s j q) := by
  funext k a
  have h := congrFun (congrFun (native_window_mode_mate q.1) k) sc
  change conj ((nativeRadialMeshWindows s j).mode q.1 (-k) sc) =
    phase q.1.2.val.2.1 * (nativeRadialMeshWindows s j).mode (flipWindowFrequency s j q.1) k sc at h
  simp only [realMate, nativeRadialMeshTTMode, map_mul, Complex.conj_ofReal, polar_neg, h,
    Pi.smul_apply, smul_eq_mul, flipTTFrequency, Equiv.prodCongr_apply, Equiv.refl_apply,
    Prod.map_fst, Prod.map_snd]
  ring

private theorem mate_rankOne_sum {ι : Type*} [Fintype ι] (v : ι → Amp)
    (hv : ∀ i, Amplitude (v i)) (π : Equiv.Perm ι)
    (p : ι → ℂ) (hp : ∀ i, conj (p i) * p i = 1)
    (hπ : ∀ i, realMate (v i) = p i • v (π i))
    {z : Amp} (hz : Amplitude z) :
    (∑ i, pairAmp (v i) (realMate z) • v i) =
      realMate (∑ i, pairAmp (v i) z • v i) := by
  have hPair (i : ι) : conj (pairAmp (v i) z) = conj (p i) * pairAmp (v (π i)) (realMate z) := by
    rw [← mate_pair, hπ, ← ampLp_inner (amplitude_smul _ (hv _)) (mate_valid hz),
      ampLp_smul _ (hv _), inner_smul_left, ampLp_inner (hv _) (mate_valid hz)]
  funext k a
  simp only [realMate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  rw [← Equiv.sum_comp π (fun i => pairAmp (v i) (realMate z) * v i k a)]
  apply Finset.sum_congr rfl
  intro i _
  have he := congrFun (congrFun (hπ i) k) a
  change conj (v i (-k) a) = p i * v (π i) k a at he
  rw [he, hPair]
  linear_combination -(pairAmp (v (π i)) (realMate z) * v (π i) k a) * hp i

/-- The full native operator (scalar plus the Cartesian tensor
compression) commutes pointwise with the Fourier reality involution
on the physical L² domain. -/
theorem nativeRadialPhysicalProject_mate (s : Schedule) (j : ℕ) {z : Amp} (hz : Amplitude z) :
    nativeRadialPhysicalProject s j (realMate z) =
      realMate (nativeRadialPhysicalProject s j z) := by
  let W := nativeRadialMeshWindows s j
  let C := nativeRadialMeshSpeciesCoordinates s j
  let v := Sum.elim W.mode (nativeRadialMeshTTMode (s := s) (j := j))
  let π := (flipWindowFrequency s j).sumCongr (flipTTFrequency s j)
  let p := Sum.elim (fun q : Fin W.count × W.Cutoff => phase q.2.val.2.1)
    (fun q : NativeRadialMeshTTIndex s j => phase q.1.2.val.2.1)
  change meshProject C.modes (radialMeshGram C.coordinate) (realMate z) =
    realMate (meshProject C.modes (radialMeshGram C.coordinate) z)
  rw [radialMeshCoordinate_project_eq_rankOne C (mate_valid hz),
    radialMeshCoordinate_project_eq_rankOne C hz]
  apply mate_rankOne_sum v (fun q => ?_) π p (fun q => ?_) (fun q => ?_) hz
  · rcases q with q | q
    · exact nativeRadialMeshWindowMode_amplitude q
    · exact nativeRadialMeshTTMode_amplitude q
  · rcases q with q | q <;> exact phase_unit _
  · rcases q with q | q
    · exact native_window_mode_mate q
    · exact native_tt_mode_mate q

end QG.Scalar.Geometry
