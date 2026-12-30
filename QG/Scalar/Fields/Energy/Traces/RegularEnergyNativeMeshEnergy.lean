import QG.Scalar.Geometry.Radial.Mesh.RadialFittedVelocityCutoff
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeScalarStrong
import QG.Scalar.Geometry.CalibrationNative.NativeFreeLowSlope
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsTranslation

/-! The installed scalar and tensor mesh in the Fourier energy norm. -/

noncomputable section

open MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Scalar.Geometry
open QG.Canonical.BH.FractionSymbol
open private lpNorm_two_sq_complex from QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap
open private native_project_amplitude from QG.Scalar.Geometry.Radial.Mesh.RadialNativeScalarStrong
open private normAmp_componentwise from QG.Scalar.Geometry.Radial.Mesh.RadialMeshPhysicalNorm
open private radialMeshRadius_add_two from QG.Scalar.Geometry.Radial.Mesh.RadialFittedVelocityCutoff

set_option maxHeartbeats 1200000

private theorem scaledWindow_memLp {s : Schedule} {j : ℕ}
    (W : RadialMeshWindows s j) (i : Fin W.count) {f : Space3 → ℂ}
    (hf : MemLp f 2 volume) :
    MemLp (fun k => W.window i k • f k) 2 volume :=
  hf.of_le_mul (c := 1) ((W.measurable i).aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (.of_forall fun k => by
      rw [norm_smul, Real.norm_eq_abs, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg (f k)) (W.window_abs_le_one i k))

private theorem weightedScalarMesh_le {s : Schedule} {j : ℕ}
    (W : RadialMeshWindows s j) {w : Space3 → ℝ} (hw : Measurable w)
    {c : Fin W.count → ℝ} (hc : ∀ i, 0 < c i)
    {C : ℝ} (hC : 0 ≤ C)
    (hBand : ∀ i k, k ∈ radialMeshBand (W.left i) W.period →
      c i ≤ w k ∧ w k ≤ C * c i)
    {f : Space3 → ℂ} (hf : MemLp f 2 volume)
    (hwf : MemLp (fun k => w k • f k) 2 volume) :
    MemLp (fun k => w k • radialMeshScalarOperator W f k) 2 volume ∧
    lpNorm (fun k => w k • radialMeshScalarOperator W f k) 2 volume ≤
      C * lpNorm (fun k => w k • f k) 2 volume := by
  let : Fact (0 < W.period) := ⟨W.period_pos⟩
  let K := radialMeshCutoff ⌈s.band j ^ (32 : ℕ)⌉₊
  let g (i : Fin W.count) (k : Space3) := W.window i k • f k
  let u (i : Fin W.count) := radialMeshLocalReconstruction W.period (W.left i) K (g i)
  let v (i : Fin W.count) := (radialMeshBand (W.left i) W.period).indicator (fun k => w k • u i k)
  let b (i : Fin W.count) (k : Space3) := W.window i k • (w k • f k)
  have hg (i : Fin W.count) : MemLp (g i) 2 volume := scaledWindow_memLp W i hf
  have hu (i : Fin W.count) : MemLp (u i) 2 volume := radialMeshLocalReconstruction_memLp K _
  have hb (i : Fin W.count) : MemLp (b i) 2 volume := scaledWindow_memLp W i hwf
  have hMeas (i : Fin W.count) : MeasurableSet (radialMeshBand (W.left i) W.period) :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hPoint (i : Fin W.count) (k : Space3) : ‖v i k‖ ≤ C * c i * ‖u i k‖ := by
    by_cases hk : k ∈ radialMeshBand (W.left i) W.period
    · rw [show v i k = w k • u i k from indicator_of_mem hk _, norm_smul,
        Real.norm_of_nonneg ((hc i).le.trans (hBand i k hk).1)]
      exact mul_le_mul_of_nonneg_right (hBand i k hk).2 (norm_nonneg _)
    · rw [show v i k = 0 from indicator_of_notMem hk _, norm_zero]
      exact mul_nonneg (mul_nonneg hC (hc i).le) (norm_nonneg _)
  have hv (i : Fin W.count) : MemLp (v i) 2 volume :=
    (hu i).of_le_mul ((hw.aestronglyMeasurable.smul (hu i).aestronglyMeasurable).indicator (hMeas i))
      (.of_forall (hPoint i))
  have hWeight (i : Fin W.count) : c i * lpNorm (g i) 2 volume ≤ lpNorm (b i) 2 volume := by
    rw [← show lpNorm (c i • g i) 2 volume = c i * lpNorm (g i) 2 volume by
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (hc i).le],
      ← lpNorm_norm (hb i).aestronglyMeasurable 2]
    apply lpNorm_mono_real (hb i).norm
    intro k
    by_cases hk : k ∈ radialMeshBand (W.left i) W.period
    · simp only [g, b, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (hc i).le,
        Real.norm_of_nonneg ((hc i).le.trans (hBand i k hk).1)]
      simpa only [mul_assoc, mul_left_comm] using
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hBand i k hk).1 (norm_nonneg (f k)))
          (norm_nonneg (W.window i k)))
    · simp [g, b, W.supported i k hk]
  have hOne (i : Fin W.count) : lpNorm (v i) 2 volume ≤ C * lpNorm (b i) 2 volume := by
    calc
      _ ≤ lpNorm ((C * c i) • u i) 2 volume := by
        have hMul : MemLp ((C * c i) • u i) 2 volume := (hu i).const_smul _
        rw [← lpNorm_norm hMul.aestronglyMeasurable 2]
        apply lpNorm_mono_real hMul.norm
        intro k
        simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (mul_nonneg hC (hc i).le)] using hPoint i k
      _ = C * (c i * lpNorm (u i) 2 volume) := by
        rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (mul_nonneg hC (hc i).le), mul_assoc]
      _ ≤ C * (c i * lpNorm (g i) 2 volume) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (radialMeshLocalReconstruction_norm_le K (hg i)) (hc i).le) hC
      _ ≤ _ := mul_le_mul_of_nonneg_left (hWeight i) hC
  have hEq : (fun k => w k • radialMeshScalarOperator W f k) =
      fun k => ∑ i, W.window i k • v i k := by
    funext k
    unfold radialMeshScalarOperator
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change w k • (W.window i k • u i k) = W.window i k • v i k
    by_cases hk : k ∈ radialMeshBand (W.left i) W.period
    · rw [show v i k = w k • u i k from indicator_of_mem hk _, smul_comm]
    · simp [W.supported i k hk]
  rw [hEq]
  refine ⟨memLp_finsetSum Finset.univ (fun i _ => scaledWindow_memLp W i (hv i)), ?_⟩
  have hEnergy : (∑ i, lpNorm (b i) 2 volume ^ 2) ≤ lpNorm (fun k => w k • f k) 2 volume ^ 2 := by
    simp_rw [lpNorm_two_sq_complex (hb _).aestronglyMeasurable]
    rw [lpNorm_two_sq_complex hwf.aestronglyMeasurable,
      ← integral_finsetSum _ (fun i _ => (hb i).integrable_norm_pow (by decide))]
    refine integral_mono (integrable_finsetSum _ (fun i _ => (hb i).integrable_norm_pow (by decide)))
      (hwf.integrable_norm_pow (by decide)) (fun k => ?_)
    simp only [b, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (W.contraction k) (by positivity)).trans_eq (one_mul _)
  calc
    _ ≤ Real.sqrt (∑ i, lpNorm (v i) 2 volume ^ 2) :=
      lpNorm_squared_window_sum_le W.window v W.contraction hv
    _ ≤ Real.sqrt (∑ i, (C * lpNorm (b i) 2 volume) ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ lpNorm_nonneg (hOne i) 2))
    _ = C * Real.sqrt (∑ i, lpNorm (b i) 2 volume ^ 2) := by
      simp only [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hEnergy).trans_eq (Real.sqrt_sq lpNorm_nonneg)) hC

private theorem energyWeight_window {s : Schedule} {j : ℕ} (m : ℕ)
    (i : Fin (nativeRadialMeshWindows s j).count) (k : Space3)
    (hk : k ∈ radialMeshBand ((nativeRadialMeshWindows s j).left i)
      (nativeRadialMeshWindows s j).period) :
    let a := radialMeshRadius ((nativeRadialMeshWindows s j).left i)
    let c := Real.sqrt (1 + a ^ 2) ^ m * Real.sqrt (units.hbar * a)
    c ≤ bracket k ^ m * Real.sqrt (units.hbar * ‖k‖) ∧
      bracket k ^ m * Real.sqrt (units.hbar * ‖k‖) ≤ (2 * 4 ^ m) * c := by
  intro a c
  have ha : 0 < a := radialMeshRadius_pos _
  have hlo : a ≤ ‖k‖ := hk.1.le
  have hhi : ‖k‖ ≤ 4 * a := hk.2.trans_eq (radialMeshRadius_add_two _)
  have hBracket : bracket k ≤ 4 * Real.sqrt (1 + a ^ 2) := by
    calc
      _ ≤ Real.sqrt (1 + (4 * a) ^ 2) := Real.sqrt_le_sqrt (by
        exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg k) hhi 2) 1)
      _ ≤ Real.sqrt (4 ^ 2 * (1 + a ^ 2)) := Real.sqrt_le_sqrt (by nlinarith)
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg (4 : ℝ)), Real.sqrt_sq (by norm_num)]
  have hRoot : Real.sqrt (units.hbar * ‖k‖) ≤ 2 * Real.sqrt (units.hbar * a) := by
    calc
      _ ≤ Real.sqrt (units.hbar * (4 * a)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hhi units.quantum.le)
      _ = _ := by
        rw [show units.hbar * (4 * a) = 4 * (units.hbar * a) by ring, Real.sqrt_mul (by norm_num)]
        norm_num
  constructor
  · exact mul_le_mul
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
        (add_le_add_right (pow_le_pow_left₀ ha.le hlo 2) 1)) m)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlo units.quantum.le))
      (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)
  · refine (mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hBracket m) hRoot
      (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [c]
    rw [mul_pow]
    ring

/-- In every Fourier energy order, the exact scalar and Cartesian tensor
mesh has a uniform operator bound. The two powers come from the fixed
two-octave log chart of each individual retained window. The bound is
independent of the infrared radius, bandwidth, and mesh rank. -/
theorem nativeRadialPhysicalProject_toEnergy_le (s : Schedule) (j m : ℕ)
    {z : Amp} (hz : Amplitude z) (hm : X m (toEnergy units z)) :
    X m (toEnergy units (nativeRadialPhysicalProject s j z)) ∧
      xNorm m (toEnergy units (nativeRadialPhysicalProject s j z)) ≤
        (2 * 4 ^ m) * xNorm m (toEnergy units z) := by
  let W := nativeRadialMeshWindows s j
  let C := nativeRadialMeshSpeciesCoordinates s j
  let w (k : Space3) := bracket k ^ m * Real.sqrt (units.hbar * ‖k‖)
  let c (i : Fin W.count) :=
    let a := radialMeshRadius (W.left i)
    Real.sqrt (1 + a ^ 2) ^ m * Real.sqrt (units.hbar * a)
  let A : ℝ := 2 * 4 ^ m
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hw : Measurable w := by unfold w bracket; fun_prop
  have hc (i : Fin W.count) : 0 < c i := by
    dsimp only [c]
    exact mul_pos (pow_pos (Real.sqrt_pos.2 (by positivity)) _)
      (Real.sqrt_pos.2 (mul_pos units.quantum (radialMeshRadius_pos (W.left i))))
  let P := nativeRadialPhysicalProject s j z
  let Y (k : Space3) (a : Component) := w k • radialMeshScalarOperator W (fun p => z p a) k
  let Z := xWeight m (toEnergy units P)
  have hWeighted (f : Amp) (k : Space3) : xWeight m (toEnergy units f) k = w k • f k := by
    simp only [xWeight, toEnergy, weightedAmp, w, smul_smul]
  have hY (a : Component) := weightedScalarMesh_le W hw hc hA (energyWeight_window m)
    (hz.1 a) (by
      convert hm.1 a using 1
      funext k
      exact (congrFun (hWeighted z k) a).symm)
  have hScreen (k : Space3) : Screen k (Z k) := by
    rw [show Z k = w k • P k from hWeighted P k]
    change Screen k (w k • meshProject C.modes (radialMeshGram C.coordinate) z k)
    rw [nativeRadialMeshCoordinate_project_eq_screen C hz]
    let y := radialMeshFibreProjection k (fun a => radialMeshScalarOperator W (fun p => z p a) k)
    change Screen k (w k • y)
    have hSMul : w k • y = (w k : ℂ) • y := by
      funext a
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [hSMul]
    exact screen_smul _ (radialMeshFibreProjection_screen k _)
  have hPoint (k : Space3) : (∑ a, ‖Z k a‖ ^ 2) ≤ ∑ a, ‖Y k a‖ ^ 2 := by
    rw [show Z k = w k • P k from hWeighted P k]
    change (∑ a, ‖(w k • meshProject C.modes (radialMeshGram C.coordinate) z k : Fibre) a‖ ^ 2) ≤ _
    rw [nativeRadialMeshCoordinate_project_eq_screen C hz]
    simpa only [Y, Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum] using
      (mul_le_mul_of_nonneg_left
        (radialMeshFibreProjection_sum_norm_sq_le k
          (fun a => radialMeshScalarOperator W (fun p => z p a) k))
        (sq_nonneg ‖w k‖))
  have hP : Amplitude P := native_project_amplitude s j z
  have hZ (a : Component) : MemLp (fun k => Z k a) 2 volume := by
    have hSum : MemLp (fun k => ∑ b, ‖Y k b‖) 2 volume :=
      memLp_finsetSum Finset.univ (fun b _ => (hY b).1.norm)
    refine hSum.mono' ?_ (.of_forall fun k => ?_)
    · simp only [Z, hWeighted, Pi.smul_apply]
      exact hw.aestronglyMeasurable.smul (hP.1 a).aestronglyMeasurable
    · have hZSq := Finset.single_le_sum (f := fun i => ‖Z k i‖ ^ 2)
        (s := Finset.univ) (fun i _ => sq_nonneg _) (Finset.mem_univ a)
      have hYSq : (∑ i, ‖Y k i‖ ^ 2) ≤ (∑ i, ‖Y k i‖) ^ 2 := by
        rw [pow_two, Finset.sum_mul]
        exact Finset.sum_le_sum (fun i _ => by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun b _ => norm_nonneg (Y k b)) (Finset.mem_univ i))
            (norm_nonneg _))
      exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
        (hZSq.trans ((hPoint k).trans hYSq))
  refine ⟨⟨hZ, .of_forall hScreen⟩, ?_⟩
  change normAmp Z ≤ A * normAmp (xWeight m (toEnergy units z))
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by unfold normAmp; positivity)
  rw [mul_pow, normAmp_componentwise hZ, normAmp_componentwise hm.1, Finset.mul_sum]
  calc
    _ ≤ ∑ a, lpNorm (fun k => Y k a) 2 volume ^ 2 := by
      have hZ₂ (a : Component) := lpNorm_two_sq_complex (hZ a).aestronglyMeasurable
      have hYM (a : Component) : MemLp (fun k => Y k a) 2 volume := (hY a).1
      have hY₂ (a : Component) := lpNorm_two_sq_complex (hYM a).aestronglyMeasurable
      simp only [hZ₂, hY₂]
      rw [← integral_finsetSum _ (fun a _ => (hZ a).integrable_norm_pow (by decide)),
        ← integral_finsetSum _ (fun a _ => (hYM a).integrable_norm_pow (by decide))]
      exact integral_mono (integrable_finsetSum _ (fun a _ => (hZ a).integrable_norm_pow (by decide)))
        (integrable_finsetSum _ (fun a _ => (hYM a).integrable_norm_pow (by decide))) hPoint
    _ ≤ _ := Finset.sum_le_sum (fun a _ => by
      rw [← mul_pow]
      apply pow_le_pow_left₀ lpNorm_nonneg _ 2
      simpa only [Y, hWeighted, Pi.smul_apply] using (hY a).2)

open QG.Canonical.BH (FittedPath native)
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open private toEnergy_native_ae from QG.Scalar.Geometry.CalibrationNative.NativeFreeLowSlope
open private native_affine from QG.Scalar.Geometry.CalibrationNative.NativeLowFittedEnergy
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private native_project_sub from QG.Scalar.Geometry.Radial.Mesh.RadialNativeScalarStrong
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private regularEnergy_translate_sub from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsTranslation
open private dilatedEnergy_eq_weighted from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private amplitude_congr xWeight_congr from QG.Scalar.Geometry.Spacetime.Restart
open Filter
open scoped InnerProductSpace

private theorem energy_translate (x : Space3) (z : Amp) :
    toEnergy units (DS.translate x z) = DS.translate x (toEnergy units z) := by
  funext k i
  simp only [toEnergy, weightedAmp, DS.translate, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

private theorem native_sub (R : ℝ) (j : ℕ) (u v : Amp) :
    native R j (u - v) = native R j u - native R j v := by
  simpa only [neg_smul, one_smul, sub_eq_add_neg] using native_affine R j u v (-1)

/-- Rapid fitted energy accuracy survives the literal full native
projection at every translated activation datum. The estimate uses
no ordinary amplitude norm for the fitted error and is uniform over
all translation centres and both scalar and tensor slots. -/
theorem fittedPath_native_projected_energy_error {J : ℝ}
    {a : QG.Canonical.BH.Pair J} {s : Schedule} (P : FittedPath s a)
    (i : Bool) (m n : ℕ) :
    ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ j, active R j →
      ∀ x : Space3,
        let v := nativeRadialPhysicalProject s j (DS.translate x (native R j (P.z i R t)))
        let w := nativeRadialPhysicalProject s j (DS.translate x (native R j (referencePath a i t)))
        X m (toEnergy units (v - w)) ∧
          xNorm m (toEnergy units (v - w)) ≤ (2 * 4 ^ m) ^ 2 * (R ^ n)⁻¹ := by
  filter_upwards [P.follows i, P.accuracy i m n, eventually_gt_atTop (0 : ℝ)]
    with R hFollows hAccuracy hR t ht j hj x v w
  let z := P.z i R t
  let A := (a.ref i).evolution
  let T := A.launch 8 + t
  let y := referencePath a i t
  let f := DS.translate x (native R j (z - y))
  have hz := NativePlaneLocality.amplitude_native hR j (hFollows t ht).2.1
  have hy : Amplitude (native R j y) := NativePlaneLocality.amplitude_native hR j (A.lift T).2.2.1
  have hfEq : f = DS.translate x (native R j z) - DS.translate x (native R j y) := by
    dsimp only [f]
    rw [native_sub R, regularEnergy_translate_sub]
  have hf : Amplitude f :=
    hfEq.symm ▸ amplitude_sub (amplitude_translated hz x) (amplitude_translated hy x)
  have hL := active_ratio R j hj
  have hL₀ : 0 < R / r j := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hL.1
  have hD := dilatedEnergy_X_active hL
    (x_sub ((hFollows t ht).1 m) ((A.lift T).2.1 m))
  have hEnergy : toEnergy units f =ᵐ[volume] DS.translate x (dilatedEnergy (R / r j) (z - y)) := by
    dsimp only [f]
    rw [energy_translate, dilatedEnergy_eq_weighted hL₀]
    exact (toEnergy_native_ae hR j (z - y)).mono (fun k hk => by simp only [DS.translate, hk])
  have hX : X m (toEnergy units f) :=
    (amplitude_congr (xWeight_congr hEnergy)).mpr (X_translate hD.1 x)
  have hNorm : xNorm m (toEnergy units f) ≤ (2 * 4 ^ m) * (R ^ n)⁻¹ := by
    rw [xNorm_eq_of_ae m hEnergy, xNorm_translate]
    exact hD.2.trans (mul_le_mul_of_nonneg_left (hAccuracy t ht) (by positivity))
  have hDiff : v - w = nativeRadialPhysicalProject s j f := by
    rw [hfEq, native_project_sub s j (amplitude_translated hz x) (amplitude_translated hy x)]
  rw [hDiff]
  obtain ⟨hProjectedX, hProjectedNorm⟩ := nativeRadialPhysicalProject_toEnergy_le s j m hf hX
  exact ⟨hProjectedX, hProjectedNorm.trans
    ((mul_le_mul_of_nonneg_left hNorm (by positivity)).trans_eq (by ring))⟩

end QG.Scalar.Fields
