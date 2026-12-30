import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadJointFaces
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadJointNorm
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointInputs
import QG.Scalar.Dynamics.Radiation.Shares.BroadExcluded
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadEnergy
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadProjection
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadLocalClip

/-! Restoration on arbitrary joint columns, keeping the registered energy window. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE


open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Einstein (JointColumn)
open scoped Classical

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {j₀ visible : ℕ} {η E₀ δ a : ℝ} {W : Windows}
    {Z : Choice c C 25 η j₀ W} {L : ℕ → ℝ} {i j : ℕ → ℕ} {y : ℕ → Amp}

private theorem broad_joint_cut (hL : Tendsto L atTop atTop)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W L y)
    {v : ℕ → completedHilbert.E} (hv : JointColumn Jc L v) (start : ℝ) (d : ℕ) :
    ∀ᶠ n in atTop, ∀ {B : ℝ} (P : Op completedHilbert), NewtonColourMask c P →
      (∀ m v, ∀ᵐ k ∂volume, completedSectors.wave m (P v) k =
        ((newtonColourExclusion c W start B).value m k : ℂ) • completedSectors.wave m v k) →
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      ‖P u-u‖ ≤ L n^(-(d:ℝ)) ∧ ∃ b : completedHilbert.E, boundedEnergy (base c) (L n^(201/200:ℝ)) b ∧
        ‖u-b‖ ≤ L n^(-(d:ℝ)) := by
  have h := broad_joint_inputs c hL hv
  have hp : 0 < (d:ℝ)+1 := by positivity
  filter_upwards [hL.eventually_gt_atTop 0, h.cut completedSectors rfl hL hy.centre _ hp,
    h.carrier hL hy hI start hp] with n hl hCut hP
  intro B P hMask hWave u
  have hc := hP P hMask hWave
  obtain ⟨b, hNorm, _, _, hB⟩ := hCut
  have he : L n^(-((d:ℝ)+1))*L n = L n^(-(d:ℝ)) := by
    rw [show -((d:ℝ)+1) = -(d:ℝ) - 1 by ring,Real.rpow_sub hl, Real.rpow_one, div_mul_cancel₀ _ hl.ne']
  rw [he] at hc hNorm
  exact ⟨hc,b,hB,hNorm⟩

/-- The scaled error after restoring the two physical projections admits
a joint approximation of every prescribed order. -/
theorem broad_joint_restore (Y : NewtonRows Z visible E₀ δ a)
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y) (hI : BroadIntervals c W L y)
    {k : ℕ} (hk : 1 ≤ k)
    (hi : ∀ᶠ n in atTop, r (Z.window.d+i n) ≤ (L n^k)^32)
    {A : ℕ → EndJ} {F : ℕ → EndE} {H : ℕ → Op completedHilbert}
    (hFaces : BroadJointFaces Y L j i H) (hA : BroadJointCubic C Z.window i L y A)
    (hS : BroadJointSandwich c L y H A F)
    (v : ℕ → CoreJ) (hv : JointColumn Jc L (fun n => (v n).1)) :
    let U (n : ℕ) : Unitary completedHilbert completedHilbert :=
      pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
    BroadApproxColumn Jc L (fun n => (L n:ℂ) •
      ((U n).symm (broadMaskedShell Y (L n) (j n) (i n) (U n (v n).1)) -
        (F n (newtonJointToFree completedSectors c (v n))).1)) := by
  intro U p hp
  obtain ⟨d,hd⟩ := exists_nat_ge (p + ((k*100:ℕ):ℝ) + 4)
  have hd₂ : 2 ≤ d := by exact_mod_cast (show (2:ℝ) ≤ d by linarith)
  obtain ⟨P,hP,hMask,hJoint⟩ := hS d hd₂
  refine ⟨_,hJoint v hv,?_⟩
  let X (n : ℕ) := P n (v n)
  let Z' (n : ℕ) := A n (X n)
  let Y' (n : ℕ) := P n (Z' n)
  let s (n : ℕ) := (L n:ℂ)⁻¹^2
  have hX := hP v hv
  have hM : JointColumn Jc L (fun n => (s n • Z' n : CoreJ).1) := hA.controlled X hX
  have hOut := hP (fun n => s n • Z' n) hM
  have hWide : Tendsto (fun n => L n^k) atTop atTop :=
    (tendsto_pow_atTop (by omega : k ≠ 0)).comp hL
  filter_upwards [hL.eventually_ge_atTop 8,hi,hFaces,hA.translates,hMask v hv,
    hMask (fun n => s n • Z' n) hM,broad_joint_cut hL hy hI hv E₀ d,
    broad_joint_cut hL hy hI hOut E₀ d,
    hWide.eventually (broad_reference_wide C Z.window),
    hL.eventually (broad_reference_band C Z.window)]
    with n hLarge hRadius hFace hTranslate hFirst hSecond hIn hEnd hCost hBand
  have hl : 1 ≤ L n := by linarith only [hLarge]
  have hl₀ := zero_lt_one.trans_le hl
  have hD : 0 ≤ 2*L n^(201/200:ℝ) := by positivity
  let T := broadReference C Z.window hD (i n)
  let J : Op completedHilbert := (Ec).P (Iic ((3/2)*L n^(201/200:ℝ)))
  have hJ (x : completedHilbert.E) : ‖J x‖ ≤ ‖x‖ :=
    (fromSpectral Ec).toEvents.contract measurableSet_Iic x
  obtain ⟨R,hR,hWave⟩ := newton_colour_multiplier c _
    (newtonColourExclusion_bound c W E₀ (r (j n))) (newtonColourExclusion_isometry c W E₀ (r (j n)))
  obtain ⟨hH,hEq⟩ := hFace
  obtain ⟨h₃,b,hb,h₄⟩ := hIn R hR hWave
  obtain ⟨h₆,z,hz,h₅⟩ := hEnd R hR hWave
  have hFix : J z = z := boundedEnergy_mono
    (le_mul_of_one_le_left (Real.rpow_nonneg hl₀.le _) (by norm_num : (1:ℝ) ≤ 3/2)) hz
  have hSize : L n ≤ L n^k := (pow_one _).symm.le.trans (pow_le_pow_right₀ hl hk)
  have hT : ‖T‖ ≤ L n^(k*100) := by
    rw [pow_mul]
    exact hCost hD (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl₀.le hSize
      (by norm_num : (0:ℝ) ≤ 201/200)) (by norm_num)) (i n) hRadius
  obtain ⟨hWindow,hSupport⟩ := hBand hD le_rfl (i n)
  obtain ⟨hDomain,hAction⟩ := hTranslate (X n)
  have hRef : J (T (U n (X n).1)) = J (U n (Z' n).1) :=
    (broad_reference_output C Z.window hD (i n) ⟨_,hDomain⟩ hWindow).trans (congrArg J hAction)
  have hComm : Commute J (H n) := (hH.energy measurableSet_Iic).symm
  have hError := broad_joint_norm_scaled J R (H n) T hJ hR.contract hH.contract hComm hl hT
    (hSupport hH b hb) hFix hRef hFirst (y := U n (Y' n).1)
  have hMove (x : CoreJ) : U n (s n • x : CoreJ).1 = s n • U n x.1 := by
    change U n (s n • x.1) = _
    rw [map_smul]
  have hRight : U n (P n (s n • Z' n)).1 = s n • U n (Y' n).1 := by
    rw [map_smul,hMove]
  change ‖U n (P n (s n • Z' n)).1 - z‖ ≤ _ at h₅
  change ‖R (U n (P n (s n • Z' n)).1) - U n (P n (s n • Z' n)).1‖ ≤ _ at h₆
  change ‖H n (U n (s n • Z' n : CoreJ).1) - U n (P n (s n • Z' n)).1‖ ≤ _ at hSecond
  rw [hRight] at h₅ h₆ hSecond
  rw [hMove] at hSecond
  have hFinal := hError hSecond h₃ h₄ h₅ h₆
  rw [← smul_sub, sub_sub_sub_cancel_right, ← (U n).norm_map, map_smul, map_sub,
    LinearIsometryEquiv.apply_symm_apply,hEq hD R hR hWave]
  exact hFinal.trans (broad_joint_norm_rate hLarge hd)

end QG.Scalar.Dynamics.Radiation
