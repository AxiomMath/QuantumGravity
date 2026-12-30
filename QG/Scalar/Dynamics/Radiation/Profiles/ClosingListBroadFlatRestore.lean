import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadJointRestore

/-! Reference-shell restoration on a joint column without a colour multiplier. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open Einstein (JointColumn)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N : ℕ} {L : ℕ → ℝ} {i : ℕ → ℕ} {y : ℕ → Amp}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ (movingEnergyCore (completedSectors.fock c.hbar).energy)

/-- The unmasked reference shell at the physical energy ceiling. -/
def broadBareShell (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (l : ℝ) (i : ℕ) : Op completedHilbert :=
  if h : 0 ≤ 2*l^(201/200 : ℝ) then broadReference C w h i else 0

/-- The translated reference shell has an arbitrary-order joint approximation
after subtracting the same free-core contact. -/
theorem broad_joint_reference (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y) {k : ℕ} (hk : 1 ≤ k)
    (hi : ∀ᶠ n in atTop, r (w.d+i n) ≤ (L n^k)^32) {A : ℕ → EndJ} {F : ℕ → EndE}
    (hA : BroadJointCubic C w i L y A) (hS : BroadJointSandwich c L y (fun _ => 1) A F)
    (v : ℕ → CoreJ) (hv : JointColumn Jc L (fun n => (v n).1)) :
    let U (n : ℕ) : Unitary completedHilbert completedHilbert :=
      pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
    BroadApproxColumn Jc L (fun n => (L n : ℂ) •
      ((U n).symm (broadBareShell C w (L n) (i n) (U n (v n).1)) -
        (F n (newtonJointToFree completedSectors c (v n))).1)) := by
  intro U p hp
  obtain ⟨d, hd⟩ := exists_nat_ge (p + ((k*100 : ℕ) : ℝ) + 4)
  have hd₂ : 2 ≤ d := by exact_mod_cast (show (2 : ℝ) ≤ d by linarith)
  obtain ⟨P, hP, hMask, hJoint⟩ := hS d hd₂
  refine ⟨_, hJoint v hv, ?_⟩
  let X (n : ℕ) := P n (v n)
  let Z (n : ℕ) := A n (X n)
  let Y (n : ℕ) := P n (Z n)
  let s (n : ℕ) := (L n : ℂ)⁻¹^2
  have hX := hP v hv
  have hZ : JointColumn Jc L (fun n => (s n • Z n : CoreJ).1) := hA.controlled X hX
  have hOut := hP (fun n => s n • Z n) hZ
  have hCut {q : ℕ → completedHilbert.E} (hq : JointColumn Jc L q) :
      ∀ᶠ n in atTop, ∃ b : completedHilbert.E, boundedEnergy (base c) (L n^(201/200 : ℝ)) b ∧
        ‖U n (q n) - b‖ ≤ L n^(-(d : ℝ)) := by
    have hdPos : 0 < (d : ℝ) + 1 := by positivity
    filter_upwards [hL.eventually_gt_atTop 0,
      (broad_joint_inputs c hL hq).cut completedSectors rfl hL hy.centre _ hdPos] with n hl hCut
    obtain ⟨b, hDist, _, _, hb⟩ := hCut
    have hScale : L n^(-((d : ℝ) + 1)) * L n = L n^(-(d : ℝ)) := by
      rw [show -((d : ℝ) + 1) = -(d : ℝ) - 1 by ring,
        Real.rpow_sub hl, Real.rpow_one, div_mul_cancel₀ _ hl.ne']
    exact ⟨b, hb, hDist.trans_eq hScale⟩
  have hWide : Tendsto (fun n => L n^k) atTop atTop :=
    (tendsto_pow_atTop (by omega : k ≠ 0)).comp hL
  filter_upwards [hL.eventually_ge_atTop 8, hi, hA.translates, hMask v hv,
    hMask (fun n => s n • Z n) hZ, hCut hv, hCut hOut,
    hWide.eventually (broad_reference_wide C w), hL.eventually (broad_reference_band C w)]
    with n hLarge hRadius hTranslate hFirst hSecond hIn hEnd hCost hBand
  have hl : 1 ≤ L n := by linarith only [hLarge]
  have hl₀ := zero_lt_one.trans_le hl
  have hD : 0 ≤ 2*L n^(201/200 : ℝ) := by positivity
  let T := broadReference C w hD (i n)
  let J : Op completedHilbert := (base c).F.energy.P (Iic ((3/2)*L n^(201/200 : ℝ)))
  have hJ (x : completedHilbert.E) : ‖J x‖ ≤ ‖x‖ :=
    (fromSpectral (base c).F.energy).toEvents.contract measurableSet_Iic x
  obtain ⟨b, hb, hInput⟩ := hIn
  obtain ⟨z, hz, hOutput⟩ := hEnd
  have hFix : J z = z := boundedEnergy_mono
    (le_mul_of_one_le_left (Real.rpow_nonneg hl₀.le _) (by norm_num : (1 : ℝ) ≤ 3/2)) hz
  have hSize : L n ≤ L n^k := (pow_one _).symm.le.trans (pow_le_pow_right₀ hl hk)
  have hT : ‖T‖ ≤ L n^(k*100) := by
    rw [pow_mul]
    exact hCost hD (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl₀.le hSize
      (by norm_num : (0 : ℝ) ≤ 201/200)) (by norm_num)) (i n) hRadius
  obtain ⟨hWindow, hSupport⟩ := hBand hD le_rfl (i n)
  obtain ⟨hDomain, hAction⟩ := hTranslate (X n)
  have hRef : J (T (U n (X n).1)) = J (U n (Z n).1) :=
    (broad_reference_output C w hD (i n) ⟨_, hDomain⟩ hWindow).trans (congrArg J hAction)
  have hOne := NewtonColourMask.one c
  have hError := broad_joint_norm_scaled J 1 1 T hJ hOne.contract hOne.contract
    (Commute.one_right J) hl hT (hSupport hOne b hb) hFix hRef hFirst (y := U n (Y n).1)
  have hMove (x : CoreJ) : U n (s n • x : CoreJ).1 = s n • U n x.1 := by
    change U n (s n • x.1) = _
    rw [map_smul]
  have hRight : U n (P n (s n • Z n)).1 = s n • U n (Y n).1 := by
    rw [map_smul, hMove]
  change ‖U n (P n (s n • Z n)).1 - z‖ ≤ _ at hOutput
  change ‖(1 : Op completedHilbert) (U n (s n • Z n : CoreJ).1) -
    U n (P n (s n • Z n)).1‖ ≤ _ at hSecond
  rw [hRight] at hOutput hSecond
  rw [hMove] at hSecond
  have hZero (q : completedHilbert.E) : ‖(1 : Op completedHilbert) q - q‖ ≤ L n^(-(d : ℝ)) := by
    change ‖q - q‖ ≤ _
    rw [sub_self, norm_zero]
    exact Real.rpow_nonneg hl₀.le _
  have hFinal := hError hSecond (hZero _) hInput hOutput (hZero _)
  rw [← smul_sub, sub_sub_sub_cancel_right, ← (U n).norm_map, map_smul, map_sub,
    LinearIsometryEquiv.apply_symm_apply, broadBareShell, dite_eq_left hD]
  exact (by simpa only [one_mul, mul_one] using hFinal :
    ‖(L n : ℂ) • (T (U n (v n).1) - U n (Y n).1)‖ ≤
      L n^3 * (8*L n^(k*100)*L n^(-(d : ℝ)))).trans (broad_joint_norm_rate hLarge hd)

end QG.Scalar.Dynamics.Radiation
