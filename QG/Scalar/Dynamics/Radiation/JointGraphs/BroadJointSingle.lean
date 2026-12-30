import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadJointRestore
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadApproximation
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadApproxCases
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadContacts
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadMissedRapid
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadPrecision
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadExtremeSandwich
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadRetained
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointCoefficients

/-! The four regimes of a single dyad at arbitrary precision. -/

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

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {j₀ visible : ℕ} {η E₀ δ a : ℝ} {W : Windows}
    {Z : Choice c C 25 η j₀ W} {L : ℕ → ℝ} {i j : ℕ → ℕ} {y : ℕ → Amp}

/-- A selected joint column has the same graph orders on any cofinal sequence. -/
theorem broad_joint_select {H : Hilbert} {E : Spectrum H} {u : ℕ → H.E}
    (h : JointColumn E L u) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    JointColumn E (L ∘ φ) (u ∘ φ) := by
  intro m ξ hξ
  obtain ⟨K,hK,hBound⟩ := h m ξ hξ
  exact ⟨K,hK,hφ.eventually hBound⟩

/-- A small constant in the inverse-half-frequency estimate, spent only
above the fitted symbol's cutoff. -/
def BroadLowPrice (l : ℝ) (f : Amp) : Prop :=
  let g := weightAmp (fun k => ‖k‖^(-(1/2):ℝ)) f
  Amplitude g ∧ Real.sqrt 6 * normAmp g ≤ Real.sqrt l

theorem BroadExtra.low {t : ℝ} {y : ℕ → ℝ → Amp} (h : BroadExtra c L t y)
    (hL : Tendsto L atTop atTop) {q : ℕ → ℝ} (hq : ∀ n, q n ∈ uIcc 0 t) :
    ∀ᶠ n in atTop, BroadLowPrice (L n) (toAmp c (y n (q n))) := by
  obtain ⟨D,hD,h⟩ := h
  filter_upwards [h,hL.eventually_ge_atTop 1,hD 0 (1/4) (by norm_num),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hL).eventually_ge_atTop (Real.sqrt 6)]
    with n hn hl hB hLarge
  have hl₀ := zero_lt_one.trans_le hl
  obtain ⟨_,_,hg,he⟩ := hn _ (hq n) 0
  rw [zero_add] at hB
  refine ⟨hg,?_⟩
  have hCost := hB.trans (Real.rpow_le_rpow (Real.log_nonneg hl)
    (Real.log_le_self hl₀.le) (by norm_num))
  exact (mul_le_mul hLarge (he.trans ((le_abs_self _).trans hCost))
    (Real.sqrt_nonneg _) (Real.rpow_nonneg hl₀.le _)).trans_eq (by
      rw [Function.comp_apply,← Real.rpow_add hl₀,Real.sqrt_eq_rpow]
      norm_num)

/-- On each kept dyad use the original ordered contact if present.
The other two ranges have a zero comparison row. -/
theorem broad_joint_single (Y : NewtonRows Z visible E₀ δ a)
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W L y) (hp : BroadPrices Z.window L y)
    (hw : ∀ᶠ n in atTop, BroadLowPrice (L n) (toAmp c (y n)))
    {k : ℕ} (hk : 1 ≤ k)
    (hi : ∀ᶠ n in atTop, r (Z.window.d+i n) ≤ (L n^k)^32)
    (hKeep : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ r (Z.window.d+i n))
    {F : ℕ → EndE} (hF : ∀ᶠ n in atTop, ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
      BroadJointContact C Z.window δ a (j n) (i n) hl hf (F n))
    (v : ℕ → CoreJ) (hv : JointColumn Jc L (fun n => (v n).1)) :
    let U (n : ℕ) : Unitary completedHilbert completedHilbert :=
      pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
    BroadApproxColumn Jc L (fun n => (L n:ℂ) •
      ((U n).symm (broadMaskedShell Y (L n) (j n) (i n) (U n (v n).1)) -
        (F n (newtonJointToFree completedSectors c (v n))).1)) := by
  intro U
  let s (n : ℕ) := r (Z.window.d+i n)
  let missed n := s n ≤ L n^(98/100:ℝ) ∧ F n = 0
  let near n := L n^(98/100:ℝ) ≤ s n ∧ s n ≤ L n^32 ∧
    ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
      BroadTaylorRow C Z.window (i n) δ a (r (j n)) hl hf (F n)
  let low n := L n^(102/100:ℝ) ≤ s n ∧ s n ≤ L n^32 ∧
    ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))), BroadLowRow C Z.window (i n) hl hf (F n)
  let high n := L n^32 ≤ s n ∧ F n = 0
  have hFour : ∀ᶠ n in atTop, missed n ∨ near n ∨ low n ∨ high n := by
    filter_upwards [hF] with n hn
    obtain ⟨hl,hf,h⟩ := hn
    rcases h with h | ⟨h₁,h₂,h⟩ | ⟨h₁,h₂,h⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨h₁,h₂,hl,hf,h⟩)
    · exact .inr (.inr (.inl ⟨h₁,h₂,hl,hf,h⟩))
    · exact .inr (.inr (.inr h))
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  apply BroadApproxColumn.cases hJ hL missed near low high hFour
  · intro φ hφ h
    apply broad_approx_of_rapid
    intro p hp'
    have hCut := broad_missed_rapid Y hL hy.centre (broad_joint_inputs c hL hv)
      (p+1) (by positivity)
    filter_upwards [hφ.eventually hCut,(hL.comp hφ).eventually_gt_atTop 0] with n hCutn hl
    change 0 < L (φ n) at hl
    simp only [Function.comp_apply,(h n).2,LinearMap.zero_apply,Submodule.coe_zero,sub_zero,
      norm_smul,Complex.norm_real,Real.norm_of_nonneg hl.le,LinearIsometryEquiv.norm_map]
    refine (mul_le_mul_of_nonneg_left (hCutn (j (φ n)) (i (φ n)) (h n).1) hl.le).trans_eq ?_
    rw [show -(p+1) = -p-1 by ring,Real.rpow_sub hl,Real.rpow_one,mul_div_cancel₀ _ hl.ne']
  · intro φ hφ h
    have hl := hL.comp hφ
    obtain ⟨A,R,B,S,V,Q,hR,hS,hQ⟩ := broad_joint_coefficients C Z.window hl (hy.comp hφ)
      (j ∘ φ) (i ∘ φ)
    obtain ⟨M,hM,hSandwich⟩ := broad_near_sandwich C Z.window hl (hp.comp hφ)
      (i := i ∘ φ) (.of_forall fun n => (h n).2.1) hQ (F := F ∘ φ) (d := r ∘ j ∘ φ)
      hδ ha hR hS (.of_forall fun n => (h n).2.2)
    have hFace := broad_joint_near_faces Y hl (hj.comp hφ) hδ ha (i := i ∘ φ)
      ((hφ.eventually hKeep).mono fun n hn => ⟨(h n).1,hn⟩)
    exact broad_joint_restore Y hl (hy.comp hφ) (hI.comp hφ) hk (hφ.eventually hi)
      hFace hM hSandwich (v ∘ φ) (broad_joint_select hv hφ)
  · intro φ hφ h
    have hl := hL.comp hφ
    obtain ⟨_,_,_,_,V,Q,_,_,hQ⟩ := broad_joint_coefficients C Z.window hl (hy.comp hφ)
      (j ∘ φ) (i ∘ φ)
    obtain ⟨M,hM,hSandwich⟩ := broad_low_sandwich C Z.window hl (hp.comp hφ)
      (i := i ∘ φ) (.of_forall fun n => (h n).2.1) hQ (F := F ∘ φ)
      (.of_forall fun n => (h n).2.2)
    have hFace := broad_joint_far_faces Y hl hδ ha (j := j ∘ φ) (i := i ∘ φ)
      (.of_forall fun n => (h n).1)
    exact broad_joint_restore Y hl (hy.comp hφ) (hI.comp hφ) hk (hφ.eventually hi)
      hFace hM hSandwich (v ∘ φ) (broad_joint_select hv hφ)
  · intro φ hφ h
    have hl := hL.comp hφ
    obtain ⟨_,_,_,_,V,Q,_,_,hQ⟩ := broad_joint_coefficients C Z.window hl (hy.comp hφ)
      (j ∘ φ) (i ∘ φ)
    have hStage := broad_precision_stage hl Z.window hk (i := i ∘ φ) (hφ.eventually hi)
    have hd := ((hL.eventually_gt_atTop 0).and (hy.smooth.and hw)).mono fun n hn =>
      broad_precision_low Z.window hn.1 hn.2.1.2 hn.2.2 (i n)
    obtain ⟨M,hM,hSandwich⟩ := broad_extreme_sandwich C Z.window hl (i := i ∘ φ)
      (.of_forall fun n => (h n).1) hStage (hφ.eventually hd) hQ
    have hFace := broad_joint_far_faces Y hl hδ ha (j := j ∘ φ) (i := i ∘ φ)
      ((hl.eventually_ge_atTop 1).mono fun n hn => by
        refine le_trans ?_ (h n).1
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
    have hHigh := broad_joint_restore Y hl (hy.comp hφ) (hI.comp hφ) hk (hφ.eventually hi)
      hFace hM hSandwich (v ∘ φ) (broad_joint_select hv hφ)
    apply hHigh.congr
    exact .of_forall fun n => by simp only [Function.comp_apply,(h n).2,U]

end QG.Scalar.Dynamics.Radiation
