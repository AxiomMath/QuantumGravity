import QG.Scalar.Dynamics.Radiation.Profiles.BroadFlat
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadFlatContacts
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadFlatShort
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadFlatBare
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadFlatRestore
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadJointDefect

/-! The joint correction for the full unmasked inner colour.
Short shells are paid directly. The retained symbol uses the
same meeting index as the signed classical trajectory. -/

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

open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private broad_defect_choose from QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadJointDefect

private theorem broad_flat_single (Y : NewtonRows Z visible E₀ δ a)
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W L y) (hp : BroadPrices Z.window L y)
    (hw : ∀ᶠ n in atTop, BroadLowPrice (L n) (toAmp c (y n)))
    (hFlat : BroadFlat c W L y) (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ L n^(98/100:ℝ))
    {k : ℕ} (hk : 1 ≤ k)
    (hi : ∀ᶠ n in atTop, r (Z.window.d+i n) ≤ (L n^k)^32)
    {F : ℕ → EndE} (hF : ∀ᶠ n in atTop, ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
      BroadFlatContact C Z.window δ a (j n) (i n) hl hf (F n))
    (v : ℕ → CoreJ) (hv : JointColumn Jc L (fun n => (v n).1)) :
    let U (n : ℕ) : Unitary completedHilbert completedHilbert :=
      pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
    BroadApproxColumn Jc L (fun n => (L n:ℂ) •
      ((U n).symm (Z.window.datedShell completedSectors (Y.U (2*L n^(201/200:ℝ))) (i n)
        (U n (v n).1)) - (F n (newtonJointToFree completedSectors c (v n))).1)) := by
  intro U
  let s (n : ℕ) := r (Z.window.d+i n)
  let missed n := s n ≤ L n^(98/100:ℝ) ∧ F n = 0
  let paid n := L n^(98/100:ℝ) ≤ s n ∧
    ((s n ≤ L n^32 ∧ ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
      BroadLowRow C Z.window (i n) hl hf (F n)) ∨ (L n^32 ≤ s n ∧ F n = 0))
  have hTwo : ∀ᶠ n in atTop, missed n ∨ paid n := by
    filter_upwards [hF,hy.smooth,hFlat.contacts C Z.scheduled hL hδ ha] with n hn hSmooth hRow
    obtain ⟨hl,hf,h⟩ := hn
    rcases h with h | ⟨h₁,h₂,h₃,h⟩ | ⟨h₁,h₂,h⟩ | h
    · exact .inl h
    · exact .inr ⟨h₁,.inl ⟨h₃,hl,hf,(hRow hl (i n) h₂ hSmooth.1 hf _ _).mp h⟩⟩
    · exact .inr ⟨(Real.rpow_le_rpow_of_exponent_le hl (by norm_num)).trans h₁,
        .inl ⟨h₂,hl,hf,h⟩⟩
    · refine .inr ⟨le_trans ?_ h.1,.inr h⟩
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  apply BroadApproxColumn.cases hJ hL (fun _ => False) (fun _ => False) missed paid
    (hTwo.mono fun _ h => .inr (.inr h))
  · intro φ _ h
    exact (h 0).elim
  · intro φ _ h
    exact (h 0).elim
  · intro φ hφ h
    apply broad_approx_of_rapid
    intro p hp'
    have hCut := broad_flat_missed_rapid Y hL hy.centre (broad_joint_inputs c hL hv)
      (p+1) (by positivity)
    filter_upwards [hφ.eventually hCut,(hL.comp hφ).eventually_gt_atTop 0] with n hCutn hl
    change 0 < L (φ n) at hl
    simp only [Function.comp_apply,(h n).2,LinearMap.zero_apply,Submodule.coe_zero,sub_zero,
      norm_smul,Complex.norm_real,Real.norm_of_nonneg hl.le,LinearIsometryEquiv.norm_map]
    refine (mul_le_mul_of_nonneg_left (hCutn (i (φ n)) (h n).1) hl.le).trans_eq ?_
    rw [show -(p+1) = -p-1 by ring,Real.rpow_sub hl,Real.rpow_one,mul_div_cancel₀ _ hl.ne']
  · intro φ hφ h
    have hV := broad_joint_select hv hφ
    have hBare := broad_joint_bare C Z.window (hL.comp hφ) (hy.comp hφ) (hp.comp hφ)
      (hφ.eventually hw) hk (i := i ∘ φ) (hφ.eventually hi) (F := F ∘ φ)
      (.of_forall fun n => (h n).2) (v ∘ φ) hV
    exact broad_joint_dated Y hδ ha (hL.comp hφ) (hj.comp hφ) (hy.comp hφ) (hI.comp hφ)
      (hFlat.comp hφ).square (hφ.eventually hm) (i := i ∘ φ) (.of_forall fun n => (h n).1)
      hV hBare

/-- The true inner generator has the joint defect at the retained Taylor sum. -/
theorem broad_flat_defect (Y : NewtonRows Z visible E₀ δ a) {b : Bool}
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W L y) (hp : BroadPrices Z.window L y)
    (hw : ∀ᶠ n in atTop, BroadLowPrice (L n) (toAmp c (y n)))
    (hFlat : BroadFlat c W L y) (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ L n^(98/100:ℝ))
    (G : BroadRawGroup Y false b 0) :
    BroadJointDefect C Z.window δ a j b L y (fun _ => G.generator) := by
  apply broad_joint_defect_of_either Y (raw := fun _ => 0) hL hy (fun _ => G)
  intro v hv P hP k hk I hIndex U
  have hk' : 1 ≤ k := by omega
  have hCard := broad_precision_card hL Z.window.d hk' (I := I)
    (hIndex.mono fun _ hn i hi => ((hn i).mp hi).2)
  have hRows : ∀ᶠ n in atTop, ∃ F : ℕ → EndE,
      P n = ∑ i ∈ I n, F i ∧ ∀ i ∈ I n,
        ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
          BroadFlatContact C Z.window δ a (j n) i hl hf (F i) := by
    filter_upwards [hP,hIndex,hm] with n hn hI' hM
    obtain ⟨hl,hf,h⟩ := hn
    obtain ⟨F,hSum,hF⟩ := h.extendZero hk' hM hI'
    exact ⟨F,hSum,fun i hi => ⟨hl,hf,hF i hi⟩⟩
  obtain ⟨F,hF⟩ := broad_defect_choose 0 hRows
  let u (n i : ℕ) := (L n:ℂ) •
    ((U n).symm (Z.window.datedShell completedSectors (Y.U (2*L n^(201/200:ℝ))) i (U n (v n).1)) -
      (F n i (newtonJointToFree completedSectors c (v n))).1)
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  have hSum : BroadApproxColumn Jc L (fun n => ∑ i ∈ I n, u n i) := by
    apply BroadApproxColumn.sum hJ hL hCard (v := u)
    intro φ hφ i hi
    have hRange := (hφ.eventually hIndex).mono fun n hn => (hn (i n)).mp (hi n)
    exact broad_flat_single Y (hL.comp hφ) (hj.comp hφ) hδ ha (hy.comp hφ) (hI.comp hφ)
      (hp.comp hφ) (hφ.eventually hw) (hFlat.comp hφ) (hφ.eventually hm) hk' (i := i)
      (hRange.mono fun _ hn => hn.2)
      (F := fun n => F (φ n) (i n)) ((hφ.eventually hF).mono fun n hn => hn.2 _ (hi n))
      (v ∘ φ) (broad_joint_select hv hφ)
  apply hSum.congr
  filter_upwards [hF] with n hn
  rw [hn.1]
  simp only [u,broadNewtonSum,Bool.false_eq_true,ite_false,one_mul,mul_one,sum_apply,map_sum,LinearMap.sum_apply,
    Submodule.coe_sum,← Finset.smul_sum,Finset.sum_sub_distrib]

end QG.Scalar.Dynamics.Radiation
