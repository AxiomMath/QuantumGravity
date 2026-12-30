import QG.Scalar.Dynamics.Einstein.Opening.OpeningWord
import QG.Scalar.Dynamics.Einstein.Opening.ShrinkingCompact
import QG.Scalar.Dynamics.Einstein.Opening.ColumnPrice
import QG.Scalar.Dynamics.Einstein.Rotations.TinyFree
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTransfer

/-! On the quadratic image of the vacuum a leading energy comparison
at radius one gives the full sequence of ordinary graph prices.
The phase of the first kick belongs to the comparison column. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation Scattering Recognition QG.Spectral
open RadialRegistration (base)
open QG.Geometry (freeEnergy)
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {L b : ℕ → ℝ} {u : ℕ → Label}

private theorem leading_column {x : Realized c} {U V : ℕ → Unitary x.H x.H}
    (hL : Tendsto L atTop atTop) (h : BroadComparison x L U V)
    {v : ℕ → x.H.E} (hv : JointColumn x.F.energy L v) :
    JointColumn x.F.energy L (fun n => V n (v n)) ∧
      ∀ᶠ n in atTop, ‖U n (v n) - V n (v n)‖ ≤ L n ^ (-7/8:ℝ) := by
  have hE := (freeOrbit x.F c.quantum).positive
  have input (k : ℕ) {p : ℝ} (hp : 0 < p) : ∀ᶠ n in atTop,
      ‖v n‖ ≤ (L n)^p ∧ x.F.energy.graphBound k (v n) ((L n)^p * (1:ℝ)^k) := by
    obtain ⟨A,hA,hg⟩ := hv.price hL k
    filter_upwards [hg,hA _ hp] with n hn hn'
    have hPrice := (le_abs_self _).trans (show |A n| ≤ (L n)^p by simpa only [zero_add] using hn')
    obtain ⟨w,hw,hwN⟩ := hn.2
    rw [one_pow,mul_one]
    exact ⟨(powerExpansive hE (Nat.cast_nonneg _) hw).trans (hwN.trans hPrice),
      w,hw,hwN.trans hPrice⟩
  constructor
  · intro m p hp
    obtain ⟨k,_,graph⟩ := h.graph (m+1) (by omega) _ (half_pos hp)
    refine ⟨1,zero_le_one,?_⟩
    filter_upwards [graph,input k (half_pos hp),hL.eventually_ge_atTop 1] with n apply hIn hn
    obtain ⟨w,hw,hwN⟩ := apply le_rfl (Real.one_le_rpow hn (by norm_num)) hIn.1 hIn.2
    obtain ⟨z,hz,hzN⟩ := powerMono hE (Nat.cast_le.mpr (Nat.le_succ m)) hw
    exact ⟨z,hz,hzN.trans (hwN.trans_eq (by
      rw [one_pow,mul_one,← Real.rpow_add (zero_lt_one.trans_le hn),add_halves,one_mul]))⟩
  · obtain ⟨k,_,price⟩ := h.price (1/40) (by norm_num)
    filter_upwards [price,input k (by norm_num : (0:ℝ) < 1/40),hL.eventually_ge_atTop 1]
      with n apply hIn hn
    refine (apply le_rfl (Real.one_le_rpow hn (by norm_num)) hIn.1 hIn.2).trans ?_
    rw [Real.one_rpow,mul_one,← Real.rpow_add (zero_lt_one.trans_le hn)]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

/-- A single comparison of the regular factors at the exact sheared
label. Both the inner and the profile-corrected rotations use this
same incident label, with the two different exits allowed by II. -/
def OpeningTransfer (c : Constants) (V : Unitary completedHilbert completedHilbert)
    {L : ℕ → ℝ} (hl : ∀ n, 0 < L n) (b : ℕ → ℝ) (u : ℕ → Label) (g : ℕ → Amp) : Prop :=
  BroadTransfer (base c) completedSectors L
    (fun n => L n • responseLargeKickCenterLabel (lateShear c) (hl n)
      (amplitude c.hbar (b n • u n))) (fun n => L n • g n) (fun _ => V)

variable {V : Unitary completedHilbert completedHilbert} {hl : ∀ n, 0 < L n}
    {g : ℕ → Amp}

/-- The meeting row can depend on the dilation. -/
theorem opening_transfer_column {U : ℕ → Unitary completedHilbert completedHilbert}
    (h : BroadTransfer (base c) completedSectors L
      (fun n => L n • responseLargeKickCenterLabel (lateShear c) (hl n)
        (amplitude c.hbar (b n • u n))) (fun n => L n • g n) U)
    {m : ℕ} (z : Fin m → Label) (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ k, u k ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u k) = 1) :
    ∃ v : ℕ → completedHilbert.E, JointColumn (completedSectors.fock c.hbar).energy L v ∧
      (∀ n, ‖v n‖ = 1) ∧ ∀ᶠ n in atTop,
        ‖turnLaunch c (U n) (L n) (b n • u n) -
          completedSectors.scaling (L n) (completedSectors.displacement (L n • g n) (v n))‖ ≤
          (L n)^(-7/8:ℝ) := by
  let S := completedSectors
  let a := fun n => b n • u n
  let f := fun n => amplitude c.hbar (a n)
  let x := fun n => responseLargeKickCenterLabel (lateShear c) (hl n) (f n)
  let Q := fun n => (responseLargeKickQuadratic (lateShear c) (hl n) (f n)).action S whiteBasis
    (-1 / c.hbar)
  let K := insert (0 : Label) (range a)
  have hK : IsCompact K := opening_shrinking_compact z b u hb hu
  have hQuad : JointColumn (S.fock c.hbar).energy L (fun n => Q n S.vac) := by
    intro m ε hε
    refine ⟨1,zero_le_one,?_⟩
    filter_upwards [hL.eventually (newton_initial_residual_graph (lateShear c) S whiteBasis K hK m ε hε)]
      with n step
    obtain ⟨y,hy,hyN⟩ := step (hl n) (a n) (mem_insert_of_mem _ (mem_range_self n)) _ _
      (relativeEntry_vacuum_joint_graph S c.hbar m)
    obtain ⟨w,hw,hwN⟩ := free_of_joint_graph S c.quantum m hy
    rw [S.vac_norm,mul_one] at hyN
    exact ⟨w,hw,hwN.trans (hyN.trans_eq (one_mul _).symm)⟩
  choose ω hω phase using fun n => (response_large_kick_displaced_center
    (lateShear c) S whiteBasis (hl n) (amplitude_valid c.quantum (a n))).2
  obtain ⟨T,hT⟩ := h
  obtain ⟨hCol,price⟩ := leading_column hL hT hQuad
  let T₀ : ℕ → Unitary completedHilbert completedHilbert := T
  refine ⟨fun n => ω n • T₀ n (Q n S.vac),
    hCol.smul zero_le_one (.of_forall fun n => (hω n).le),?_,?_⟩
  · intro n
    change ‖ω n • T₀ n (Q n S.vac)‖ = 1
    rw [norm_smul,hω,one_mul,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,S.vac_norm]
  filter_upwards [price] with n err
  let D := (S.displacement (L n • g n)).trans (S.scaling (L n))
  change ‖D.symm (U n (S.scaling (L n) (S.displacement (L n • x n) (Q n S.vac)))) -
    T₀ n (Q n S.vac)‖ ≤ _ at err
  have he : turnLaunch c (U n) (L n) (a n) =
      ω n • U n (S.scaling (L n) (S.displacement (L n • x n) (Q n S.vac))) := by
    unfold turnLaunch
    have hd : L n • dilate (L n) (amplitude c.hbar (a n)) =
        dilate (L n) (L n • amplitude c.hbar (a n)) :=
      (dilate_smul_amp (L n) (L n) (amplitude c.hbar (a n))).symm
    rw [hd,phase n,map_smul]
  change ‖turnLaunch c (U n) (L n) (a n) - D (ω n • T₀ n (Q n S.vac))‖ ≤ _
  rw [he,map_smul,← smul_sub,norm_smul,hω,one_mul,← D.symm.norm_map,map_sub,
    D.symm_apply_apply]
  exact err

theorem OpeningTransfer.column (h : OpeningTransfer c V hl b u g)
    {m : ℕ} (z : Fin m → Label) (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ k, u k ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u k) = 1) :
    ∃ v : ℕ → completedHilbert.E, JointColumn (completedSectors.fock c.hbar).energy L v ∧
      (∀ n, ‖v n‖ = 1) ∧ ∀ᶠ n in atTop,
        ‖turnLaunch c V (L n) (b n • u n) -
          completedSectors.scaling (L n) (completedSectors.displacement (L n • g n) (v n))‖ ≤
          (L n)^(-7/8:ℝ) :=
  opening_transfer_column (U := fun _ => V) h z hL hb hu

end QG.Scalar.Dynamics.Einstein
