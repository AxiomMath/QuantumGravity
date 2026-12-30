import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadRemoved

/-! `sp:II:dy:local`. Translate the full uncut series in the two laboratory frames. The
only discarded insertions are at radii above the finite upper cutoff. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a)

set_option quotPrecheck false in
local notation "Ec₀" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec₀
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE

/-- Retain all the unmasked shells of the local colour out to the same
upper radius as in the extreme-frequency estimate. -/
def MiddleKeepTo (d : ℕ) (b : Bool) (ρ : ℝ) (I : Finset ℕ) : Prop :=
  ∀ i, i ∈ I ↔ broadExtremeKeep d b 0 0 i ∧ r (d+i) ≤ ρ

theorem middle_keep_to (d : ℕ) (b : Bool) (ρ : ℝ) :
    ∃ I, MiddleKeepTo d b ρ I := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hr.eventually_gt_atTop (ρ))
  refine ⟨(Finset.range m).filter (fun i => broadExtremeKeep d b 0 0 i ∧ r (d+i) ≤ ρ),?_⟩
  intro i
  rw [Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun hi => ⟨lt_of_not_ge fun h => hi.2.not_gt (hm (d+i) (by omega)),hi⟩⟩

/-- The fixed polynomial cutoff for the relative energy comparison. -/
def MiddleKept (d : ℕ) (b : Bool) (l : ℝ) (I : Finset ℕ) : Prop :=
  MiddleKeepTo d b (l^32) I

theorem middle_kept (d : ℕ) (b : Bool) (l : ℝ) :
    ∃ I, MiddleKept d b l I := middle_keep_to d b (l^32)

private theorem middle_kept_tail {d : ℕ} {b : Bool} {ρ : ℝ} {I : Finset ℕ}
    (hI : MiddleKeepTo d b ρ I) (f : ℕ → completedHilbert.E)
    (hs : Summable (fun i => if broadExtremeKeep d b 0 0 i then f i else 0)) :
    (∑' i, if broadExtremeKeep d b 0 0 i then f i else 0) - ∑ i ∈ I, f i =
      ∑' i, if broadExtremeKeep d b 0 0 i ∧ ρ < r (d+i) then f i else 0 := by
  let p (i : ℕ) := if i ∈ I then f i else 0
  have hp : HasSum p (∑ i ∈ I, f i) := by
    have h : HasSum p (∑ i ∈ I, p i) :=
      hasSum_sum_of_ne_finset_zero (fun _ hi => ite_eq_right hi)
    have he : (∑ i ∈ I, p i) = ∑ i ∈ I, f i :=
      Finset.sum_congr rfl (fun _ hi => ite_eq_left hi)
    rwa [he] at h
  symm
  refine HasSum.tsum_eq ((hs.hasSum.sub hp).congr_fun ?_)
  intro i
  by_cases h : broadExtremeKeep d b 0 0 i
  · rcases le_or_gt (r (d+i)) (ρ) with hR|hR
    · simp only [p,ite_eq_left ((hI i).mpr ⟨h,hR⟩),ite_eq_left h,sub_self,
        ite_eq_right (not_and_of_not_right _ hR.not_gt)]
    · have hi : i ∉ I := fun hi => hR.not_ge ((hI i).mp hi).2
      simp only [p,ite_eq_right hi,ite_eq_left h,ite_eq_left (And.intro h hR),sub_zero]
  have hi : i ∉ I := fun hi => h ((hI i).mp hi).1
  simp only [p,ite_eq_right hi,ite_eq_right h,ite_eq_right (not_and_of_not_left _ h),sub_zero]

variable {L R D : ℕ → ℝ} {y : ℕ → Amp}

/-- The summable low frequency insertions remaining beyond the
retained radii. The cutoff and the norm allowance are independent. -/
def MiddleExtreme (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (l ρ : ℝ) (y : Amp) (v : CoreE) (ε : ℝ) : Prop :=
  ∀ (hl : 1 ≤ l) (hf : Amplitude (toAmp c y)) (keep : ℕ → Prop) [DecidablePred keep],
    (∀ i, keep i → ρ < r (w.d+i)) →
    ∀ T : ℕ → EndE, (∀ i, keep i → BroadLowRow C w i hl hf (T i)) →
      ‖∑' i, if keep i then (T i v).1 else 0‖ ≤ ε

/-- Subtract on the common energy core. The contact rows include
their complete scalar, Stone and quadratic parts. -/
theorem middle_translation_of_tail (P : BroadPureExtension cube Z.window) {v : ℕ → CoreE}
    {ρ ε : ℕ → ℝ} (hy : BroadLabels c L y)
    (h : ∀ᶠ n in atTop, MiddleExtreme cube Z.window (L n) (ρ n) (y n) (v n) (ε n)) :
    ∀ᶠ n in atTop, (v n).1 ∈ ((base c).F.number.power 4).domain →
      ∀ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))) (b : Bool)
        (I : Finset ℕ), MiddleKeepTo Z.window.d b (ρ n) I →
      ∀ B : ℕ → EndE, (∀ i, BroadLowRow cube Z.window i hl hf (B i)) →
        let S := completedSectors.scaling (L n)
        let U := (completedSectors.displacement (L n • toAmp c (y n))).trans S
        let T := broadRemainder Y P 0 0 b false
        ∃ z w : completedHilbert.E,
          Tendsto (fun k => Y.A false b k 0 (U (v n).1) - T k (U (v n).1)) atTop (𝓝 z) ∧
          Tendsto (fun k => Y.A false b k 0 (S (v n).1) - T k (S (v n).1)) atTop (𝓝 w) ∧
          ‖z - U (S.symm w) - U ((∑ i ∈ I, B i) (v n)).1‖ ≤ ε n := by
  filter_upwards [hy.smooth, h]
    with n label extreme
  intro hN hl hf b I hI B hB S U T
  obtain ⟨⟨_,hzs⟩,⟨_,hzu⟩⟩ := broad_frames c hl hf hN
  let uS := newtonCubicScaled c hl (v n)
  have hTranslation (i : ℕ) :
      ∃ hu : U (v n).1 ∈ (idealColourEnergyPower completedSectors c).domain,
        newtonCubicShell cube Z.window i ⟨U (v n).1,hu⟩ =
          U (S.symm (newtonCubicShell cube Z.window i uS) + (B i (v n)).1) := by
    obtain ⟨G,Q,hG,hEq⟩ := hB i
    rw [hEq]
    exact hG.translate (broad_cubic_soft c hl label.1 hf) (v n)
  let uU : (idealColourEnergyPower completedSectors c).domain :=
    ⟨U (v n).1,(hTranslation 0).choose⟩
  obtain ⟨hSumU,hLimU⟩ := broad_removed_limit Y P 0 0 b uU hzu
  obtain ⟨hSumS,hLimS⟩ := broad_removed_limit Y P 0 0 b uS hzs
  let keep := broadExtremeKeep Z.window.d b 0 0
  let f (i : ℕ) := if keep i then newtonCubicShell cube Z.window i uU else 0
  let a (i : ℕ) := if keep i then newtonCubicShell cube Z.window i uS else 0
  let g (i : ℕ) := S.symm (a i)
  let q (i : ℕ) := if keep i then (B i (v n)).1 else 0
  have hTerm (i : ℕ) : f i = U (g i + q i) := by
    by_cases hi : keep i
    · obtain ⟨hu,hEq⟩ := hTranslation i
      simpa only [f,g,a,q,ite_eq_left hi] using hEq
    · simp only [f,g,a,q,ite_eq_right hi,map_zero,add_zero]
  let pull := S.symm.toLinearIsometry.toContinuousLinearMap
  have hASum : Summable a := hSumS
  have hGSum : Summable g := pull.summable hASum
  have hPull : (∑' i, g i) = S.symm (∑' i, a i) := (pull.hasSum hASum.hasSum).tsum_eq
  obtain ⟨hQ,hTotal⟩ := broad_series_add f g q U hSumU hGSum hTerm
  refine ⟨∑' i, f i, ∑' i, a i, hLimU false, hLimS false, ?_⟩
  rw [hTotal, ← hPull, map_add, add_sub_cancel_left, ← map_sub, U.norm_map,
    LinearMap.sum_apply,Submodule.coe_sum]
  have hTail := middle_kept_tail hI (fun i => (B i (v n)).1) hQ
  refine (congrArg norm hTail).le.trans ?_
  exact extreme hl hf _ (fun i hi => hi.2) B (fun i _ => hB i)

/-- Subtract on the common energy core. The contact rows include
their complete scalar, Stone and quadratic parts. -/
theorem middle_translation (P : BroadPureExtension cube Z.window) {v : ℕ → CoreE}
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hw : ∀ᶠ n in atTop, BroadInfrared (L n) (toAmp c (y n)))
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop, (v n).1 ∈ ((base c).F.number.power 4).domain →
      ∀ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))) (b : Bool)
        (I : Finset ℕ), MiddleKept Z.window.d b (L n) I →
      ∀ B : ℕ → EndE, (∀ i, BroadLowRow cube Z.window i hl hf (B i)) →
        let S := completedSectors.scaling (L n)
        let U := (completedSectors.displacement (L n • toAmp c (y n))).trans S
        let T := broadRemainder Y P 0 0 b false
        ∃ z w : completedHilbert.E,
          Tendsto (fun k => Y.A false b k 0 (U (v n).1) - T k (U (v n).1)) atTop (𝓝 z) ∧
          Tendsto (fun k => Y.A false b k 0 (S (v n).1) - T k (S (v n).1)) atTop (𝓝 w) ∧
          ‖z - U (S.symm w) - U ((∑ i ∈ I, B i) (v n)).1‖ ≤ L n^(-3 : ℝ)*D n := by
  exact middle_translation_of_tail Y P (v := v) (ρ := fun n => L n^32)
    (ε := fun n => L n^(-3 : ℝ)*D n) hy (BroadInputs.extreme cube Z.window (v := v) hL hy hw h)

end QG.Scalar.Dynamics.Einstein
