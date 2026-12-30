import QG.Scalar.Dynamics.Radiation.Profiles.BroadCancellation
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadPureTower
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadPureCaps
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadPureLimit
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadReferenceSum
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadTrim
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadWindowNorm
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadFarUncut

/-! Subtract the same low-frequency Wick series on the two inputs. This
subtraction has a polynomial energy price independent of the count cut. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a)


/-- Fixed-count extensions of the common uncut cubic, agreeing with the
original shell on the energy graph. -/
structure BroadPureExtension (C : WickVertexCubeFamily N) (w : SplittingWindows N c) where
  V : ℕ → ℕ → Op completedHilbert
  summable : ∀ n, Summable (V n)
  action : let M (n : ℕ) : Op completedHilbert := (base c).F.number.P (Iic (n:ℝ))
           ∀ n i (v : completedHilbert.E) (h : M n v ∈ (idealColourEnergyPower completedSectors c).domain),
             V n i v = newtonCubicShell C w i ⟨M n v,h⟩

theorem broad_pure_extension (C : WickVertexCubeFamily N) (w : SplittingWindows N c) :
    Nonempty (BroadPureExtension C w) := by
  obtain ⟨V,hV,h⟩ := broad_pure_tower C w
  refine ⟨⟨V,fun n => ?_,h⟩⟩
  obtain ⟨K,_,hK⟩ := hV n
  exact Summable.of_norm_bounded ((broad_pure_summable w).mul_left K)
    fun i => by simpa only [mul_assoc] using hK i

def broadExtremeKeep (d : ℕ) (b : Bool) (j : ℕ) (s : ℝ) (i : ℕ) : Prop :=
  newtonRawKeep d b j i ∧ s < r (d+i)

theorem BroadPureExtension.keep {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    (P : BroadPureExtension C w) (n : ℕ) (keep : ℕ → Prop) [DecidablePred keep] :
    Summable (fun i => if keep i then P.V n i else 0) := by
  refine ((P.summable n).indicator {i | keep i}).congr fun i => ?_
  by_cases h : keep i
  · rw [indicator_of_mem (show i ∈ {i | keep i} from h),ite_eq_left h]
  rw [indicator_of_notMem (show i ∉ {i | keep i} from h),ite_eq_right h]

variable (P : BroadPureExtension cube Z.window)

/-- The subtracted terms still carry the full local occupation profile
through s. Only the unrestricted tail of the Wick series is removed. -/
def broadRemainder (s : ℝ) (j : ℕ) (b t : Bool) (n : ℕ) : Op completedHilbert :=
  Y.A t b n j - ∑' i, if broadExtremeKeep Z.window.d b j s i then P.V n i else 0

private theorem broad_bare_remainder (j : ℕ) (b : Bool) (I : Finset ℕ)
    {l s : ℝ} (hs : s ≤ l^32)
    (hI : ∀ i, i ∈ I ↔ newtonRawKeep Z.window.d b j i ∧ r (Z.window.d+i) ≤ l^32)
    {E D : ℝ} (hE : 0 ≤ E) (hD : 0 ≤ D) (hCap : E+2*Z.window.C₁ ≤ D)
    (hEq : ∀ i, l^32 < r (Z.window.d+i) →
      Z.window.datedShell completedSectors (Y.U D) i = broadReference cube Z.window hD i)
    (n : ℕ) (v : completedHilbert.E) (hv : boundedEnergy (base c) E v) :
    let J := I.filter fun i => s < r (Z.window.d+i)
    let M : Op completedHilbert := (base c).F.number.P (Iic (n:ℝ))
    broadRemainder Y P s j b false n v =
      (broadNewtonSum Y D j false I - ∑ i ∈ J, broadReference cube Z.window hD i) (M v) := by
  intro J M
  let g (i : ℕ) := if broadExtremeKeep Z.window.d b j s i then P.V n i else 0
  let T := Z.window.datedShell completedSectors (Y.U D)
  let R := broadReference cube Z.window hD
  have hG : Summable g := P.keep n _
  have hSum : HasSum (fun i => if newtonRawKeep Z.window.d b j i ∧ s < r (Z.window.d+i)
      then R i (M v) else 0) ((∑' i, g i) v) := by
    refine ((ContinuousLinearMap.apply ℂ completedHilbert.E v).hasSum hG.hasSum).congr_fun ?_
    intro i
    by_cases hi : newtonRawKeep Z.window.d b j i ∧ s < r (Z.window.d+i)
    · have hk : broadExtremeKeep Z.window.d b j s i := hi
      simp only [g,ite_eq_left hi,ite_eq_left hk,ContinuousLinearMap.apply_apply]
      exact (broad_pure_caps cube Z.window P.V P.action hD hE hCap n i v hv).symm
    · have hk : ¬broadExtremeKeep Z.window.d b j s i := hi
      simp only [g,ite_eq_right hi,ite_eq_right hk,ContinuousLinearMap.apply_apply,zero_apply]
  have hS := broad_series_trim (newtonRawKeep Z.window.d b j) (fun i => r (Z.window.d+i))
    hs I hI (fun i => T i (M v)) (fun i => R i (M v))
    (broad_unmasked_sum Y hD hCap b j n v hv) hSum
    (fun i hi => DFunLike.congr_fun (hEq i hi) _)
  change Y.A false b n j v - (∑' i, g i) v = _
  rw [hS]
  simp only [broadNewtonSum,sub_apply,sum_apply,Bool.false_eq_true,ite_false,one_mul,mul_one,T,R,J]

/-- A single finite realization on each energy window for every count cutoff.
The upper bound on the retained radii can be enlarged beyond the original
subtraction threshold, giving the same action on their common domain. -/
theorem broad_remainder_windows (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ l : ℝ in atTop, ∀ j b, ∃ I : Finset ℕ,
      (∀ i, i ∈ I ↔ newtonRawKeep Z.window.d b j i ∧ r (Z.window.d+i) ≤ l^32) ∧
      ∃ U : Op completedHilbert, ‖U‖ ≤ 4*(l^8)⁻¹ ∧
        ∀ (t : Bool) {s : ℝ}, s ≤ l^32 → ∃ A : Op completedHilbert, ‖A‖ ≤ l^102 ∧
          (s = l^32 → A = broadNewtonSum Y (2*l^(201/200:ℝ)) j t I + (if t then U else 0)) ∧
          ∀ n v, boundedEnergy (base c) (l^(201/200:ℝ)) v →
            broadRemainder Y P s j b t n v = A ((base c).F.number.P (Iic (n:ℝ)) v) := by
  filter_upwards [broad_cancellation Y hδ ha,broad_far_uncut Y,broad_newton_wide Y,
    broad_reference_sum_price cube Z.window,broad_window_price (H := completedHilbert),
    eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 201/200)).eventually_ge_atTop (2*Z.window.C₁)]
    with l cancel far localPrice refPrice price hl hSize
  intro j b
  obtain ⟨I,hI,U,hU,hCut⟩ := cancel j b
  refine ⟨I,hI,U,hU,?_⟩
  intro t s hs
  let E := l^(201/200:ℝ)
  let D := 2*E
  have hl₀ := zero_lt_one.trans_le hl
  have hE : 0 ≤ E := Real.rpow_nonneg hl₀.le _
  have hD : 0 ≤ D := mul_nonneg (by norm_num) hE
  have hCap : E+2*Z.window.C₁ ≤ D := by dsimp only [E,D]; linarith only [hSize]
  let J := I.filter fun i => s < r (Z.window.d+i)
  let T (t : Bool) := broadNewtonSum Y D j t I
  let R := ∑ i ∈ J, broadReference cube Z.window hD i
  have radius (i : ℕ) (hi : i ∈ I) := ((hI i).mp hi).2
  have hWide : ‖T t‖ ≤ l^101 := localPrice hD le_rfl j t I radius
  have hRef : ‖R‖ ≤ l^101 := refPrice hD le_rfl J
    (fun i hi => radius i (Finset.mem_filter.mp hi).1)
  have hU' : ‖if t then U else 0‖ ≤ 4*(l^8)⁻¹ := by
    split_ifs
    · exact hU
    rw [norm_zero]
    positivity
  refine ⟨T t-R+(if t then U else 0),price hWide hRef hU',?_,?_⟩
  · intro he
    have hJ : J = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
      obtain ⟨h,h'⟩ := Finset.mem_filter.mp hi
      exact h'.not_ge ((radius i h).trans_eq he.symm)
    simp only [R,hJ,Finset.sum_empty,sub_zero]
    rfl
  · intro n v hv
    have hEq (i : ℕ) (hi : l^32 < r (Z.window.d+i)) :=
      far i (le_trans (show l^(102/100:ℝ) ≤ l^32 by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)) hi.le) hD le_rfl
    let u : completedHilbert.E := (base c).F.number.P (Iic (n:ℝ)) v
    have h₀ : broadRemainder Y P s j b false n v = (T false - R) u :=
      broad_bare_remainder Y P j b I hs hI hE hD hCap hEq n v hv
    cases t
    · simpa only [Bool.false_eq_true,ite_false,add_zero] using h₀
    have hDiff : Y.A true b n j v - Y.A false b n j v = (T true-T false+U) u := (hCut hv).1 n
    change Y.A true b n j v - _ = (T true-R+U) u
    change Y.A false b n j v - _ = (T false-R) u at h₀
    rw [← sub_add_cancel (Y.A true b n j v) (Y.A false b n j v), hDiff,add_sub_assoc,h₀]
    simp only [add_apply,sub_apply]
    abel

end QG.Scalar.Dynamics.Radiation
