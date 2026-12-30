import QG.Scalar.Fields.Newton.Profiles.NewtonColourRow
import QG.Scalar.Fields.Newton.Profiles.NewtonColourSumClip
import QG.Scalar.Fields.Newton.Profiles.NewtonColourLocalVacuum
import QG.Scalar.Integration.Operations.DyadicClockMesh

/-! The common hidden rows and the two choices of raw rows on the same dyads. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled outerHiddenBand_measurable)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (Hidden)
open private radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {N : ℕ}

/-- In the common part keep only shells beyond the sixteenth power of
the visible radius. The colour is the parity of the square block. -/
def newtonHiddenKeep (d : ℕ) (b : Bool) (j i : ℕ) : Prop :=
  Nat.sqrt (d+i) % 2 = b.toNat ∧ r j ^ 16 < r (d+i)

/-- Both local and global rows use the same inclusive lower edge. -/
def newtonRawKeep (d : ℕ) (b : Bool) (j i : ℕ) : Prop :=
  Nat.sqrt (d+i) % 2 = b.toNat ∧ r j ^ (2/3 : ℝ) ≤ r (d+i)

private theorem raw_late (d : ℕ) (b : Bool) :
    ∀ k, ∀ᶠ j in atTop, ∀ i, newtonRawKeep d b j i → k ≤ i := by
  intro k
  have ht := (tendsto_rpow_atTop (by norm_num : 0 < (2/3 : ℝ))).comp radialDyad_tendsto
  filter_upwards [ht.eventually_gt_atTop (r (d+k))] with j hj i hi
  by_contra! h
  have hle : r (d+i) ≤ r (d+k) :=
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.add_le_add_left h.le d)
  exact hj.not_ge (hi.2.trans hle)

private theorem hidden_zero (c : Constants) :
    ∀ᶠ j in atTop, ∀ {N : ℕ} {C : WickVertexCubeFamily N} {R : WickShellRamp} {ρ : ℝ → ℝ}
      {w : SplittingWindows N c} {U}, NewtonColourWindows C R ρ w U → ∀ b i, newtonHiddenKeep w.d b j i → ∀ D ≥ (0 : ℝ), ∀ n : ℕ,
      ∀ v : completedHilbert.E,
      ((relativeEntry_countBandNumber {p | frequency c p < (r j ^ 4)⁻¹}
        (outerHiddenBand_measurable c j)).spectral completedSectors).P (Iio 1) v = v →
      w.datedShell completedSectors (U D) i ((base c).F.number.P (Iic (n : ℝ)) v) = 0 := by
  filter_upwards [newton_colour_local_vacuum c] with j hj
  intro N C R ρ w U hU b i hi D hD n v hv
  have hℓ : 1 ≤ wickVertexDyadicStageLength (w.J i) :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num))
      (w.stage i).1 (w.stage i).2).1
  let s := (2 : ℝ) ^ (w.d + i)
  have hs : r j ^ 16 < s := hi.2
  have h := hj C R ρ hs hℓ (w.I i) (w.meets i) (w.cap i) (w.F i)
    (w.bounded i) (w.cutoff i) D (w.C₁ / s) (w.C₂ / s ^ 2)
    (U D i) (hU D hD i)
  exact (h v hv).2 n

private theorem hidden_late (d : ℕ) (b : Bool) :
    ∀ k, ∀ᶠ j in atTop, ∀ i, newtonHiddenKeep d b j i → k ≤ i := by
  intro k
  filter_upwards [eventually_ge_atTop (d + k)] with j hj i hi
  by_contra! h
  have hle : r (d+i) ≤ r j :=
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : d+i ≤ j)
  exact hi.2.not_ge (hle.trans (le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    (by decide : (16:ℕ) ≠ 0)))

/-- This visible start depends only on the physical constants. Choose
it before the trial and before the carrier threshold. -/
theorem newton_colour_hidden (c : Constants) :
    ∀ᶠ visible : ℕ in atTop, ∀ {N : ℕ} {C : WickVertexCubeFamily N} {R : WickShellRamp}
      {ρ : ℝ → ℝ} {w : SplittingWindows N c} {U}, NewtonColourWindows C R ρ w U →
      ∀ (b : Bool) {K : ℕ → ℕ → Op completedHilbert},
      (∀ j, NewtonColourAt w U (fun _ => 1) (newtonHiddenKeep w.d b j) (fun n => K n j)) →
      Hidden c visible K 1 := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hidden_zero c)
  filter_upwards [eventually_ge_atTop k] with visible hv
  intro N C R ρ w U hU b K row
  refine ⟨fun j _ => (row j).symmetric,fun j _ => (row j).step,?_,
    fun j _ => (row j).motion⟩
  intro j hj n v hvac
  apply tendsto_nhds_unique ((row j).strong n v)
  refine (tendsto_const_nhds (x := (0 : completedHilbert.E))).congr fun k' => ?_
  have h := (row j).window k' (Nat.cast_nonneg k') n
  unfold NewtonColourWindowSum at h
  apply HasSum.unique _ ((ContinuousLinearMap.apply ℂ completedHilbert.E v).hasSum h)
  refine hasSum_zero.congr_fun fun i => ?_
  let Q : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  change (if newtonHiddenKeep w.d b j i then
    (1 : Op completedHilbert) * w.datedShell completedSectors (U k') i * 1 * Q else 0) v = 0
  by_cases hi : newtonHiddenKeep w.d b j i
  · rw [ite_eq_left hi,one_mul,mul_one]
    rw [mul_apply_eq_comp]
    exact hk j (hv.trans hj) hU b i hi k' (Nat.cast_nonneg k') n v hvac
  · rw [ite_eq_right hi,zero_apply]

/-- One set of windows gives the hidden row and both raw fields,
with the same constant and the signed exponential form at every clip. -/
theorem newton_colour_family (C : WickVertexCubeFamily N) (c : Constants)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {w : SplittingWindows N c},
      Scheduled W j₀ w → 25 ≤ w.d → ∀ {U}, NewtonColourWindows C R ρ w U →
      ∀ (B : ℕ → ℕ → Op completedHilbert), (∀ j i, NewtonColourMask c (B j i)) →
      ∀ b : Bool, ∃ K A G : ℕ → ℕ → Op completedHilbert,
        (∀ j, NewtonColourAt w U (fun _ => 1) (newtonHiddenKeep w.d b j) (fun n => K n j)) ∧
        (∀ j, NewtonColourAt w U (fun _ => 1) (newtonRawKeep w.d b j) (fun n => A n j)) ∧
        (∀ j, NewtonColourAt w U (B j) (newtonRawKeep w.d b j) (fun n => G n j)) ∧
        NewtonColourClips c K ∧ NewtonColourClips c A ∧ NewtonColourClips c G := by
  filter_upwards [newton_colour_rows C c R hρ hρ₀ hρ₁] with j₀ hRows
  intro W w hW hd U hU B hB b
  have allRows (M : ℕ → ℕ → Op completedHilbert) (hM : ∀ j i, NewtonColourMask c (M j i))
      (keep : ℕ → ℕ → Prop) (hLate : ∀ k, ∀ᶠ j in atTop, ∀ i, keep j i → k ≤ i) :
      ∃ T : ℕ → ℕ → Op completedHilbert,
        (∀ j, NewtonColourAt w U (M j) (keep j) (fun n => T n j)) ∧
        NewtonColourClips c T := by
    choose T hT using fun j => hRows hW hd hU (M j) (hM j) (keep j)
    refine ⟨fun n j => T j n,hT,?_⟩
    exact newton_colour_sum_clip C c R hρ hρ₀ hρ₁ w hW U hU M hM _ keep hLate
      (.of_forall fun j => (hT j).window)
  obtain ⟨K,hK,hKC⟩ := allRows (fun _ _ => 1) (fun _ _ => NewtonColourMask.one c)
    _ (hidden_late w.d b)
  obtain ⟨A,hA,hAC⟩ := allRows (fun _ _ => 1) (fun _ _ => NewtonColourMask.one c)
    _ (raw_late w.d b)
  obtain ⟨G,hG,hGC⟩ := allRows B hB _ (raw_late w.d b)
  exact ⟨K,A,G,hK,hA,hG,hKC,hAC,hGC⟩

end QG.Scalar.Fields
