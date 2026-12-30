import QG.Canonical.StationSources
import QG.Scalar.Laboratory.Controls.LabOccupationGate
import QG.Spectral.Diagonal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! The endpoint occupation projection and one common interior phase sample. -/

noncomputable section
open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Recognition QG.Spectral Canonical.StationSources
open ScalarModel.Stations (frequency gridScale levels)

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

private theorem pilotFrameNumber_exists (T : OscFrame w ι) :
    ∃ S : Spectrum x.H, Diagonal S (fun q : (ι → ℕ) × T.rem.E => T.V q.1 q.2)
      (fun q : (ι → ℕ) × T.rem.E => ∑ j, (q.1 j : ℝ)) := by
  apply diagonalSpectral _ _ (labColumnTotal T.toColumns)
  rintro ⟨n, v⟩ ⟨m, z⟩ hnm
  exact T.orthogonal n m (fun h => hnm (by simp [h])) v z

/-- The total occupation of the original endpoint oscillators, acting
as the identity on the multiplicity space within each number column. -/
def pilotFrameNumber (T : OscFrame w ι) : Spectrum x.H :=
  (pilotFrameNumber_exists T).choose

theorem pilotFrameNumber_event (T : OscFrame w ι) {A : Set ℝ} (hA : MeasurableSet A)
    (n : ι → ℕ) (v : T.rem.E) :
    (pilotFrameNumber T).P A (T.V n v) = if (∑ j, (n j : ℝ)) ∈ A then T.V n v else 0 :=
  (pilotFrameNumber_exists T).choose_spec A hA (n,v)

theorem pilotFrameNumber_graph (T : OscFrame w ι) (n : ι → ℕ) (v : T.rem.E) :
    Graph (pilotFrameNumber T).operator (T.V n v) ((∑ j, (n j : ℝ)) • T.V n v) := by
  rw [← Complex.coe_smul]
  exact (pilotFrameNumber_exists T).choose_spec.graphAt freqMeas (n,v)

/-- The closed total-number spectral cut, with the complete original
complement retained in each included column. -/
def pilotFrameNumberCut (T : OscFrame w ι) (cap : ℝ) : Op x.H :=
  (pilotFrameNumber T).P (Iic cap)

theorem pilotFrameNumberCut_projection (T : OscFrame w ι) (cap : ℝ) :
    pilotFrameNumberCut T cap * pilotFrameNumberCut T cap = pilotFrameNumberCut T cap ∧
      IsSelfAdjoint (pilotFrameNumberCut T cap) := by
  let S := pilotFrameNumber T
  have h : MeasurableSet (Iic cap) := measurableSet_Iic
  exact ⟨by simpa only [pilotFrameNumberCut, S, inter_self] using (S.inter _ _ h h).symm,
    S.symm _ h⟩

theorem pilotFrameNumberCut_column (T : OscFrame w ι) (cap : ℝ) (n : ι → ℕ) (v : T.rem.E) :
    pilotFrameNumberCut T cap (T.V n v) =
      if (∑ j, (n j : ℝ)) ≤ cap then T.V n v else 0 :=
  pilotFrameNumber_event T measurableSet_Iic n v

/-- The number-column law determines the cut on the entire field. -/
theorem pilotFrameNumberCut_unique (T : OscFrame w ι) (cap : ℝ) (cut : Op x.H)
    (hCut : ∀ n v, cut (T.V n v) = if (∑ j, (n j : ℝ)) ≤ cap then T.V n v else 0) :
    cut = pilotFrameNumberCut T cap := by
  apply onTotal (labColumnTotal T.toColumns)
  rintro ⟨n,v⟩
  exact (hCut n v).trans (pilotFrameNumberCut_column T cap n v).symm

/-- Install the spectral cut on the original endpoint record. The TT tensors,
oscillator frame and coefficient trajectory are the same fields of that record. -/
def pilotEndpointNumberCut (E : BumpFrame w) (cap : ℝ) : BumpFrame w :=
  { E with cut := pilotFrameNumberCut E.frame cap }

/-- Both exact cut premises of the grazing constructor, on its prescribed
endpoints and its original register size. -/
theorem pilotGrazing_numberCut_inputs (E : Bool → BumpFrame w)
    (N : ℕ) (i : Fin 6) (C K : ℝ) :
    let F := fun side => pilotEndpointNumberCut (E side) (C * levels N i K)
    (∀ side, (F side).cut * (F side).cut = (F side).cut ∧ IsSelfAdjoint (F side).cut) ∧
    (∀ side (n : Fin (F side).n → ℕ) v, (F side).cut ((F side).frame.V n v) =
      if (∑ j, (n j : ℝ)) ≤ C * levels N i K then (F side).frame.V n v else 0) :=
  ⟨fun side => pilotFrameNumberCut_projection (E side).frame _,
    fun side => pilotFrameNumberCut_column (E side).frame _⟩

private def pilotRegisterBump : ContDiffBump (1/2 : ℝ) :=
  ⟨1/4, 3/8, by norm_num, by norm_num⟩

/-- One fixed phase-register profile for all arms and prediction prefixes. -/
def pilotRegisterSample : ℝ → ℝ := pilotRegisterBump

theorem pilotRegisterSample_smooth (n : ℕ) : ContDiff ℝ n pilotRegisterSample :=
  pilotRegisterBump.contDiff

theorem pilotRegisterSample_support : tsupport pilotRegisterSample ⊆ Ioo 0 1 := by
  change tsupport (pilotRegisterBump : ℝ → ℝ) ⊆ Ioo 0 1
  rw [pilotRegisterBump.tsupport_eq]
  intro t ht
  change |t-1/2| ≤ (3/8 : ℝ) at ht
  obtain ⟨hl, hr⟩ := abs_le.mp ht
  exact ⟨by linarith, by linarith⟩

/-- Every grid with at least two levels has a sampled value equal to one,
at the left grid point closest to the midpoint. -/
theorem pilotRegisterSample_grid {p : ℕ} (hp : 2 ≤ p) :
    ∃ j : Fin p, pilotRegisterSample ((j.val : ℝ) / p) = 1 := by
  let j : Fin p := ⟨p / 2, by omega⟩
  refine ⟨j, pilotRegisterBump.one_of_mem_closedBall ?_⟩
  change |(j.val : ℝ) / p - 1/2| ≤ (1/4 : ℝ)
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hLo : (p : ℝ) ≤ 4 * (j.val : ℝ) := by
    exact_mod_cast (show p ≤ 4 * (p / 2) from by omega)
  have hHi : 2 * (j.val : ℝ) ≤ p := by
    exact_mod_cast (show 2 * (p / 2) ≤ p from by omega)
  have hl : (1/4 : ℝ) ≤ (j.val : ℝ) / p := (le_div_iff₀ hp').mpr (by linarith)
  have hr : (j.val : ℝ) / p ≤ (1/2 : ℝ) := (div_le_iff₀ hp').mpr (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem pilotRegisterSample_nonzero_grid {p : ℕ} (hp : 2 ≤ p) :
    ∃ j : Fin p, pilotRegisterSample ((j.val : ℝ) / p) ≠ 0 := by
  obtain ⟨j, hj⟩ := pilotRegisterSample_grid hp
  exact ⟨j, hj ▸ one_ne_zero⟩

/-- A single threshold suffices for all six rounded grids, uniformly over
any positive carrier satisfying the original upper frequency comparison. -/
theorem pilotRegisterSample_original {C : ℝ} {N : ℕ} (hN : max 2 ⌈2*C⌉₊ ≤ N)
    (i : Fin 6) {K : ℝ} (hK : 0 < K) (hScale : K ≤ C * frequency N i) :
    ∃ j : Fin (levels N i K), pilotRegisterSample ((j.val : ℝ) / levels N i K) = 1 := by
  apply pilotRegisterSample_grid
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
  have hN₁ : (1 : ℝ) ≤ N := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hC : 2*C ≤ (N : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
  by_cases hi : i.val < 2
  · rw [levels, ite_eq_left hi]
    apply Nat.le_floor
    change (2 : ℝ) ≤ (N : ℝ) ^ 4 * gridScale N / K
    apply (le_div_iff₀ hK).mpr
    rw [frequency, ite_eq_left hi] at hScale
    have hPow : (N : ℝ) ≤ (N : ℝ)^(35/12:ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hN₁ (show (1 : ℝ) ≤ (35/12:ℝ) by norm_num)
    calc
      2*K ≤ (2*C) * (N : ℝ)^(25/24:ℝ) := by linarith
      _ ≤ (N : ℝ)^(35/12:ℝ) * (N : ℝ)^(25/24:ℝ) :=
        mul_le_mul_of_nonneg_right (hC.trans hPow) (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ)^4 * gridScale N := by
        rw [gridScale, ← Real.rpow_natCast (N : ℝ) 4, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
        norm_num
  · rw [levels, ite_eq_right hi]
    apply Nat.le_floor
    change (2 : ℝ) ≤ (N : ℝ)^(7/4:ℝ)
    refine hN₂.trans ?_
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN₁ (show (1 : ℝ) ≤ (7/4:ℝ) by norm_num)

/-- All common sample premises of the rim and grazing constructors on the
original rounded grids within their upper carrier comparison. -/
theorem pilotRegisterSample_inputs {C : ℝ} {N : ℕ} (hN : max 2 ⌈2*C⌉₊ ≤ N)
    (i : Fin 6) {K : ℝ} (hK : 0 < K) (hScale : K ≤ C * frequency N i) :
    (∀ n : ℕ, ContDiff ℝ n pilotRegisterSample) ∧
      tsupport pilotRegisterSample ⊆ Ioo 0 1 ∧
      ∃ j : Fin (levels N i K), pilotRegisterSample ((j.val : ℝ) / levels N i K) ≠ 0 := by
  obtain ⟨j, hj⟩ := pilotRegisterSample_original hN i hK hScale
  exact ⟨pilotRegisterSample_smooth, pilotRegisterSample_support, j, hj ▸ one_ne_zero⟩

end QG.Scalar.Laboratory.NativePilotAdmission
