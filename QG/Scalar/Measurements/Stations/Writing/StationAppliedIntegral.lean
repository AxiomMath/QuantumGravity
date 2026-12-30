import QG.Scalar.Measurements.Stations.Writing.StationCopyWork

/-! The integrated work estimate on the common and separately installed fields. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Witness QG.Recognition
open scoped Classical Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Compare the common work with the sum of the installed copy work vectors. -/
theorem StationCopies.workIntegral {c : Constants} {x : Realized c} {K Y : Hilbert}
    {ι α : Type} [Fintype α] {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)]
    (P : StationCopies x Z) (R : Split x.H K Y) (row : α → ι) (A : ℝ → Op Y) (E : Op Y)
    (B : α → ℝ → Op Y) (Q : α → Op Y)
    (f : ℝ → ℝ) {M : ℝ} (hf : Integrable fun s => |f s|) (hM : (∫ s, |f s|) ≤ M)
    {a t δ ε : ℝ} (ht : a ≤ t)
    (h : ∀ s ∈ Set.Icc a t, StationColumnChange x R ((P.common.install R).left.pull (A s))
      (stationCopyDrive R (P.own ∘ row) (fun i => B i s)) δ)
    (he : StationColumnChange x R ((P.common.install R).left.pull E)
      (stationCopyDrive R (P.own ∘ row) Q) ε) (z : K.E) (hz : ‖z‖ ≤ 1) :
    let v := R.pair x.o z
    IntervalIntegrable (fun s => f s • A s v) volume a t →
    (∀ i, IntervalIntegrable (fun s => f s • B i s v) volume a t) →
    let X := fun i => (∫ s in a..t, f s • B i s v) - Q i v
    ‖(∫ s in a..t, f s • A s v) - E v‖ ≤
      ‖∑ i, ((P.own (row i)).install R).pair (X i) (P.own (row i)).z‖ + (M*δ + ε) := by
  intro v hA hB X
  let copied (s : ℝ) := stationCopyDrive R (P.own ∘ row) (fun i => B i s)
  let J (i : α) := (pairWith ((P.own (row i)).install R) (P.own (row i)).z).restrictScalars ℝ
  have hApply (Q' : α → Op Y) :
      stationCopyDrive R (P.own ∘ row) Q' v = ∑ i, J i (Q' i v) := by
    simp only [stationCopyDrive, sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    let own := P.own (row i)
    change (own.install R).left.pull (Q' i) (R.pair x.o z) =
      (own.install R).pair (Q' i (R.pair x.o z)) own.z
    rw [← (own.install R).first, own.initial]
  have hCopied (s : ℝ) : f s • copied s v = ∑ i, J i (f s • B i s v) := by
    rw [show copied s v = _ from hApply (fun i => B i s), Finset.smul_sum]
    simp only [map_smul]
  have hJ (i : α) : IntervalIntegrable (fun s => J i (f s • B i s v)) volume a t :=
    ⟨(J i).integrable_comp (hB i).1, (J i).integrable_comp (hB i).2⟩
  have hCopiedInt : IntervalIntegrable (fun s => f s • copied s v) volume a t := by
    have hSum := IntervalIntegrable.sum Finset.univ (fun i _ => hJ i)
    convert hSum using 1
    funext s
    simp only [hCopied, Finset.sum_apply]
  have hDifference :
      (∫ s in a..t, f s • copied s v) - stationCopyDrive R (P.own ∘ row) Q v = ∑ i, J i (X i) := by
    simp_rw [hCopied]
    rw [intervalIntegral.integral_finsetSum (fun i _ => hJ i), hApply, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [(J i).intervalIntegral_comp_comm (hB i), ← (J i).map_sub]
  let J₀ := (pairWith (P.common.install R) P.common.z).restrictScalars ℝ
  let common : Y.E := (∫ s in a..t, f s • A s v) - E v
  let installed : Y.E := J₀ common
  let difference (s : ℝ) := f s • copied s v - J₀ (f s • A s v)
  have hCommonInt : IntervalIntegrable (fun s => J₀ (f s • A s v)) volume a t :=
    ⟨J₀.integrable_comp hA.1, J₀.integrable_comp hA.2⟩
  have hδ : 0 ≤ δ := (h a ⟨le_rfl, ht⟩).1
  have hAbs : (∫ s in a..t, |f s|) ≤ M := by
    rw [intervalIntegral.integral_of_le ht]
    exact (setIntegral_le_integral hf (Filter.Eventually.of_forall fun _ => abs_nonneg _)).trans hM
  have hIntegral : ‖∫ s in a..t, difference s‖ ≤ M * (δ * ‖z‖) := by
    calc
      _ ≤ ∫ s in a..t, |f s| * (δ * ‖z‖) := by
        apply intervalIntegral.norm_integral_le_of_norm_le ht _
          (hf.mul_const (δ * ‖z‖)).intervalIntegrable
        filter_upwards with s hs
        change ‖f s • copied s v - J₀ (f s • A s v)‖ ≤ |f s| * (δ * ‖z‖)
        rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (P.common.reached (h s ⟨hs.1.le, hs.2⟩) z) (abs_nonneg _)
      _ = (∫ s in a..t, |f s|) * (δ * ‖z‖) := intervalIntegral.integral_mul_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hAbs (mul_nonneg hδ (norm_nonneg _))
  have hEndpoint : ‖stationCopyDrive R (P.own ∘ row) Q v - J₀ (E v)‖ ≤ ε * ‖z‖ :=
    P.common.reached he z
  have hDrift :
      ‖((∫ s in a..t, f s • copied s v) - stationCopyDrive R (P.own ∘ row) Q v) - installed‖ ≤
        (M*δ + ε) * ‖z‖ := by
    have hRearrange :
        ((∫ s in a..t, f s • copied s v) - stationCopyDrive R (P.own ∘ row) Q v) - installed =
          (∫ s in a..t, difference s) - (stationCopyDrive R (P.own ∘ row) Q v - J₀ (E v)) := by
      simp only [installed, common, difference, map_sub]
      rw [← J₀.intervalIntegral_comp_comm hA, intervalIntegral.integral_sub hCopiedInt hCommonInt]
      abel
    rw [hRearrange]
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ M * (δ * ‖z‖) + ε * ‖z‖ := add_le_add hIntegral hEndpoint
      _ = _ := by ring
  rw [hDifference] at hDrift
  have hM₀ : 0 ≤ M := (integral_nonneg fun _ => abs_nonneg _).trans hM
  have hNonneg : 0 ≤ M*δ + ε := add_nonneg (mul_nonneg hM₀ hδ) he.1
  calc
    ‖common‖ = ‖installed‖ := by
      change ‖common‖ = ‖(P.common.install R).pair common P.common.z‖
      rw [pairNorm, P.common.unit, mul_one]
    _ ≤ ‖∑ i, J i (X i)‖ + ‖(∑ i, J i (X i)) - installed‖ := norm_le_insert _ _
    _ ≤ ‖∑ i, J i (X i)‖ + (M*δ + ε) :=
      add_le_add le_rfl (hDrift.trans (mul_le_of_le_one_right hNonneg hz))

end QG.Scalar.Measurements.Stations
