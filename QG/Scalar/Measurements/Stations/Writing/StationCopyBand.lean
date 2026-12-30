import QG.Scalar.Measurements.Stations.Writing.StationCopyChange

/-! A common rapid tolerance for whole matrices on the independent data and pilot factors. -/

noncomputable section

open Filter QG.ScalarModel QG.Boson
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open Canonical.StationFlags
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)

set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem StationBandFrame.residual {ι : Type} [Fintype ι]
    {V : Submodule ℂ RealFrameAmbient} [CompleteSpace V] {N : ℕ} {M η : ℝ}
    {f : AxisIndex ι → Amp} (h : StationBandFrame V N M η f) (j : AxisIndex ι) :
    ‖ampLp (f j) - V.starProjection (ampLp (f j))‖ ≤ η := by
  obtain ⟨_,_,hf,g,hg,h⟩ := h
  have h₀ := stationAxis_valid hf j
  have h₁ := stationAxis_valid hg j
  have hd := (h j).2
  rw [← ampLp_norm (amplitude_sub h₁ h₀),ampLp_sub h₁ h₀,norm_sub_rev,← dist_eq_norm] at hd
  rw [← dist_eq_norm,Submodule.dist_starProjection_eq_infDist]
  exact (Metric.infDist_le_dist_of_mem (h j).1).trans hd

/-- The copy of each switch is the very same matrix on a separate
vacuum. No coherence in time is needed of the corrected frames. -/
theorem stationCopyChanges {M : ℝ} (hM : 0 < M)
    {η : ℕ → ℝ} (hη : ∀ N, 0 < η N)
    (hr : rapid atTop (fun N : ℕ => (N:ℝ)) η) :
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧
    ∀ᶠ N : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {ι : Type}
      {V : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (V i)]
      (C : StationCopies x V) (i : ι) {α : Type} [Fintype α] {f : AxisIndex α → Amp},
      StationBandFrame (V i) N M (η N) f →
      ∀ {K Y : Hilbert} {R : Split x.H K Y} {A : Op Y} {D : ℝ},
        StationMatrixOn R f A → StationWeylCost (originalSectors x) R A D →
        StationColumnChange x R ((C.common.install R).left.pull A)
          (((C.own i).install R).left.pull A) (4*ε N*(2*‖A‖+D)) := by
  have h₀ (n : ℕ) : 0 < 2*η n := mul_pos two_pos (hη n)
  have hRapid : rapid atTop (fun N : ℕ => (N:ℝ)) (fun n => 2*η n) := by
    intro p hp
    obtain ⟨K,hK,h⟩ := hr p hp
    refine ⟨2*K,by positivity,?_⟩
    filter_upwards [h] with n hn
    rw [abs_mul,abs_of_pos two_pos,mul_assoc]
    exact mul_le_mul_of_nonneg_left hn zero_le_two
  obtain ⟨ε,hε,he,hN⟩ := stationMoveBudget QG.Scalar.Laboratory.faceOneDate_metaplecticFactor_nonneg
    hM.le hM h₀ hRapid
  refine ⟨ε,hε,he,?_⟩
  filter_upwards [hN] with N h
  intro c x ι V _ C i α _ f hF
  let a := fun j => stationCopyAmp C.common.E (f j)
  let b := fun j => stationCopyAmp (C.own i).E (f j)
  have hf := stationAxis_valid hF.2.2.1
  have hA : Shift (fun j => a (j,false)) (fun j => a (j,true)) :=
    stationCopyAmp_shift _ hF.2.2.1
  have hB : Shift (fun j => b (j,false)) (fun j => b (j,true)) :=
    stationCopyAmp_shift _ hF.2.2.1
  have hBound (j) : normAmp (a j) ≤ M :=
    (stationCopyAmp_valid C.common.E (hf j)).2.2.trans_le (hF.2.1 j)
  have hDiff (j) : normAmp (b j - a j) ≤ 2*η N :=
    (C.change i (hf j)).trans (mul_le_mul_of_nonneg_left (hF.residual j) zero_le_two)
  obtain ⟨hSmall,hLog,hCost⟩ := h.2 _ (Nat.cast_nonneg _) hF.1
  obtain ⟨U,hu,hGraph⟩ := stationMoveFrames x _ _ _ _ hA hB hM.le (h₀ N).le
    (fun _ => ⟨hBound _,hBound _⟩) (fun _ => ⟨hDiff _,hDiff _⟩) hSmall hLog
  have hLift : StationLiftBound x U (4*ε N) := stationMoveLift x U (hε N) h.1
    (fun v G hv => (hGraph v G hv).1.trans (mul_le_mul_of_nonneg_right hCost hv.1))
  intro K Y R A D ha hD
  exact ha.change C.common (C.own i) hf (stationMoveLines a b U hu)
    (mul_nonneg (by norm_num) (hε N).le) hLift hD

end QG.Scalar.Measurements.Stations
