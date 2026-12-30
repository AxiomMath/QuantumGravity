import QG.Scalar.Measurements.Stations.Readout.StationRowCovariance

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Boson QG.Canonical.StationFlags MeasureTheory
open scoped Classical BigOperators Matrix

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The covariance follows the physical row list, and zero cross covariance persists
with every test block orthogonal to the incoming field and all listed ports. -/
theorem stationRowFold {ι κ α β : Type} [Fintype α] [Fintype β]
    {C : Amp → Amp → ℝ} (hC : StationCovariance C)
    {f : AxisIndex β → Amp} (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    {I : κ → Finset ι} (g : ∀ j, AxisIndex ↥(I j) → Amp)
    (hg : ∀ j, Shift (fun i => g j (i,false)) (fun i => g j (i,true)))
    (A : ∀ j, Matrix (AxisIndex β) (AxisIndex ↥(I j)) ℝ)
    (hA : ∀ j k, g j k =ᵐ[volume] ∑ i, A j i k • f i)
    (P : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (Z : ∀ j, Matrix (AxisIndex α) (AxisIndex ↥(I j)) ℝ)
    (W : Matrix (AxisIndex α) (AxisIndex α) ℝ) (d : ℝ)
    (hW : Wᵀ = W) (hP : Pᵀ * W * P = stationCovMatrix C f f)
    (l : List κ) (hl : l.Nodup)
    (hZ : ∀ j ∈ l, (Z j)ᵀ * W * Z j = d • (1 : Matrix (AxisIndex ↥(I j)) (AxisIndex ↥(I j)) ℝ))
    (hCross : ∀ j ∈ l, Pᵀ * W * Z j = 0)
    (hApart : ∀ j ∈ l, ∀ k ∈ l, j ≠ k → (Z j)ᵀ * W * Z k = 0) :
    let P' := l.foldl (fun Q j => Q + (Z j-Q*A j)*symplecticAdjoint (A j)) P
    (P')ᵀ * W * P' = stationCovMatrix
      (l.foldl (fun R j => stationPrefixCovariance d (g j) R) C) f f ∧
    ∀ {τ : Type} {I' : Finset τ} (B : Matrix (AxisIndex α) (AxisIndex ↥I') ℝ),
      Pᵀ * W * B = 0 → (∀ j ∈ l, (Z j)ᵀ * W * B = 0) → (P')ᵀ * W * B = 0 := by
  induction l generalizing C P with
  | nil =>
    exact ⟨hP, fun _ hB _ => hB⟩
  | cons j l ih =>
    let Q := P + (Z j - P * A j) * symplecticAdjoint (A j)
    have hj : j ∈ j :: l := List.mem_cons_self
    have hTail {k : κ} (hk : k ∈ l) : k ∈ j :: l := List.mem_cons_of_mem j hk
    have hNodup := List.nodup_cons.mp hl
    have hStep {τ : Type} {I' : Finset τ} :
        Qᵀ * W * Q = stationCovMatrix (stationPrefixCovariance d (g j) C) f f ∧
        ∀ (B : Matrix (AxisIndex α) (AxisIndex ↥I') ℝ),
          Pᵀ * W * B = 0 → (Z j)ᵀ * W * B = 0 → Qᵀ * W * B = 0 :=
      stationRowCovariance hC hf (hg j) (A j) (hA j) P (Z j) W d hW hP
        (hZ j hj) (hCross j hj)
    have hQCross (k : κ) (hk : k ∈ l) : Qᵀ * W * Z k = 0 :=
      (hStep (I' := I k)).2 (Z k) (hCross k (hTail hk))
        (hApart j hj k (hTail hk) (fun h => hNodup.1 (h.symm ▸ hk)))
    obtain ⟨hFinal, hExternal⟩ :=
      ih (hC.step d (g j) (hg j)) Q (hStep (I' := I j)).1 hNodup.2
        (fun k hk => hZ k (hTail hk)) hQCross
        (fun k hk m hm hne => hApart k (hTail hk) m (hTail hm) hne)
    refine ⟨hFinal, ?_⟩
    intro τ I' B hB hPorts
    exact hExternal B ((hStep (I' := I')).2 B hB (hPorts j hj)) (fun k hk => hPorts k (hTail hk))

end QG.Scalar.Measurements.Stations
