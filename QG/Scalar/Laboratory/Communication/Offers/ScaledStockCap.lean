import QG.Scalar.Laboratory.Communication.Apertures.CompactStockCap
import QG.Scalar.Fields.Transfers.MovingEnergyDilation

/-! The closed sharp-cut error scales with the original free energy
projection and the transported ordinary zero-clock range. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory.ScaledStockCap

open ScalarModel Boson Recognition Canonical.Timing Canonical.InstalledSupply QG.Scalar.Laboratory
open ScalarModel.Lab (Frequency)
open CompactStockCap

variable {c : Constants} {x : Realized c} {r r' : ℕ}

/-- The original upper sharp energy projection intertwines the dilation
with the reciprocal energy scale. -/
theorem energyCutoff_scaling (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) (d : ℝ) (v : x.H.E) :
    x.F.energy.P (Iic (d / L)) (S.scaling L v) =
      S.scaling L (x.F.energy.P (Iic d) v) := by
  have hInd : (fun t : ℝ => ind (Iic (d / L)) (t / L)) = ind (Iic d) := by
    funext t
    simp only [ind, indicator, mem_Iic, div_le_div_iff_of_pos_right hL, Pi.one_apply]
  have h := Fields.moving_free_energy_gate_dilation c S hL
    (indBB (measurableSet_Iic (a := d / L))) v
  dsimp only at h
  rw [hInd, boundedInd _ measurableSet_Iic, boundedInd _ measurableSet_Iic] at h
  simpa only [hF] using h

/-- Dilation takes the actual sharp-cut zero-clock space onto the
reciprocally capped transported clock space. -/
theorem mem_capSpace_scaling (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) (T : Columns x.H (Clock r → ℕ)) (T' : Columns x.H (Clock r' → ℕ))
    (hRange : range (T'.V 0) = S.scaling L '' range (T.V 0)) (d : ℝ) (v : x.H.E) :
    S.scaling L v ∈ zeroClockCapSpace T' (d / L) ↔ v ∈ zeroClockCapSpace T d := by
  let V := S.scaling L
  rw [mem_zeroClockCapSpace_iff, mem_zeroClockCapSpace_iff, hRange,
    energyCutoff_scaling S hF hL]
  constructor
  · rintro ⟨⟨a, ha, hav⟩, hCut⟩
    exact ⟨V.injective hav ▸ ha, V.injective hCut⟩
  · rintro ⟨hv, hCut⟩
    exact ⟨mem_image_of_mem V hv, congrArg V hCut⟩

/-- The original sharp zero-clock distance is exactly preserved by
transporting both the vector and the capped space. -/
theorem cap_error_scaling (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) (T : Columns x.H (Clock r → ℕ)) (T' : Columns x.H (Clock r' → ℕ))
    (hRange : range (T'.V 0) = S.scaling L '' range (T.V 0)) (d : ℝ) (v : x.H.E) :
    ‖S.scaling L v - zeroClockCapProjection T' (d / L) (S.scaling L v)‖ =
      ‖v - zeroClockCapProjection T d v‖ := by
  let V := S.scaling L
  let p := zeroClockCapProjection T d v
  let q := zeroClockCapProjection T' (d / L) (V v)
  have hp : p ∈ zeroClockCapSpace T d :=
    (zeroClockCapSpace T d).starProjection_apply_mem v
  have hq : q ∈ zeroClockCapSpace T' (d / L) :=
    (zeroClockCapSpace T' (d / L)).starProjection_apply_mem (V v)
  have hForward : V p ∈ zeroClockCapSpace T' (d / L) :=
    (mem_capSpace_scaling S hF hL T T' hRange d p).mpr hp
  have hBackward : V.symm q ∈ zeroClockCapSpace T d := by
    apply (mem_capSpace_scaling S hF hL T T' hRange d (V.symm q)).mp
    change V (V.symm q) ∈ _
    simpa only [V.apply_symm_apply] using hq
  change ‖V v - q‖ = ‖v - p‖
  apply le_antisymm
  · calc
      _ ≤ ‖V v - V p‖ := cap_error_le_candidate T' (d / L) (V v) hForward
      _ = _ := by rw [← map_sub, V.norm_map]
  · calc
      _ ≤ ‖v - V.symm q‖ := cap_error_le_candidate T d v hBackward
      _ = _ := by rw [← V.norm_map (v - V.symm q), map_sub, V.apply_symm_apply]

/-- The same threshold works uniformly for every positive dilation.
The stock and profile tolerances are unchanged at the cutoff d/L. -/
theorem exists_cutoff_for_scaled_budgets
    {T : Columns x.H (Clock r → ℕ)} {f : Preset → Frequency r → Amp}
    (P : DialPacketCore T f) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {J : Type*} [Finite J] (u : J → ℕ → x.H.E)
    (hu : ∀ i, HasSum (fun k => ‖u i k‖ ^ 2) 1)
    (huZero : ∀ i k, u i k ∈ range (T.V 0))
    {K : Set x.H.E} (hK : IsCompact K) (hKZero : K ⊆ range (T.V 0))
    {ε ε₀ η η₀ : ℝ} (hε₀ : 0 < ε₀) (hε : ε₀ < ε)
    (hη₀ : 0 < η₀) (hη : η₀ < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ d ≥ D, ∀ (L : ℝ), 0 < L →
      ∀ (T' : Columns x.H (Clock r' → ℕ)),
      range (T'.V 0) = S.scaling L '' range (T.V 0) →
      (∀ i, (∑' k, ENNReal.ofReal
        (‖S.scaling L (u i k) - zeroClockCapProjection T' (d / L) (S.scaling L (u i k))‖ ^ 2)) +
        ENNReal.ofReal (ε₀ ^ 2) ≤ ENNReal.ofReal (ε ^ 2)) ∧
      ∀ v ∈ S.scaling L '' K,
        ‖v - zeroClockCapProjection T' (d / L) v‖ ^ 2 + η₀ ^ 2 ≤ η ^ 2 := by
  obtain ⟨D, hD, hBudget⟩ := exists_cutoff_for_budgets P u hu huZero hK hKZero hε₀ hε hη₀ hη
  refine ⟨D, hD, fun d hd L hL T' hRange => ?_⟩
  obtain ⟨hPrep, hProfile⟩ := hBudget d hd
  constructor
  · intro i
    simpa only [cap_error_scaling S hF hL T T' hRange] using hPrep i
  · rintro _ ⟨v, hv, rfl⟩
    rw [cap_error_scaling S hF hL T T' hRange]
    exact hProfile v hv

end QG.Scalar.Measurements.Laboratory.ScaledStockCap
