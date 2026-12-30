import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
import QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor

/-! Transfer of the Stone norm from the full energy cap to the active cap. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation

open private impulse_active_graph_iff impulse_active_bounded_preserves impulse_active_bounded_commutes
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- On the active cap, the generator satisfies the physical capped bound
whenever the Stone line commutes with the exterior displacements. -/
theorem stone_active_norm {H : Hilbert} (S : Sectors H) {G : Spectrum H}
    {U : ℝ → Unitary H H} (hs : Stone G U) {hbar : ℝ}
    {V : Set Space3} (hV : MeasurableSet V)
    (hLocal : ∀ t, ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∈ V → f k = 0) → ∀ v,
      U t (S.displacement f v) = S.displacement f (U t v))
    {A C : ℝ} (hC : 0 ≤ C)
    (hPhysical : ∀ v, (S.fock hbar).energy.P (Iic A) v = v →
      ∃ y, Graph G.operator v y ∧ ‖y‖ ≤ C*‖v‖)
    {v y : H.E} (hv : (impulseActiveEnergy S hbar hV).P (Iic A) v = v)
    (hy : Graph G.operator v y) : ‖y‖ ≤ C*‖v‖ := by
  let E := impulseActiveEnergy S hbar hV
  let P := E.P (Iic A)
  let g := ind (Iic A)
  have hg : IsBoundedBorel g := indBB measurableSet_Iic
  have hProj : E.bounded g = P := boundedInd E measurableSet_Iic
  have hIdem (x : H.E) : P (P x) = P x := by
    have h := E.inter (Iic A) (Iic A) measurableSet_Iic measurableSet_Iic
    rw [inter_self] at h
    exact (DFunLike.congr_fun h x).symm
  have hPres (x : H.E) (hx : x ∈ sharpOffBand S Vᶜ) : P x ∈ sharpOffBand S Vᶜ := by
    rw [← hProj]
    exact impulse_active_bounded_preserves S hbar hV hg hx
  have hCap (x : H.E) (hx : x ∈ sharpOffBand S Vᶜ) :
      (S.fock hbar).energy.P (Iic A) (P x) = P x := by
    have hGraph := graphBounded E hg (P x)
    rw [hProj, hIdem] at hGraph
    have hFull := (impulse_active_graph_iff S hbar hV hg.1 (hPres x hx)).mp hGraph
    rw [(S.fock hbar).energy.agrees g hg, everywhereGraph, boundedInd _ measurableSet_Iic] at hFull
    exact hFull
  have hZero (x : H.E) : U 0 x = x := by
    rw [hs.1]
    change G.bounded (Recognition.wave 0) x = x
    rw [waveZero, boundedOne]
  have hMove (t : ℝ) : ‖U t v - v‖ ≤ |t| * C*‖v‖ := by
    let T : Op H := (unitaryOp (U t) - 1).comp P
    have hT : ‖T‖ ≤ |t| * C := by
      refine impulse_local_norm S hV T ?_ ?_ (mul_nonneg (abs_nonneg t) hC) ?_
      · intro f hf hfV x
        have hComm : P (S.displacement f x) = S.displacement f (P x) := by
          rw [← hProj]
          exact impulse_active_bounded_commutes S hbar hV hg hf hfV x
        change U t (P (S.displacement f x)) - P (S.displacement f x) =
          S.displacement f (U t (P x) - P x)
        rw [hComm, hLocal t f hf hfV, map_sub]
      · intro x hx
        change U t (P x) - P x ∈ sharpOffBand S Vᶜ
        exact Submodule.sub_mem _ (impulse_local_preserves_active S hV (U t) (hLocal t) (hPres x hx))
          (hPres x hx)
      · intro x hx
        obtain ⟨w, hw, hwN⟩ := hPhysical (P x) (hCap x hx)
        have h := rareReturn_stone_move hs hw 0 t
        rw [hZero, sub_zero] at h
        change ‖U t (P x) - P x‖ ≤ |t| * C*‖x‖
        calc
          _ ≤ |t| * (C*‖P x‖) := h.trans (mul_le_mul_of_nonneg_left hwN (abs_nonneg t))
          _ = (|t| * C)*‖P x‖ := (mul_assoc ..).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left ((fromSpectral E).contract measurableSet_Iic x)
            (mul_nonneg (abs_nonneg t) hC)
    have h := T.le_of_opNorm_le hT v
    change ‖U t (P v) - P v‖ ≤ |t| * C*‖v‖ at h
    rwa [show P v = v from hv] at h
  have hSlope : Tendsto (fun t : ℝ => t⁻¹ • (U t v - v)) (𝓝[≠] (0 : ℝ)) (𝓝 (Complex.I • y)) := by
    simpa only [zero_add, hZero v] using ((hs.2 v y).mpr hy).tendsto_slope_zero
  have hBound : ‖Complex.I • y‖ ≤ C*‖v‖ := by
    apply le_of_tendsto hSlope.norm
    filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with t ht
    have ht₀ : t ≠ 0 := ht
    rw [norm_smul, norm_inv, Real.norm_eq_abs]
    calc
      _ ≤ |t|⁻¹ * (|t| * C*‖v‖) := mul_le_mul_of_nonneg_left (hMove t) (inv_nonneg.mpr (abs_nonneg t))
      _ = _ := by rw [mul_assoc |t| C, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht₀), one_mul]
  simpa only [norm_smul, Complex.norm_I, one_mul] using hBound

end QG.Scalar.Dynamics.Radiation
