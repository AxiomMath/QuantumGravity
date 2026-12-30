import QG.Scalar.Fields.Newton.Cubic.NewtonCubicPureCap
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadReference
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadCount
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadCompression

/-! Joint caps for arbitrary pure shells, including the vanishing small radii. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges)
open private cubic_cap_widen from QG.Scalar.Fields.Newton.Cubic.NewtonCubicPureCap
open private outgoing_bounded_energy_support from QG.Scalar.Dynamics.Radiation.Counting.RareReturnOutgoingLowPrefix
open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ}

/-- Below the first annular quantum the exact pure shell kills the column. -/
private theorem broad_pure_annular_zero (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (i : ℕ) {b : ℝ} (hb : 0 ≤ b) (hBelow : b < idealColourCutEdge w i)
    (v : (idealColourEnergyPower completedSectors c).domain) (hv : boundedEnergy (base c) b v.val) :
    newtonCubicShell C w i v = 0 := by
  let S := completedSectors
  let s := idealColourCutRadius w i
  let ℓ := wickVertexDyadicStageLength (w.J i)
  let e := idealColourCutEdge w i
  let D := b + 2*w.C₁/s
  have hs := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hℓ := (idealColourCut_stage w i).1
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have he : 0 < e := idealColourCut_edge_pos w i
  have hC₁ : 0 ≤ 2*w.C₁ := by linarith [w.energy, c.quantum]
  have hD : 0 ≤ D := add_nonneg hb (div_nonneg hC₁ hs.le)
  have hHigh : BroadHighCap (base c) 0 b v.val := by
    intro n
    filter_upwards [outgoing_bounded_energy_support hv n] with k hk
    intro σ hσ
    refine (show (∑ j, if (0:ℝ) < c.hbar * ‖k j‖ then c.hbar * ‖k j‖ else 0) ≤
      (freeTotal c.hbar k).1 from ?_).trans (hk fun hZero => hσ (congrFun hZero σ))
    rw [freeTotal_time]
    exact Finset.sum_le_sum fun j _ => by split; exact le_rfl; exact mul_nonneg c.quantum.le (norm_nonneg _)
  let M := (relativeEntry_countBandNumber (wickVertexDyadic_annulus s ℓ)
    (wickVertexDyadic_annulus_measurable s ℓ)).spectral S
  let P := M.P (Iic (0:ℝ))
  have hFix : P v.val = v.val := by
    have hCount : M.P (Iic (b/e)) v.val = v.val :=
      BroadHighCap.count (x := base c) S rfl hs hℓ₀ he hHigh
    rw [broad_count_floor S s ℓ (div_nonneg hb he.le),
      Nat.floor_eq_zero.mpr ((div_lt_one he).mpr hBelow), Nat.cast_zero] at hCount
    exact hCount
  let U := broadReferenceRow C w hD i
  have hRow := broad_reference_row C w hD i
  obtain ⟨_,_,hRaw⟩ := broad_raw_compression C c (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2
  have hRawBound := hRaw hs hℓ (w.I i) (w.meets i) S hD (idealColourCutReferenceCap w D i)
    (idealColourCutReferenceProfile w D i) (idealColourCut_reference_bounded w D i) U hRow 0
  have hRawZero : (U + U.adjoint).comp P = 0 := by
    apply norm_le_zero_iff.mp
    simpa only [P, M, Nat.cast_zero, Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0), mul_zero]
      using hRawBound
  have hProject := broad_projectedShell_compression S c.hbar (w.C₁/s) (w.C₂/s^2) s ℓ
    (U + U.adjoint) 0
  have hZero : wickVertexDyadic_projectedShell S c.hbar (w.C₁/s) (w.C₂/s^2) 0 = 0 := by
    simpa only [sub_self] using
      wickVertexDyadic_projectedShell_sub S c.hbar (w.C₁/s) (w.C₂/s^2) U U
  have hComp : (broadReference C w hD i).comp P = 0 := by
    change (wickVertexDyadic_projectedShell S c.hbar (w.C₁/s) (w.C₂/s^2) (U + U.adjoint)).comp P = 0
    exact hProject.trans (hRawZero ▸ hZero)
  have hEval := DFunLike.congr_fun hComp v.val
  rw [ContinuousLinearMap.comp_apply, hFix, zero_apply] at hEval
  rw [← broad_reference_interior C w hD i v hv (show b + 2*w.C₁/s ≤ D from le_rfl)]
  exact hEval

/-- A pure cubic shell has a joint transfer proportional to the incident cap
and an inverse-scale number price, uniformly in its radius. -/
theorem broad_pure_cap (C : WickVertexCubeFamily N) (w : SplittingWindows N c) :
    ∃ K ≥ (1:ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ i : ℕ,
      let ℓ := wickVertexDyadicStageLength (w.J i)
      let E := completedSectors.jointEnergy (L*c.hbar) 1
      let Q := newtonCubicShell C w i
      (∀ u v : (idealColourEnergyPower completedSectors c).domain,
        ⟪Q u,(v : completedHilbert.E)⟫_ℂ = ⟪(u : completedHilbert.E),Q v⟫_ℂ) ∧
      ∀ t ≥ (0:ℝ), ∀ v : (idealColourEnergyPower completedSectors c).domain,
        E.P (Iic t) v = (v : completedHilbert.E) →
        E.P (Iic ((K*ℓ)*(1+t))) (Q v) = Q v ∧
          ‖Q v‖ ≤ (K*ℓ^123/L)*(1+t)^4*‖(v : completedHilbert.E)‖ := by
  obtain ⟨V,hV,hLimit⟩ := newton_cubic_reference C w
  obtain ⟨K₀,hK₀,hNumber⟩ := newton_cubic_number C w
  let A := 24/c.hbar
  let B := A*(2*w.C₁)
  let K := 3+B+K₀*A
  have hA : 0 ≤ A := div_nonneg (by norm_num) c.quantum.le
  have hC₁ : 0 ≤ 2*w.C₁ := by linarith [w.energy, c.quantum]
  have hB : 0 ≤ B := mul_nonneg hA hC₁
  have hCost : 0 ≤ K₀*A := mul_nonneg hK₀ hA
  have hK : 1 ≤ K := by dsimp only [K]; linarith only [hB,hCost]
  refine ⟨K,hK,?_⟩
  intro L hL i ℓ E Q
  let S := completedSectors
  let s := idealColourCutRadius w i
  have hL₀ := zero_lt_one.trans_le hL
  have hs := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hℓ : 1 ≤ ℓ := (idealColourCut_stage w i).1
  have hℓ₀ := zero_lt_one.trans_le hℓ
  obtain ⟨hSym,hTransfer⟩ := pulse_contact_transfer C (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 w S V hV i Q (hLimit i)
  refine ⟨hSym,?_⟩
  intro t ht v hv
  by_cases hSmall : A*ℓ*t < L/s
  · let e := idealColourCutEdge w i
    have hLow : t/L < e := by
      have hFactor : 0 < c.hbar / (24*ℓ) :=
        div_pos c.quantum (mul_pos (by norm_num) hℓ₀)
      have h := mul_lt_mul_of_pos_left hSmall hFactor
      have hLeft : (c.hbar/(24*ℓ))*(A*ℓ*t) = t := by
        dsimp only [A]
        field_simp [c.quantum.ne',hℓ₀.ne']
      have hRight : (c.hbar/(24*ℓ))*(L/s) = e*L := by
        change (c.hbar/(24*ℓ))*(L/s) = (c.hbar/(24*s*ℓ))*L
        field_simp [hs.ne',hℓ₀.ne']
      rw [hLeft,hRight] at h
      exact (div_lt_iff₀ hL₀).mpr h
    have hZero : Q v = 0 := broad_pure_annular_zero C w i (div_nonneg ht hL₀.le) hLow v
      (newton_cubic_joint_free_cap S hL₀ hv)
    rw [hZero,map_zero,norm_zero]
    exact ⟨rfl,by positivity⟩
  · have hScale := le_of_not_gt hSmall
    constructor
    · have hCount (a : ℝ) (m : ℕ) (x : (idealColourEnergyPower S c).domain)
          (_ : (S.fock c.hbar).energy.P (Iic a) x.val = x.val)
          (hm : (S.fock c.hbar).number.P (Iic (m:ℝ)) x.val = x.val) :
          (S.fock c.hbar).number.P (Iic ((m+2:ℕ):ℝ)) (Q x) = Q x := by
        refine cubic_cap_widen _ (show ((m+1:ℕ):ℝ) ≤ ((m+2:ℕ):ℝ) from ?_) ?_
        · exact_mod_cast (show m+1 ≤ m+2 by omega)
        · exact newton_cubic_reference_count C (ramp c) (profile c) w S V hV
            (newtonCubicShell C w) hLimit i m x hm
      have hOut := newton_cubic_joint_transfer S c hL₀ (div_nonneg hC₁ hs.le) Q hTransfer hCount v hv
      apply cubic_cap_widen E _ hOut
      have hWidth : L*(2*w.C₁/s) ≤ B*ℓ*t := by
        calc
          _ = (2*w.C₁)*(L/s) := by ring
          _ ≤ (2*w.C₁)*(A*ℓ*t) := mul_le_mul_of_nonneg_left hScale hC₁
          _ = _ := by dsimp only [B]; ring
      have hSpan : t+2 ≤ 3*(ℓ*(1+t)) := by
        have hUp := le_mul_of_one_le_left (by positivity : 0 ≤ 1+t) hℓ
        linarith only [hUp,ht]
      have hSpanWidth : B*ℓ*t ≤ (B*ℓ)*(1+t) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hB hℓ₀.le)
      calc
        _ ≤ (3+B)*(ℓ*(1+t)) := by linarith only [hWidth,hSpan,hSpanWidth]
        _ ≤ K*(ℓ*(1+t)) := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith only [hCost])
          (by positivity)
        _ = _ := by ring
    · let F := (S.fock c.hbar).number
      obtain ⟨u,hu,huNorm⟩ := reached_wait_capped_power F (wickVertexDyadic_number_nonnegative S c.hbar)
        ht (by norm_num : (0:ℝ) ≤ 3) (newton_cubic_joint_number_cap S c hL₀.le hv)
      rw [Real.rpow_ofNat] at huNorm
      have hCoeff : 0 ≤ K₀*ℓ^122*s⁻¹ := by positivity
      have hInv : s⁻¹ ≤ (A*ℓ*t)/L := (le_div_iff₀ hL₀).mpr (by
        simpa only [mul_comm s⁻¹ L, div_eq_mul_inv] using hScale)
      have hPrice : K₀*ℓ^122*s⁻¹*(1+t)^3 ≤ (K*ℓ^123/L)*(1+t)^4 := by
        calc
          _ ≤ K₀*ℓ^122*((A*ℓ*t)/L)*(1+t)^3 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hInv (by positivity)) (by positivity)
          _ = ((K₀*A)*ℓ^123/L)*((1+t)^3*t) := by
            rw [show (123:ℕ) = 122+1 by decide, pow_add, pow_one]
            ring
          _ ≤ _ := by
            refine mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
              (by dsimp only [K]; linarith only [hB]) (by positivity)) hL₀.le) ?_ (by positivity) (by positivity)
            rw [show (4:ℕ) = 3+1 by decide, pow_add, pow_one]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      calc
        ‖Q v‖ ≤ K₀*ℓ^122*s⁻¹*‖u‖ := hNumber i v hu
        _ ≤ (K₀*ℓ^122*s⁻¹)*((1+t)^3*‖v.val‖) := mul_le_mul_of_nonneg_left huNorm hCoeff
        _ = (K₀*ℓ^122*s⁻¹*(1+t)^3)*‖v.val‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hPrice (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
