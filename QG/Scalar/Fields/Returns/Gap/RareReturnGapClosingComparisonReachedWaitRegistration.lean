import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
import QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

/-! Split the registration error of the literal post-kick column by energy. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

private theorem reached_wait_tail_power {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    {R q d : ℝ} (hR : 0 ≤ R) (hd : 0 ≤ d) {v z : H.E}
    (hv : Graph (E.power (q+d)) v z) :
    E.graphBound q (E.P (Ioi R) v) ((1+R)^(-d)*‖z‖) := by
  let P := E.P (Ioi R)
  have hRmeas : MeasurableSet (Ioi R) := measurableSet_Ioi
  have hProj := projectionGraph hRmeas (powerMeas (q+d)) hv
  have hCut (u : H.E) : ‖P u‖ ≤ ‖u‖ := by
    have hb := boundedNorm E (indBB (measurableSet_Ioi (a := R))) zero_le_one (fun e => by
      by_cases he : e ∈ Ioi R <;> simp [ind, he])
    rw [boundedInd E measurableSet_Ioi] at hb
    simpa only [P, one_mul] using (P.le_of_opNorm_le hb u)
  have hRpow : 0 ≤ (1+R)^(-d) := Real.rpow_nonneg (by positivity) _
  obtain ⟨y, hy, hyn⟩ := graphOfDomination (powerMeas q) (powerMeas (q+d)) hProj hRpow (by
    have hSupport : ∀ᵐ e ∂E.law (P v), e ∈ Ioi R := by
      rw [show P = E.P (Ioi R) from rfl, projLaw E measurableSet_Ioi]
      exact ae_restrict_mem measurableSet_Ioi
    filter_upwards [hSupport, positiveAE hE (P v)] with e he hPos
    have hb : 0 < 1+e := by positivity
    have hMono : (1+e)^(-d) ≤ (1+R)^(-d) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (add_le_add le_rfl (show R ≤ e from le_of_lt he)) (neg_nonpos.mpr hd)
    simp only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hb.le _)]
    calc
      _ = (1+e)^(-d) * (1+e)^(q+d) := by rw [← Real.rpow_add hb, show -d+(q+d) = q by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right hMono (Real.rpow_nonneg hb.le _))
  exact ⟨y, hy, hyn.trans (mul_le_mul_of_nonneg_left (hCut z) hRpow)⟩

variable {c : Constants} {x : Realized c}

/-- The independent map defect needs a sharp registration estimate only
on the comoving energy-capped part of the original post-kick column. Its
complement costs an arbitrary inverse power of the cap from the higher
input graph, with the explicit `sqrt L` loss from laboratory graph control. -/
theorem rareReturn_closing_reached_registration_split {f : Factors x}
    (hAssigned : Assigned x f) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧
      ∀ {L R d : ℝ}, 1 ≤ L → 0 ≤ R → 0 ≤ d → ∀ {w z : x.H.E} {J : ℝ},
        let D := (x.F.scaling L).symm
        let w₀ := x.F.scaling L (x.F.energy.P (Iic R) (D w))
        Graph (x.F.energy.power ((m : ℝ)+1+d)) (D w) z →
        x.F.energy.graphBound (1/2) (rareReturn_mapDefect x L w₀) J →
        x.F.energy.graphBound (1/2) (rareReturn_mapDefect x L w)
          (J + (Real.sqrt L*C+1) * (1+R)^(-d) * ‖z‖) := by
  obtain ⟨m, C, hC, hMap⟩ := rareReturn_closing_registered_scaled_map hAssigned S hF
    (p := (1/2)) (by norm_num)
  refine ⟨m, C, hC, ?_⟩
  intro L R d hL hR hd w z J D w₀ hz hLow
  let E := x.F.energy
  let U := x.J.trans x.energyMap
  let v₁ := E.P (Ioi R) (D w)
  let w₁ := x.F.scaling L v₁
  have hE := (freeOrbit x.F c.quantum).positive
  have hTail₀ : D w₁ = v₁ := (x.F.scaling L).symm_apply_apply _
  have hWeight : 0 ≤ (1+R)^(-d) := Real.rpow_nonneg (by positivity) _
  have hSplit : w₀ + w₁ = w := by
    change x.F.scaling L (E.P (Iic R) (D w)) + x.F.scaling L (E.P (Ioi R) (D w)) = w
    have hCap := response_projection_complement (x := x) (Iic R) measurableSet_Iic (D w)
    rw [compl_Iic] at hCap
    rw [← map_add, hCap, show x.F.scaling L (D w) = w from (x.F.scaling L).apply_symm_apply _]
  obtain ⟨zm, hzm, hzmN⟩ := powerMono hE (by linarith : (m:ℝ)+d ≤ (m:ℝ)+1+d) hz
  obtain ⟨zp, hzp, hzpN⟩ := powerMono hE
    (by linarith [Nat.cast_nonneg (α := ℝ) m] : 1/2+d ≤ (m:ℝ)+1+d) hz
  obtain ⟨ym, hym, hymN⟩ := reached_wait_tail_power E hE hR hd hzm
  obtain ⟨yp, hyp, hypN⟩ := reached_wait_tail_power E hE hR hd hzp
  have hym' : Graph (E.power m) (D w₁) ym := by rwa [hTail₀]
  obtain ⟨yu, hyu, hyuN⟩ := hMap hL hym'
  have hOne : rareReturn_mapDefect x L w₁ = D (U w₁) - v₁ := by
    change D (U w₁ - w₁) = _
    rw [map_sub, hTail₀]
  have hDef : rareReturn_mapDefect x L w = rareReturn_mapDefect x L w₀ + rareReturn_mapDefect x L w₁ := by
    conv_lhs => rw [← hSplit]
    simp only [rareReturn_mapDefect, map_add, map_sub]
    abel
  obtain ⟨y₀, hy₀, hy₀N⟩ := hLow
  refine ⟨y₀ + (yu-yp), ?_, ?_⟩
  · rw [hDef, hOne]
    exact graphMem.mpr ((E.power (1/2)).graph.add_mem (graphMem.mp hy₀)
      ((E.power (1/2)).graph.sub_mem (graphMem.mp hyu) (graphMem.mp hyp)))
  · have hu : ‖yu‖ ≤ Real.sqrt L*C*((1+R)^(-d)*‖z‖) := by
      rw [max_eq_right hL, ← Real.sqrt_eq_rpow, ← mul_assoc] at hyuN
      exact hyuN.trans (mul_le_mul_of_nonneg_left
        (hymN.trans (mul_le_mul_of_nonneg_left hzmN hWeight)) (mul_nonneg (Real.sqrt_nonneg L) hC.le))
    have hp : ‖yp‖ ≤ (1+R)^(-d)*‖z‖ := hypN.trans (mul_le_mul_of_nonneg_left hzpN hWeight)
    calc
      _ ≤ ‖y₀‖ + (‖yu‖ + ‖yp‖) := (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
      _ ≤ J + (Real.sqrt L*C*((1+R)^(-d)*‖z‖) + (1+R)^(-d)*‖z‖) :=
        add_le_add hy₀N (add_le_add hu hp)
      _ = _ := by ring

end QG.Scalar.Fields
