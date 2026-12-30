import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredUpper
import QG.Scalar.Integration.Placement.RegisteredRadialGraph

/-! The radial generator defect on the upper tail of the reached graph. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical Scattering QG.Spectral
open private response_projection_contract
  from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered

variable {c : Constants} {x : Realized c} {factors : Factors x}
variable {pack : Packets x} {collision : CollisionData}

/-- The four late factors followed by placement and regularization are
the literal word before the radial factor. -/
theorem rareReturn_outgoing_pre_radial_graphControl (h : FactorBounds factors) :
    GraphControl x.F.energy (((((factors.emission.trans factors.occupied).trans
      factors.clockRotation.symm).trans factors.binding).trans factors.placement).trans factors.regular) := by
  exact graphControl_trans (graphControl_trans (graphControl_trans (graphControl_trans
    (graphControl_trans (h factors.emission (by simp)).1 (h factors.occupied (by simp)).1)
    (h factors.clockRotation (by simp)).2) (h factors.binding (by simp)).1)
    (h factors.placement (by simp)).1) (h factors.regular (by simp)).1

/-- A high shifted energy power of the reached vector prices the full
radial generator defect after a strict upper cut. The shifted image
identifies the defect since the identity terms cancel. -/
theorem rareReturn_outgoing_radial_tail_of_power {H : Hilbert}
    (E : Spectrum H) (U : Unitary H H) {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ v z, Graph (E.power 1) v z → E.graphBound 1 (U v) (C * ‖z‖))
    {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) {v r z : H.E}
    (hr : Graph E.operator v r) (hz : Graph (E.power (p+1)) v z) :
    let T := E.P (Ioi a)
    ∃ e, Graph E.operator (U (T v)) (U (T r) + e) ∧
      ‖e‖ ≤ (C+1)*((1+a)^(-p))*‖z‖ := by
  intro T
  have hrT := projectionGraph (measurableSet_Ioi (a := a)) freqMeas hr
  have hzT := projectionGraph (measurableSet_Ioi (a := a)) (powerMeas (p+1)) hz
  have hShift := (powerOne E (T v) (T r)).mpr hrT
  have hdom : ∀ᵐ t ∂E.law (T v),
      ‖powerSymbol 1 t‖ ≤ (1+a)^(-p) * ‖powerSymbol (p+1) t‖ := by
    have hSupport : ∀ᵐ t ∂E.law (T v), t ∈ Ioi a := by
      change ∀ᵐ t ∂E.law (E.P (Ioi a) v), t ∈ Ioi a
      rw [projLaw E measurableSet_Ioi]
      exact ae_restrict_mem measurableSet_Ioi
    filter_upwards [hSupport] with t ht
    have hta : a < t := ht
    have hbase : 0 < 1+a := by linarith
    have htbase : 0 < 1+t := by linarith
    have hi : (1+t)^(-p) ≤ (1+a)^(-p) := by
      apply Real.rpow_le_rpow_of_nonpos hbase (by linarith)
      linarith
    have he : (1+t)^(-p) * (1+t)^(p+1) = 1+t := by
      rw [← Real.rpow_add htbase, show -p+(p+1) = 1 by ring, Real.rpow_one]
    rw [powerSymbol, powerSymbol, Complex.norm_real, Complex.norm_real, Real.rpow_one,
      Real.norm_of_nonneg htbase.le, Real.norm_of_nonneg (Real.rpow_nonneg htbase.le _)]
    exact he.symm.le.trans (mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg htbase.le _))
  obtain ⟨zT, hzGraph, hzn⟩ := graphOfDomination (powerMeas 1) (powerMeas (p+1)) hzT
    (Real.rpow_nonneg (by linarith : 0 ≤ 1+a) _) hdom
  have hBound : ‖T r + T v‖ ≤ (1+a)^(-p) * ‖z‖ := by
    rw [graphUnique hzGraph hShift] at hzn
    have hContract : ‖T z‖ ≤ ‖z‖ := by
      change ‖E.P (Ioi a) z‖ ≤ ‖z‖
      rw [← boundedInd E measurableSet_Ioi, ← one_mul ‖z‖]
      exact (E.bounded (ind (Ioi a))).le_of_opNorm_le
        (boundedNorm E (indBB measurableSet_Ioi) zero_le_one (fun t => by
          by_cases ht : t ∈ Ioi a <;> simp [ind, ht])) z
    exact hzn.trans (mul_le_mul_of_nonneg_left hContract
      (Real.rpow_nonneg (by linarith : 0 ≤ 1+a) _))
  obtain ⟨q, hq, hqn⟩ := hU _ _ hShift
  refine ⟨q - U (T r + T v), ?_, ?_⟩
  · apply (powerOne E _ _).mp
    convert hq using 1
    rw [map_add]
    abel
  · calc
      _ ≤ ‖q‖ + ‖U (T r + T v)‖ := norm_sub_le _ _
      _ ≤ (C+1)*‖T r + T v‖ := by rw [U.norm_map, add_mul, one_mul]; exact add_le_add hqn le_rfl
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hBound (by positivity)

private theorem upper_tail_cut_weight (c : Constants) (j : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    (1+c.mass*L^(1/32 : ℝ))^(-(32*j : ℝ)) ≤ c.mass^(-(32*j : ℝ)) * L^(-(j : ℝ)) := by
  have h₀ : 0 ≤ L := zero_le_one.trans hL
  have hm := planck_pos c
  have hpos : 0 < c.mass*L^(1/32 : ℝ) :=
    mul_pos hm (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _)
  calc
    _ ≤ (c.mass*L^(1/32 : ℝ))^(-(32*j : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
    _ = _ := by
      rw [Real.mul_rpow hm.le (Real.rpow_nonneg h₀ _), ← Real.rpow_mul h₀,
        show (1/32 : ℝ)*(-(32*j : ℝ)) = -(j : ℝ) by ring]

/-- Uniform integer moments on the signed first kick propagate through
the literal pre-radial word and pay the generator defect at the fixed
growing cutoff. The reached pre-radial image is supplied as a graph. -/
theorem rareReturn_outgoing_radial_tail_of_frame_moments
    (hFactors : FactorBounds factors) (A : Shear c) (S : Sectors x.H) (f : Amp)
    {B η d : ℝ}
    (hMoments : ∀ m : ℕ, ∃ D ≥ (0 : ℝ), ∀ {L R b : ℝ},
      1 ≤ L → 1 ≤ R → R ≤ L^(1/100 : ℝ) → L*b^2 ≤ B → ∀ {w : x.H.E},
      x.F.energy.P (Iic (R*L^η)) w = w →
      x.F.energy.graphBound m (rareReturnOutgoingFirstKickFrame A S f L b w) (D*‖w‖))
    (hRadial : QG.Scalar.Integration.PowerOrderOn x.F.energy factors.radial univ 1 1)
    (j : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {L R b : ℝ}, 1 ≤ L → 1 ≤ R → R ≤ L^(1/100 : ℝ) →
      L*b^2 ≤ B → ∀ (s : ℝ) {w y ePre : x.H.E},
      x.F.energy.P (Iic (R*L^η)) w = w →
      let E := x.F.energy
      let V := (((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
        factors.binding).trans factors.placement).trans factors.regular)
      let u := rareReturnOutgoingFirstKickFrame A S f L b w
      let v := V (E.P (Ioi d) (x.F.free s u))
      let r := V (E.P (Ioi d) (x.F.free s y)) + ePre
      let T := E.P (Ioi (c.mass*L^(1/32 : ℝ)))
      Graph E.operator v r →
      ∃ e, Graph E.operator (factors.radial (T v)) (factors.radial (T r) + e) ∧
        ‖e‖ ≤ K*L^(-(j : ℝ))*‖w‖ := by
  let E := x.F.energy
  let p : ℝ := 32*j
  let V := (((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
    factors.binding).trans factors.placement).trans factors.regular)
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  obtain ⟨q, C, _, hC, hV⟩ := rareReturn_outgoing_pre_radial_graphControl hFactors (p+1) (by dsimp [p]; positivity)
  obtain ⟨m : ℕ, hm⟩ := exists_nat_ge q
  obtain ⟨D, hD, hM⟩ := hMoments m
  obtain ⟨F, hF, hU⟩ := hRadial
  let K := (F+1)*c.mass^(-p)*C*D
  have hmass := planck_pos c
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro L R b hL hR hRup hb s w y ePre hw E' V' u v r T hPre
  obtain ⟨z, hz, hzn⟩ := hM hL hR hRup hb hw
  obtain ⟨z', hz', hz'n⟩ := powerMono hE hm hz
  obtain ⟨hs, hsn⟩ := response_free_energyGraph q s hz'
  have hcut := projectionGraph (measurableSet_Ioi (a := d)) (powerMeas q) hs
  obtain ⟨zV, hzV, hzVn⟩ := closing_apply_graphControl hV hcut
  have hVbound : ‖zV‖ ≤ C*(D*‖w‖) := by
    apply hzVn.trans (mul_le_mul_of_nonneg_left _ hC.le)
    exact (response_projection_contract E measurableSet_Ioi _).trans (hsn.le.trans (hz'n.trans hzn))
  have hA : 0 ≤ c.mass*L^(1/32 : ℝ) := by positivity
  obtain ⟨e, he, hen⟩ := rareReturn_outgoing_radial_tail_of_power E factors.radial hF
    (fun v z => hU v (mem_univ v) z) hA (show 0 ≤ p by dsimp [p]; positivity) hPre hzV
  refine ⟨e, he, hen.trans ?_⟩
  calc
    _ ≤ (F+1)*(c.mass^(-p)*L^(-(j : ℝ)))*(C*(D*‖w‖)) := by
      gcongr
      exact upper_tail_cut_weight c j hL
    _ = _ := by dsimp only [K]; ring

end QG.Scalar.Fields
