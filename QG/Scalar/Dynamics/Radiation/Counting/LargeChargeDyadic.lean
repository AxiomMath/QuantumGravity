import QG.Scalar.Fields.Returns.Closing.LargeReturnDomains
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDyadic
import QG.Scalar.Fields.Returns.Closing.LargeReturnMoments

/-! Incident dyads for the centred physical charge graphs. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition QG.Spectral QG.Scalar.Fields
open private closing_band_incident_norm from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDyadic
open private response_projection_supported response_projection_contract
  from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_split from QG.Scalar.Fields.Probes.Moments.ResponseFittedLowBand
open private norm_at4_le from QG.Scalar.Fields.Returns.Closing.LargeReturnMoments

variable {c : Constants} {x : Realized c}

/-- Component zero is the physical energy operator. The three remaining
components are the maximal momentum operators in the same charge law. -/
def chargeComponent (x : Realized c) : Index → PartialOp x.H :=
  Fin.cases x.D.energy.operator x.C.momentum

/-- A bound on the actual centred graph, separately for each component
of the joint charge. -/
def CenteredChargeBound (x : Realized c) (C : Four) (v : x.H.E) (δ : ℝ) : Prop :=
  ∀ i : Index, ∃ y, Graph (chargeComponent x i) v y ∧ ‖y - at4 C i • v‖ ≤ δ

theorem CenteredChargeBound.add {C : Four} {v u : x.H.E} {D B : ℝ}
    (hv : CenteredChargeBound x C v D) (hu : CenteredChargeBound x C u B) :
    CenteredChargeBound x C (v + u) (D + B) := by
  intro i
  obtain ⟨z, hz, hzn⟩ := hv i
  obtain ⟨w, hw, hwn⟩ := hu i
  refine ⟨z+w, graphMem.mpr ((chargeComponent x i).graph.add_mem
    (graphMem.mp hz) (graphMem.mp hw)), ?_⟩
  rw [smul_add, add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hzn hwn)

theorem CenteredChargeBound.mono {C : Four} {v : x.H.E} {D B : ℝ}
    (hv : CenteredChargeBound x C v D) (hDB : D ≤ B) :
    CenteredChargeBound x C v B :=
  fun i => let ⟨z, hz, hn⟩ := hv i; ⟨z, hz, hn.trans hDB⟩

theorem CenteredChargeBound.recenter {C C' : Four} {v : x.H.E} {D : ℝ}
    (hv : CenteredChargeBound x C v D) :
    CenteredChargeBound x C' v (D + ‖C-C'‖ * ‖v‖) := by
  intro i
  obtain ⟨z,hz,hzn⟩ := hv i
  refine ⟨z,hz,?_⟩
  have hAt : at4 (C-C') i = at4 C i - at4 C' i := by
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have hEq : z - at4 C' i • v = (z - at4 C i • v) + at4 (C-C') i • v := by
    rw [hAt, sub_smul]
    abel
  rw [hEq]
  exact (norm_add_le _ _).trans (add_le_add hzn
    ((norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right (norm_at4_le _ _) (norm_nonneg _))))

theorem CenteredChargeBound.of_energy {C : Four} {v y : x.H.E}
    (hy : Graph x.D.energy.operator v y) :
    CenteredChargeBound x C v (‖y‖ + ‖C‖ * ‖v‖) := by
  have hUncentered (i : Index) : ∃ z, Graph (chargeComponent x i) v z ∧ ‖z‖ ≤ ‖y‖ := by
    refine Fin.cases ⟨y,hy,le_rfl⟩ (fun j => ?_) i
    obtain ⟨_, hy', hspatial⟩ := physical_charge_graphs hy.choose
    rw [graphUnique hy' hy] at hspatial
    exact hspatial j
  intro i
  obtain ⟨z,hz,hzN⟩ := hUncentered i
  exact ⟨z,hz,(norm_sub_le _ _).trans (add_le_add hzN ((norm_smul _ _).trans_le
    (mul_le_mul_of_nonneg_right (norm_at4_le _ _) (norm_nonneg _))))⟩

theorem CenteredChargeBound.rms {C : Four} {v : x.H.E} {D B : ℝ}
    (hv : CenteredChargeBound x C v D) (hDB : D < B) :
    chargeRms x v C B := by
  have h (i : Index) := (hv i).imp fun _ ⟨hy, hn⟩ => And.intro hy (hn.trans_lt hDB)
  exact ⟨h 0, fun i => h i.succ⟩

/-- Sum the centred graphs through a closed incident cap. No estimate at
the cutoff or on an infinite unbounded-column series is used. -/
theorem centeredCharge_dyadic_cap (E : Spectrum x.H) (hE : E.nonnegative)
    (U : Op x.H) (C : Four) {p q cap B : ℝ} (hp : 0 ≤ p) (hq : q < p)
    (hcap : 1 ≤ cap) (hB : 0 ≤ B)
    (hBand : ∀ j : ℕ, (2 : ℝ)^j ≤ cap → ∀ v : x.H.E,
      (∀ᵐ e ∂E.law v, (2 : ℝ)^j ≤ 1+e ∧ 1+e ≤ 2*(2 : ℝ)^j ∧ 1+e ≤ cap) →
      CenteredChargeBound x C (U v) (B*((2 : ℝ)^j)^q*‖v‖))
    {v z : x.H.E} (hz : Graph (E.power p) v z) :
    CenteredChargeBound x C (U (E.P (Iic (cap-1)) v))
      (B*(1+(1-(2 : ℝ)^(q-p))⁻¹)*‖z‖) := by
  let R (j : ℕ) := (2 : ℝ)^j
  let D (j : ℕ) := min cap (R j)
  let ρ := (2 : ℝ)^(q-p)
  have hR (j : ℕ) : 0 < R j := by dsimp [R]; positivity
  have hρ₀ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hq)
  have hPrice {F : Set ℝ} (hF : MeasurableSet F) (j : ℕ) (hj : R j ≤ cap)
      (hS : ∀ᵐ e ∂E.law (E.P F v), R j ≤ 1+e ∧ 1+e ≤ 2*R j ∧ 1+e ≤ cap) :
      CenteredChargeBound x C (U (E.P F v)) (B*ρ^j*‖z‖) := by
    have hb := hBand j hj (E.P F v) hS
    have hN := closing_band_incident_norm E hp (hR j) (hS.mono fun _ he => he.1)
      (projectionGraph hF (powerMeas p) hz)
    apply hb.mono
    calc
      _ ≤ B*(R j)^q*((R j)^(-p)*‖z‖) := mul_le_mul_of_nonneg_left
        (hN.trans (mul_le_mul_of_nonneg_left (response_projection_contract E hF z)
          (Real.rpow_nonneg (hR j).le _))) (mul_nonneg hB (Real.rpow_nonneg (hR j).le _))
      _ = _ := by
        have hPow : (R j)^q*(R j)^(-p) = ρ^j := by
          rw [← Real.rpow_add (hR j),← sub_eq_add_neg]
          dsimp only [R,ρ]
          rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
            mul_comm (j : ℝ),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
        rw [← mul_assoc, mul_assoc B, hPow]
  have hBase : CenteredChargeBound x C (U (E.P (Iic (D 0-1)) v)) (B*‖z‖) := by
    have hD : D 0 = 1 := by simp [D,R,min_eq_right hcap]
    have h0 : R 0 ≤ cap := by simpa only [R,pow_zero] using hcap
    rw [hD,sub_self]
    have hS : ∀ᵐ e ∂E.law (E.P (Iic (0:ℝ)) v), R 0 ≤ 1+e ∧ 1+e ≤ 2*R 0 ∧ 1+e ≤ cap := by
      filter_upwards [response_projection_supported E measurableSet_Iic v,
        positiveAE hE (E.P (Iic (0:ℝ)) v)] with e he hPos
      have he' : e ≤ 0 := he
      simp only [R,pow_zero,mul_one]
      exact ⟨by linarith,by linarith,by linarith⟩
    simpa only [pow_zero,mul_one] using hPrice measurableSet_Iic 0 h0 hS
  have hStep (j : ℕ) : CenteredChargeBound x C (U (E.P (Ioc (D j-1) (D (j+1)-1)) v))
      (B*ρ^j*‖z‖) := by
    have hNext : R j ≤ R (j+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
    by_cases hj : R j ≤ cap
    · apply hPrice measurableSet_Ioc j hj
      filter_upwards [response_projection_supported E measurableSet_Ioc v] with e he
      have hLower : D j = R j := min_eq_right hj
      have hUpper : D (j+1) ≤ 2*R j := by
        exact (min_le_right cap (R (j+1))).trans_eq (by simp [R,pow_succ,mul_comm])
      exact ⟨by linarith [he.1], by linarith [he.2], by linarith [he.2,min_le_left cap (R (j+1))]⟩
    · have hEq : D j = D (j+1) := by
        dsimp only [D]
        rw [min_eq_left (le_of_not_ge hj),min_eq_left ((le_of_not_ge hj).trans hNext)]
      rw [hEq,Ioc_self,(lawZero E MeasurableSet.empty v).mp measure_empty,map_zero]
      intro i
      exact ⟨0,graphMem.mpr (chargeComponent x i).graph.zero_mem,by
        rw [smul_zero,sub_zero,norm_zero]
        exact mul_nonneg (mul_nonneg hB (pow_nonneg hρ₀ j)) (norm_nonneg _)⟩
  have hSum (j : ℕ) : CenteredChargeBound x C (U (E.P (Iic (D j-1)) v))
      (B*(1+∑ i ∈ Finset.range j, ρ^i)*‖z‖) := by
    induction j with
    | zero => simpa only [Finset.range_zero,Finset.sum_empty,add_zero,mul_one] using hBase
    | succ j ih =>
      have hMono : D j ≤ D (j+1) := min_le_min_left _
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
      have he := ih.add (hStep j)
      rw [← map_add, response_projection_split E (sub_le_sub_right hMono 1) v] at he
      simpa only [Finset.sum_range_succ,← add_assoc,add_mul,mul_add] using he
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt cap (by norm_num : (1:ℝ) < 2)
  have hD : D j = cap := min_eq_left hj.le
  have hjSum := hSum j
  rw [hD] at hjSum
  apply hjSum.mono
  have hs := summable_geometric_of_lt_one hρ₀ hρ₁
  have hg : (∑ i ∈ Finset.range j, ρ^i) ≤ (1-ρ)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hρ₀ hρ₁]
    exact hs.sum_le_tsum _ (fun i _ => pow_nonneg hρ₀ i)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_right hg 1) hB) (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
