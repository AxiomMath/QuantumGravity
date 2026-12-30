import QG.Scalar.Dynamics.Radiation.SoftModes.SoftColourSupport
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration

/-! Removing the five prefix maps and the outer map at the two ends of a flight. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Witness Scattering QG.Spectral Fields
open private reached_wait_tail_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private closing_apply_graphControl from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered

variable {c : Constants} {x : Realized c}

private theorem soft_cut_tail {d p : ℝ} (hd : 0 ≤ d) (hp : 0 ≤ p)
    {v z : x.H.E} (hz : Graph (x.F.energy.power p) v z)
    (P : Unitary x.H x.H) (hP : P (x.F.energy.P (Iic d) v) = x.F.energy.P (Iic d) v) :
    ‖P v - v‖ ≤ 2 * (1+d)^(-p) * ‖z‖ := by
  let E := x.F.energy
  have hE := (freeOrbit x.F c.quantum).positive
  obtain ⟨y,hy,hyN⟩ := reached_wait_tail_power E hE (q := 0) hd hp
    (v := v) (z := z) (by simpa using hz)
  rw [← (powerZero _ _ _).mp hy] at hyN
  have hSplit := response_projection_complement (x := x) (Iic d) measurableSet_Iic v
  rw [compl_Iic] at hSplit
  let v₁ := E.P (Ioi d) v
  calc
    _ = ‖P v₁ - v₁‖ := by
      conv_lhs => rw [← hSplit, map_add, hP, add_sub_add_left_eq_sub]
    _ ≤ ‖P v₁‖ + ‖v₁‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [P.norm_map,← two_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left hyN (by norm_num)

/-- Rapid removal at any prescribed order. The energy cutoff is shared,
but the same estimate applies independently on the two different inputs. -/
theorem soft_fixes_rapid (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (P Q : Unitary x.H x.H) {r : ℝ} (hr : 0 < r)
    (hP : ∀ v, QG.Scalar.Integration.SquareCap x r v → P v = v)
    (hQ : ∀ {a : ℝ}, 1 ≤ a → ∀ v : x.H.E,
      (∀ n, ∀ᵐ k ∂volume, S.wave n v k ≠ 0 →
        (freeTotal c.hbar k).1 ≤ c.mass*a ∧ ∀ i, frequency c (k i) < (a^4)⁻¹) → Q v = v)
    (j : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {v z : x.H.E}, RareReturnLegCap x (L^(-(1/16 : ℝ))) v →
      Graph (x.F.energy.power (256*j)) v z →
        ‖P v - v‖ ≤ 2*L^(-(j:ℝ))*‖z‖ ∧ ‖Q v - v‖ ≤ 2*L^(-(j:ℝ))*‖z‖ := by
  have hM : 0 < c.mass := reached_prefix_mass_pos
  filter_upwards [eventually_ge_atTop (1:ℝ), soft_fixes S hF P Q hr hP hQ,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/256)).const_mul_atTop hM).eventually_ge_atTop 1]
    with L hL hFix hGrow
  intro v z hv hz
  let d := c.mass * L^(1/128:ℝ)
  have hL₀ := zero_lt_one.trans_le hL
  have hd : 0 < d := by unfold d; positivity
  have hCap : boundedEnergy x d (x.F.energy.P (Iic d) v) :=
    DFunLike.congr_fun (wickVertexDyadic_windowAbsorb _ (le_refl (a := d))).1 v
  obtain ⟨hp,hq⟩ := hFix _ (hv.projection measurableSet_Iic) hCap
  have hD : L^(1/256:ℝ) ≤ 1+d := by
    have h₁ := mul_le_mul_of_nonneg_right hGrow
      (Real.rpow_nonneg hL₀.le (1/256:ℝ))
    rw [one_mul, mul_assoc, ← Real.rpow_add hL₀,
      show (1/256:ℝ)+1/256 = 1/128 by norm_num] at h₁
    exact h₁.trans (le_add_of_nonneg_left zero_le_one)
  have hPow : (1+d)^(-(256*(j:ℝ))) ≤ L^(-(j:ℝ)) := by
    calc
      _ ≤ (L^(1/256:ℝ))^(-(256*(j:ℝ))) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hD (by simp)
      _ = _ := by rw [← Real.rpow_mul hL₀.le]; congr 1; ring
  have hN : 2 * (1+d)^(-(256*(j:ℝ))) * ‖z‖ ≤ 2 * L^(-(j:ℝ)) * ‖z‖ := by gcongr
  exact ⟨(soft_cut_tail hd.le (by positivity) hz P hp).trans hN,
    (soft_cut_tail hd.le (by positivity) hz Q hq).trans hN⟩

/-- A common high power prices all three columns before the final
radial comparison, uniformly in the signed physical time. -/
theorem soft_colour_graphs (Z : Unitary x.H x.H)
    (hZ : GraphControl x.F.energy Z) (hInv : GraphControl x.F.energy Z.symm)
    {p : ℝ} (hp : 0 ≤ p) :
    ∃ m : ℕ, ∃ C ≥ (1:ℝ), ∀ {v z : x.H.E}, Graph (x.F.energy.power m) v z →
      x.F.energy.graphBound p v (C*‖z‖) ∧ x.F.energy.graphBound p (Z v) (C*‖z‖) ∧
      ∀ t, x.F.energy.graphBound p (x.F.free t (Z v)) (C*‖z‖) ∧
        x.F.energy.graphBound p (Z.symm (x.F.free t (Z v))) (C*‖z‖) := by
  have hE := (freeOrbit x.F c.quantum).positive
  obtain ⟨q,D,hq,hD,hInv⟩ := hInv p hp
  obtain ⟨r,A,_,hA,hZ⟩ := hZ (max p q) (hp.trans (le_max_left _ _))
  obtain ⟨m,hm⟩ := exists_nat_ge (max p r)
  let C := max 1 (max A (D*A))
  have hC : 1 ≤ C := le_max_left _ _
  have hCA : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCD : D*A ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨m,C,hC,?_⟩
  intro v z hv
  obtain ⟨u,hu,huN⟩ := powerMono hE ((le_max_left _ _).trans hm) hv
  obtain ⟨w,hw,hwN⟩ := powerMono hE ((le_max_right _ _).trans hm) hv
  obtain ⟨a,ha,haN⟩ := closing_apply_graphControl hZ hw
  obtain ⟨b,hb,hbN⟩ := powerMono hE (le_max_left _ _) ha
  obtain ⟨d,hd,hdN⟩ := powerMono hE (le_max_right _ _) ha
  have hBound : ‖a‖ ≤ A*‖z‖ := haN.trans (by gcongr)
  have hB : ‖b‖ ≤ C*‖z‖ := hbN.trans (hBound.trans (by gcongr))
  refine ⟨⟨u,hu,huN.trans (le_mul_of_one_le_left (norm_nonneg _) hC)⟩,⟨b,hb,hB⟩,fun t => ?_⟩
  obtain ⟨hb',hbN'⟩ := response_free_energyGraph _ t hb
  obtain ⟨hd',hdN'⟩ := response_free_energyGraph _ t hd
  obtain ⟨y,hy,hyN⟩ := closing_apply_graphControl hInv hd'
  refine ⟨⟨_,hb',hbN'.le.trans hB⟩,y,hy,hyN.trans ?_⟩
  rw [hdN']
  calc
    _ ≤ D * (A*‖z‖) := mul_le_mul_of_nonneg_left (hdN.trans hBound) hD.le
    _ ≤ _ := by rw [← mul_assoc]; gcongr

end QG.Scalar.Dynamics.Radiation
