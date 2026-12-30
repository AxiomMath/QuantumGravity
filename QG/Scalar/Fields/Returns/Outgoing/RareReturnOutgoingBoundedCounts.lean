import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDyadic
import QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
import QG.Scalar.Scattering.Gram
import QG.Spectral.Interpolate

/-! The bounded-count assembly for the actual outgoing comparison. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_projection_supported response_projection_contract response_projection_three
  from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private outgoing_graph_add from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingDyadic
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

variable {c : Constants} {x : Realized c}

/-- The actual reached word in the canonical comoving coordinates, with
the common scalar phase removed. -/
def rareReturnOutgoingActual (w : Field x) (d : History) (L b γ : ℕ → ℝ) (n : ℕ) : Op x.H :=
  cis (-γ n) • comoving x (L n) (unitaryOp (exitRun w d (L n) (b n)))

/-- The canonical comparison uses the very same count and signed free date. -/
def rareReturnOutgoingOrdinary (x : Realized c) (d : History) (r : Amp) (L b : ℕ → ℝ)
    (n : ℕ) : Op x.H :=
  unitaryOp (x.F.D (countScale L b n • r)) * x.F.free (duration d)

/-- Exact spectral support of one retained dyad in the shifted incident
energy. The final band is truncated at the physical upper cutoff. -/
def rareReturnOutgoingBand (E : Spectrum x.H) (v : x.H.E) (R cap : ℝ) : Prop :=
  ∀ᵐ e ∂E.law v, R ≤ 1+e ∧ 1+e ≤ 2*R ∧ 1+e ≤ cap

private theorem outgoing_actual_norm (w : Field x) (d : History) (L b γ : ℕ → ℝ)
    (n : ℕ) (v : x.H.E) : ‖rareReturnOutgoingActual w d L b γ n v‖ = ‖v‖ := by
  have hPhase : ‖cis (-γ n)‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  simp [rareReturnOutgoingActual, comoving, pullOp, unitaryOp, norm_smul, hPhase]

private theorem outgoing_ordinary_norm (x : Realized c) (d : History) (r : Amp) (L b : ℕ → ℝ)
    (n : ℕ) (v : x.H.E) : ‖rareReturnOutgoingOrdinary x d r L b n v‖ = ‖v‖ := by
  simpa [rareReturnOutgoingOrdinary,unitaryOp] using
    QG.Scalar.Scattering.free_norm (x := x) (duration d) v

/-- The physical estimates of `output-band`, the uniform low-ball bound,
and the shifted high-tail estimate with loss `m/4`. -/
structure RareReturnOutgoingPrices (E : Spectrum x.H) (U : ℕ → Op x.H)
    (L b : ℕ → ℝ) (m : ℝ) where
  C₀ : ℝ
  C₁ : ℝ
  G : ℕ → ℝ
  C₁_nonneg : 0 ≤ C₁
  G_subpower : subpower atTop L G 0
  low : ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(1/100 : ℝ) → ∀ v,
      rareReturnOutgoingBand E v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
      E.graphBound m (U n v) (C₀*((2 : ℝ)^j)^m*‖v‖)
  band : ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(9/10 : ℝ) → ∀ v,
      rareReturnOutgoingBand E v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) →
      E.graphBound m (U n v) (|G n| * ((2 : ℝ)^j)^m*‖v‖)
  tail : ∀ᶠ n in atTop, ∀ v z : x.H.E,
      (∀ᵐ e ∂E.law v, (L n)^(9/10 : ℝ) < 1+e) → Graph (E.power (5*m/3)) v z →
      E.graphBound m (U n v)
        (C₁*(L n)^(m+m/4)*(((1+countScale L b n)*(L n)^(-(9/10) : ℝ)
          +(L n)^(-(1:ℝ)))^(5*m/3))*‖z‖)

set_option maxHeartbeats 1100000 in
/-- Assemble the dyadic and high-tail estimates with a uniform
full-operator bound at the incident order `5*m/3`. -/
theorem rareReturn_outgoing_actual_bound (E : Spectrum x.H) (hE : E.nonnegative)
    (U : ℕ → Op x.H) (L b : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    {m : ℝ} (hm : 0 < m) (h : RareReturnOutgoingPrices E U L b m) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ v z : x.H.E, Graph (E.power (5*m/3)) v z →
      E.graphBound m (U n v) (C*‖z‖) := by
  obtain ⟨C₀,C₁,G,hC₁,hG,hLow,hBand,hTail⟩ := h
  obtain ⟨B,hB⟩ := hb
  let K := max B 0 + 2
  let C := max 1 C₀
  let g := C*(1+(1-(2 : ℝ)^(4*m/3-5*m/3))⁻¹)
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hg : 0 ≤ g := by
    have hR : (2 : ℝ)^(4*m/3-5*m/3) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    dsimp only [g]
    exact mul_nonneg hC (by positivity [sub_pos.mpr hR])
  refine ⟨g+C₁*K^(5*m/3),by positivity,?_⟩
  filter_upwards [hL.eventually (eventually_ge_atTop 1),hLow,hBand,hTail,
    hG (m/300) (by positivity)] with n hn hLow hBand hTail hG
  intro v z hz
  let cap := (L n)^(9/10 : ℝ)
  let T := E.P (Ioi (cap-1))
  have hPos : 0 < L n := zero_lt_one.trans_le hn
  have hcap : 1 ≤ cap := Real.one_le_rpow hn (by norm_num)
  have hcount : 0 ≤ countScale L b n := mul_nonneg hPos.le (sq_nonneg _)
  have hWeight (j : ℕ) (hj : (2 : ℝ)^j ≤ cap) (y : x.H.E)
      (hy : rareReturnOutgoingBand E y ((2 : ℝ)^j) cap) :
      E.graphBound m (U n y) (C*((2 : ℝ)^j)^(4*m/3)*‖y‖) := by
    let R := (2 : ℝ)^j
    have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
    have hR₀ : 0 < R := zero_lt_one.trans_le hR
    have hEq : R^(4*m/3) = R^m*R^(m/3) := by
      rw [← Real.rpow_add hR₀]
      congr 1
      ring
    by_cases hl : R ≤ (L n)^(1/100 : ℝ)
    · obtain ⟨q,hq,hqN⟩ := hLow j hl y hy
      refine ⟨q,hq,hqN.trans ?_⟩
      change C₀*R^m*‖y‖ ≤ C*R^(4*m/3)*‖y‖
      rw [hEq,← mul_assoc C]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        C₀*R^m ≤ C*R^m := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ (C*R^m)*R^(m/3) := le_mul_of_one_le_right (by positivity)
          (Real.one_le_rpow hR (by positivity))
    · obtain ⟨q,hq,hqN⟩ := hBand j hj y hy
      refine ⟨q,hq,hqN.trans ?_⟩
      have hSub : |G n| ≤ R^(m/3) := by
        rw [zero_add] at hG
        apply hG.trans
        rw [show m/300 = (1/100)*(m/3) by ring, Real.rpow_mul hPos.le]
        exact Real.rpow_le_rpow (by positivity) (le_of_not_ge hl) (by positivity)
      change |G n| * R^m*‖y‖ ≤ C*R^(4*m/3)*‖y‖
      rw [hEq]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        |G n| * R^m ≤ R^(m/3)*R^m := mul_le_mul_of_nonneg_right hSub (by positivity)
        _ = R^m*R^(m/3) := mul_comm _ _
        _ ≤ C*(R^m*R^(m/3)) := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  have hLowCap : E.graphBound m (U n (E.P (Iic (cap-1)) v)) (g*‖z‖) :=
    rareReturn_outgoing_dyadic_cap E hE (U n) (by positivity : 0 ≤ 5*m/3)
      (by linarith : 4*m/3 < 5*m/3) hcap hC hWeight hz
  have hTS : ∀ᵐ e ∂E.law (T v), cap < 1+e := by
    filter_upwards [response_projection_supported E (measurableSet_Ioi (a := cap-1)) v] with e he
    have he' : cap-1 < e := he
    linarith
  obtain ⟨y,hy,hyN⟩ := hTail (T v) (T z) hTS
    (projectionGraph (S := E) (measurableSet_Ioi (a := cap-1)) (powerMeas _) hz)
  have hS : (1+countScale L b n)*(L n)^(-(9/10) : ℝ)+(L n)^(-(1:ℝ)) ≤
      K*(L n)^(-(9/10) : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_right
      (add_le_add_right ((hB n).trans (le_max_left B 0)) 1)
      (Real.rpow_nonneg hPos.le (-(9/10)))
    have h₂ := Real.rpow_le_rpow_of_exponent_le hn
      (by norm_num : -(1:ℝ) ≤ -(9/10))
    exact (add_le_add h₁ h₂).trans_eq (by dsimp only [K]; ring)
  have hTailPrice : C₁*(L n)^(m+m/4)*(((1+countScale L b n)*(L n)^(-(9/10) : ℝ)
        +(L n)^(-(1:ℝ)))^(5*m/3)) ≤ C₁*K^(5*m/3) := by
    calc
      _ ≤ C₁*(L n)^(m+m/4)*(K*(L n)^(-(9/10) : ℝ))^(5*m/3) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hS (by positivity)) (by positivity)
      _ = C₁*K^(5*m/3)*(L n)^(-m/4) := by
        rw [Real.mul_rpow (by dsimp [K]; positivity) (by positivity),
          ← Real.rpow_mul hPos.le,
          show (-(9/10) : ℝ)*(5*m/3) = -(3*m/2) by ring]
        calc
          _ = C₁*K^(5*m/3)*((L n)^(m+m/4)*(L n)^(-(3*m/2))) := by ring
          _ = _ := by rw [← Real.rpow_add hPos,show m+m/4+(-(3*m/2)) = -m/4 by ring]
      _ ≤ C₁*K^(5*m/3) := mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith))
  have hHigh : E.graphBound m (U n (T v)) (C₁*K^(5*m/3)*‖z‖) :=
    ⟨y,hy,hyN.trans (mul_le_mul hTailPrice (response_projection_contract E measurableSet_Ioi z)
      (norm_nonneg _) (by positivity))⟩
  have hSum := outgoing_graph_add E hLowCap hHigh
  have hSplit : E.P (Iic (cap-1)) v + T v = v := by
    have h := response_projection_three E (R := cap-1) (L := cap-1) le_rfl v
    simpa only [Ioc_self,(lawZero E MeasurableSet.empty v).mp measure_empty,add_zero,T] using h
  rw [← map_add,hSplit,← add_mul] at hSum
  exact hSum

private theorem outgoing_graph_of_norm (E : Spectrum x.H) (hE : E.nonnegative)
    {v : ℕ → x.H.E} {m C : ℝ} (hm : 0 ≤ m) (hNorm : Tendsto v atTop (𝓝 0))
    (hBound : ∀ᶠ n in atTop, E.graphBound (m+1) (v n) C) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, E.graphBound m (v n) ε := by
  classical
  intro ε hε
  let Yn (n : ℕ) : x.H.E := if h : v n ∈ (E.power m).domain then (E.power m) ⟨v n,h⟩ else 0
  have hUp : m < m+1 := by linarith
  have hGraph : ∀ᶠ n in atTop, Graph (E.power m) (v n) (Yn n) := by
    filter_upwards [hBound] with n hn
    obtain ⟨z,hz,_⟩ := hn
    have hd := powerDomainAnti hE hUp.le hz.choose
    exact ⟨hd,by simp only [Yn,hd,dite_true]⟩
  have hy : Graph (E.power m) (0 : x.H.E) 0 := graphMem.mpr (E.power m).graph.zero_mem
  have hY := fixedPowerLimit hE hm hUp hNorm hBound hGraph hy
  filter_upwards [hGraph,Metric.tendsto_nhds.mp hY ε hε] with n hn hεn
  exact ⟨_,hn,by simpa only [dist_zero_right] using hεn.le⟩

private theorem outgoing_graph_sub (E : Spectrum x.H) {m C D : ℝ} {u v : x.H.E}
    (hu : E.graphBound m u C) (hv : E.graphBound m v D) : E.graphBound m (u-v) (C+D) := by
  obtain ⟨u',hu,huN⟩ := hu
  obtain ⟨v',hv,hvN⟩ := hv
  exact ⟨u'-v',graphSub hu hv,(norm_sub_le _ _).trans (add_le_add huN hvN)⟩

/-- Integer ordinary-displacement bounds give a uniform comparison on
every real shifted energy graph, at the same input order. The free wait
and displacement in this result are the literal canonical ones. -/
theorem rareReturn_outgoing_ordinary_bound (d : History) (r : Amp) (L b : ℕ → ℝ)
    (hInteger : ∀ k : ℕ, ∃ C ≥ (1 : ℝ), ∀ᶠ n in atTop, ∀ v z : x.H.E,
      Graph (x.F.energy.power k) v z → x.F.energy.graphBound k
        (rareReturnOutgoingOrdinary x d r L b n v) (C*‖z‖)) :
    ∀ m ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ v z : x.H.E,
      Graph (x.F.energy.power m) v z → x.F.energy.graphBound m
        (rareReturnOutgoingOrdinary x d r L b n v) (C*‖z‖) := by
  intro m hm
  obtain ⟨k,hk⟩ := exists_nat_ge m
  let N := k+1
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hmN : m ≤ (N : ℝ) := hk.trans (Nat.cast_le.mpr (Nat.le_succ _))
  let θ := m/(N : ℝ)
  have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hm hN.le,(div_le_one hN).mpr hmN⟩
  have he : (N : ℝ)*θ = m := by dsimp only [θ]; field_simp
  obtain ⟨C,hC,hInteger⟩ := hInteger N
  refine ⟨C,zero_le_one.trans hC,hInteger.mono fun n hn v z hz => ?_⟩
  let E := x.F.energy
  let U := rareReturnOutgoingOrdinary x d r L b n
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  have hU : ‖U‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hC)
    intro v
    rw [show ‖U v‖ = ‖v‖ from outgoing_ordinary_norm x d r L b n v]
    exact le_mul_of_one_le_left (norm_nonneg _) hC
  have hz' : Graph (E.power ((N : ℝ)*θ)) v z := he.symm ▸ hz
  simpa only [he] using powerGraphBoundInterpolate E E hE hE hN.le hN.le U
    (zero_le_one.trans hC) hU hn θ hθ v z hz'

set_option maxHeartbeats 1200000 in
/-- Bounded-count outgoing convergence from the physical graph estimates
and the finite-energy norm comparison. The phase is fixed before any
output order and is used on all incident vectors. -/
theorem rareReturn_outgoing_of_actual_bounds (w : Field x) (d : History) (r : Amp)
    (L b γ : ℕ → ℝ)
    (hActual : ∀ m > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ v z : x.H.E,
      Graph (x.F.energy.power (5*m/3)) v z → x.F.energy.graphBound m
        (rareReturnOutgoingActual w d L b γ n v) (C*‖z‖))
    (hInteger : ∀ k : ℕ, ∃ C ≥ (1 : ℝ), ∀ᶠ n in atTop, ∀ v z : x.H.E,
      Graph (x.F.energy.power k) v z → x.F.energy.graphBound k
        (rareReturnOutgoingOrdinary x d r L b n v) (C*‖z‖))
    (hFiniteNorm : ∀ D : ℝ, ∀ v : x.H.E, x.F.energy.P (Iic D) v = v →
      Tendsto (fun n => rareReturnOutgoingActual w d L b γ n v -
        rareReturnOutgoingOrdinary x d r L b n v) atTop (𝓝 0)) :
    ∀ m ≥ (0 : ℝ), ∀ v ∈ (x.F.energy.power (5*m/3)).domain, Outgoing w d r L b γ m v := by
  intro m hm v hv
  let E := x.F.energy
  let A (n : ℕ) := rareReturnOutgoingActual w d L b γ n
  let B (n : ℕ) := rareReturnOutgoingOrdinary x d r L b n
  let U (n : ℕ) := A n - B n
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  have hOrd := rareReturn_outgoing_ordinary_bound (x := x) d r L b hInteger
  have hDifference (q : ℝ) (hq : 0 < q) : ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop,
      ∀ v z : x.H.E, Graph (E.power (5*q/3)) v z → E.graphBound q (U n v) (C*‖z‖) := by
    obtain ⟨C,hC,hA⟩ := hActual q hq
    obtain ⟨D,hD,hB⟩ := hOrd q hq.le
    refine ⟨C+D,add_nonneg hC hD,?_⟩
    filter_upwards [hA,hB] with n hA hB
    intro v z hz
    obtain ⟨z',hz',hzN⟩ := powerMono hE (by linarith : q ≤ 5*q/3) hz
    obtain ⟨y,hy,hyN⟩ := outgoing_graph_sub E (hA v z hz) (hB v z' hz')
    exact ⟨y,hy,hyN.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hzN hD) _).trans_eq
      (by ring))⟩
  have hFinite (D : ℝ) (u : x.H.E) (hu : E.P (Iic D) u = u) :
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, E.graphBound m (U n u) ε := by
    obtain ⟨C,_,hD⟩ := hDifference (m+1) (by positivity)
    have hSupport : ∀ᵐ e ∂E.law u, e ≤ max D 0 := by
      have hs := response_projection_supported E (measurableSet_Iic (a := D)) u
      rw [hu] at hs
      exact hs.mono fun _ he => (mem_Iic.mp he).trans (le_max_left _ _)
    obtain ⟨z,hz,_⟩ := positivePower_of_upper_support E hE
      (by positivity : 0 ≤ 5*(m+1)/3) (le_max_right D 0) hSupport
    exact outgoing_graph_of_norm E hE hm (hFiniteNorm D u hu) (hD.mono fun _ h => h u z hz)
  have hAll : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, E.graphBound m (U n v) ε := by
    obtain ⟨z,hz⟩ := graphExists.mp hv
    by_cases hZero : m = 0
    · subst m
      apply rareReturn_outgoing_graph_density E U (C := 2) (by norm_num) ?_ hFinite hz
      refine Eventually.of_forall fun n u y hy => ?_
      norm_num only [mul_zero,zero_div] at hy
      have he := (powerZero E u y).mp hy
      refine ⟨U n u,(powerZero E _ _).mpr rfl,?_⟩
      change ‖A n u-B n u‖ ≤ 2*‖y‖
      rw [← he]
      exact (norm_sub_le _ _).trans_eq (by rw [outgoing_actual_norm,outgoing_ordinary_norm,two_mul])
    · obtain ⟨C,hC,hD⟩ := hDifference m (lt_of_le_of_ne hm (Ne.symm hZero))
      exact rareReturn_outgoing_graph_density E U hC hD hFinite hz
  exact hAll

/-- The canonical bounded-count outgoing assertion on every incident vector
of order `5*m/3`, given the reached estimates for a single physical phase. -/
theorem rareReturn_outgoing_bounded_counts (w : Field x) (d : History) (r : Amp)
    (L b γ : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b)
    (hPrices : ∀ m > (0 : ℝ), Nonempty
      (RareReturnOutgoingPrices x.F.energy (rareReturnOutgoingActual w d L b γ) L b m))
    (hInteger : ∀ k : ℕ, ∃ C ≥ (1 : ℝ), ∀ᶠ n in atTop, ∀ v z : x.H.E,
      Graph (x.F.energy.power k) v z → x.F.energy.graphBound k
        (rareReturnOutgoingOrdinary x d r L b n v) (C*‖z‖))
    (hFiniteNorm : ∀ D : ℝ, ∀ v : x.H.E, x.F.energy.P (Iic D) v = v →
      Tendsto (fun n => rareReturnOutgoingActual w d L b γ n v -
        rareReturnOutgoingOrdinary x d r L b n v) atTop (𝓝 0)) :
    ∀ m ≥ (0 : ℝ), ∀ v ∈ (x.F.energy.power (5*m/3)).domain, Outgoing w d r L b γ m v := by
  apply rareReturn_outgoing_of_actual_bounds w d r L b γ _ hInteger hFiniteNorm
  intro m hm
  obtain ⟨h⟩ := hPrices m hm
  exact rareReturn_outgoing_actual_bound x.F.energy (freeOrbit x.F c.quantum).positive
    _ L b hL hb hm h

end QG.Scalar.Fields
