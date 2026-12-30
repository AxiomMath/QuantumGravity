import QG.Spectral.Powers
import QG.Spectral.Translations
import QG.Spectral.Continuous

/-! The high-energy part of the cut defect from a bounded-window operator estimate. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition QG.Spectral
open private boundedAdd from QG.Spectral.Continuous

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {H : Hilbert}

/-- The inclusive energy cap and its strict complementary tail sum to the
original vector. This identity includes the boundary energy in the cap. -/
theorem idealColourCut_energy_split (E : Spectrum H) (d : ℝ) (v : H.E) :
    E.P (Iic d) v + E.P (Ioi d) v = v := by
  have h : ind (Iic d) + ind (Ioi d) = (1 : ℝ → ℂ) := by
    ext x
    by_cases hx : x ≤ d
    · simp [ind, hx, not_lt_of_ge hx]
    · simp [ind, hx, lt_of_not_ge hx]
  rw [← boundedInd E measurableSet_Iic, ← boundedInd E measurableSet_Ioi,
    ← boundedAdd E (indBB measurableSet_Iic) (indBB measurableSet_Ioi), h, boundedOne]

private theorem idealColourCut_energy_interval (E : Spectrum H) {a b : ℝ} (hab : a ≤ b) (v : H.E) :
    E.P (Iic a) v + E.P (Ioc a b) v = E.P (Iic b) v := by
  have h : ind (Iic a) + ind (Ioc a b) = ind (Iic b) := by
    ext x
    by_cases hx : x ≤ a
    · simp [ind, hx, hx.trans hab, not_lt_of_ge hx]
    · by_cases hx' : x ≤ b
      · have hs : x ∈ Ioc a b := ⟨lt_of_not_ge hx, hx'⟩
        simp [ind, hx, hx', hs]
      · have hs : x ∉ Ioc a b := fun h => hx' h.2
        simp [ind, hx, hx', hs]
  rw [← boundedInd E measurableSet_Iic, ← boundedInd E measurableSet_Ioc,
    ← boundedAdd E (indBB measurableSet_Iic) (indBB measurableSet_Ioc), h,
    boundedInd E measurableSet_Iic]

private theorem idealColourCut_projected_power
    (E : Spectrum H) {s : Set ℝ} (hs : MeasurableSet s)
    {d : ℝ} (hd : 0 ≤ d) (hLower : ∀ e ∈ s, d ≤ e) {m : ℝ} (hm : 0 ≤ m)
    {v z : H.E} (hz : Graph (E.power m) v z) :
    ‖E.P s v‖ ≤ (1+d)^(-m) * ‖z‖ := by
  have hb : 0 < 1+d := by positivity
  obtain ⟨u, hu, hNorm⟩ :=
    graphOfDomination (indBB hs).1 (powerMeas m) hz (Real.rpow_nonneg hb.le (-m)) (by
      apply Eventually.of_forall
      intro e
      by_cases he : e ∈ s
      · have hde := hLower e he
        have he₀ : 0 ≤ 1+e := by linarith
        rw [show ind s e = 1 by simp [ind, he], norm_one, powerSymbol, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg he₀ m), Real.rpow_neg hb.le, inv_mul_eq_div]
        exact (one_le_div (Real.rpow_pos_of_pos hb m)).mpr
          (Real.rpow_le_rpow hb.le (by linarith) hm)
      · rw [show ind s e = 0 by simp [ind, he], norm_zero]
        exact mul_nonneg (Real.rpow_nonneg hb.le _) (norm_nonneg _))
  rw [E.agrees _ (indBB hs), everywhereGraph, boundedInd E hs] at hu
  rwa [hu]

private theorem idealColourCut_energy_tail_aux
    (E : Spectrum H) (Δ : Op H) (q : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hCap : ∀ D : ℝ, 0 ≤ D → ‖Δ.comp (E.P (Iic D))‖ ≤ C*(1+D)^q)
    {D : ℝ} (hD : 0 ≤ D) (p : ℕ) {v z : H.E}
    (hz : Graph (E.power ((q:ℝ)+2+(p : ℝ))) v z) :
    ‖Δ (E.P (Ioi D) v)‖ ≤ (2:ℝ)^(q+1)*C*(1+D)^(-(p:ℝ))*‖z‖ := by
  let a (n : ℕ) : ℝ := (1+D)*(2:ℝ)^n - 1
  let F (n : ℕ) := Δ (E.P (Iic (a n)) v)
  let K := C*(2:ℝ)^q*(1+D)^(-(p:ℝ))*‖z‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hbase (n : ℕ) : 1+a n = (1+D)*(2:ℝ)^n := by dsimp only [a]; ring
  have ha (n : ℕ) : 0 ≤ a n := by
    dsimp only [a]
    exact sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num)))
  have ha₀ : a 0 = D := by simp [a]
  have hstep (n : ℕ) : 1+a (n+1) = 2*(1+a n) := by
    rw [hbase, hbase, pow_succ]
    ring
  have hmono (n : ℕ) : a n ≤ a (n+1) := by linarith [hstep n, ha n]
  have hTerm (n : ℕ) : ‖F (n+1) - F n‖ ≤ K*(1/2:ℝ)^n := by
    let s := Ioc (a n) (a (n+1))
    have hProj := idealColourCut_projected_power E (s := s) measurableSet_Ioc
      (ha n) (fun _ he => (mem_Ioc.mp he).1.le) (by positivity : (0:ℝ) ≤ (q:ℝ)+2+(p:ℝ)) hz
    have hId : F (n+1) - F n = (Δ.comp (E.P (Iic (a (n+1))))) (E.P s v) := by
      have hAbs : E.P (Iic (a (n+1))) (E.P s v) = E.P s v := by
        change (E.P (Iic (a (n+1))) * E.P s) v = _
        have hs : Iic (a (n+1)) ∩ s = s := inter_eq_right.mpr (fun _ he => he.2)
        rw [← E.inter _ s measurableSet_Iic measurableSet_Ioc, hs]
      have hAdd := congrArg Δ (idealColourCut_energy_interval E (hmono n) v)
      rw [map_add] at hAdd
      change Δ (E.P (Iic (a (n+1))) v) - Δ (E.P (Iic (a n)) v) =
        Δ (E.P (Iic (a (n+1))) (E.P s v))
      rw [hAbs, ← hAdd]
      abel
    have hB : 0 < 1+a n := by linarith [ha n]
    have hD₀ : 0 < 1+D := by positivity
    have hPow : 0 < (2:ℝ)^n := by positivity
    have hWeight :
        (1+a (n+1))^q * (1+a n)^(-((q:ℝ)+2+(p:ℝ))) ≤
          (2:ℝ)^q * (1+D)^(-(p:ℝ)) * (1/2:ℝ)^n := by
      calc
        _ = (2:ℝ)^q * (1+a n)^(-(2+(p:ℝ))) := by
          rw [hstep, mul_pow, mul_assoc, show (1+a n)^q = (1+a n)^(q:ℝ)
            from (Real.rpow_natCast _ q).symm, ← Real.rpow_add hB]
          congr 2
          ring
        _ = (2:ℝ)^q * ((1+D)^(-(2+(p:ℝ))) * ((2:ℝ)^n)^(-(2+(p:ℝ)))) := by
          rw [hbase, Real.mul_rpow hD₀.le hPow.le]
        _ ≤ (2:ℝ)^q * ((1+D)^(-(p:ℝ)) * ((2:ℝ)^n)^(-1:ℝ)) := by
          have hOne : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
            (Real.rpow_le_rpow_of_exponent_le hOne (by linarith [Nat.cast_nonneg (α := ℝ) p]))
            (Real.rpow_nonneg hPow.le _) (Real.rpow_nonneg hD₀.le _)
        _ = _ := by rw [Real.rpow_neg_one, ← inv_pow, ← mul_assoc]; norm_num
    calc
      _ ≤ (C*(1+a (n+1))^q) * ‖E.P s v‖ := by
        rw [hId]
        exact (Δ.comp (E.P (Iic (a (n+1))))).le_of_opNorm_le
          (hCap _ (ha _)) (E.P s v)
      _ ≤ (C*(1+a (n+1))^q) * ((1+a n)^(-((q:ℝ)+2+(p:ℝ))) * ‖z‖) :=
        mul_le_mul_of_nonneg_left hProj (by positivity [ha (n+1)])
      _ = C * ((1+a (n+1))^q * (1+a n)^(-((q:ℝ)+2+(p:ℝ)))) * ‖z‖ := by ring
      _ ≤ C * ((2:ℝ)^q * (1+D)^(-(p:ℝ)) * (1/2:ℝ)^n) * ‖z‖ := by gcongr
      _ = K*(1/2:ℝ)^n := by dsimp only [K]; ring
  have hPartial (n : ℕ) : ‖F n - F 0‖ ≤ 2*K*(1-(1/2:ℝ)^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = ‖(F (n+1) - F n) + (F n - F 0)‖ := by congr 1; abel
        _ ≤ ‖F (n+1) - F n‖ + ‖F n - F 0‖ := norm_add_le _ _
        _ ≤ K*(1/2:ℝ)^n + 2*K*(1-(1/2:ℝ)^n) := add_le_add (hTerm n) ih
        _ = _ := by rw [pow_succ]; ring
  have hA : Tendsto a atTop atTop := by
    apply tendsto_atTop.2
    intro x
    have hPow : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    filter_upwards [hPow.eventually_ge_atTop (x+1)] with n hn
    have hLe := le_mul_of_one_le_left (show 0 ≤ (2:ℝ)^n by positivity)
      (show 1 ≤ 1+D by linarith)
    dsimp only [a]
    linarith
  have hConv : Tendsto (fun n => E.P (Iic (a n)) v) atTop (𝓝 v) := by
    have h := boundedTendsto E (l := (atTop : Filter ℕ)) (u := fun n => ind (Iic (a n)))
      (fun _ => indBB measurableSet_Iic) bbOne v (C := 1)
    rw [boundedOne E v] at h
    simp_rw [boundedInd E measurableSet_Iic] at h
    refine h ?_ ?_
    · exact Eventually.of_forall fun n => ae_of_all _ fun e => by
        by_cases he : e ∈ Iic (a n) <;> simp [ind, he]
    · refine ae_of_all _ fun e => tendsto_const_nhds.congr' ?_
      filter_upwards [hA.eventually (eventually_ge_atTop e)] with n hn
      simp [ind, hn]
  have hF : Tendsto F atTop (𝓝 (Δ v)) := (Δ.continuous.tendsto v).comp hConv
  have hLimit : ‖Δ v - F 0‖ ≤ 2*K := by
    apply le_of_tendsto (hF.sub tendsto_const_nhds).norm
    exact Eventually.of_forall fun n => (hPartial n).trans
      (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))
  have hFinish : Δ v - F 0 = Δ (E.P (Ioi D) v) := by
    have hSplit := congrArg Δ (idealColourCut_energy_split E D v)
    rw [map_add] at hSplit
    change Δ v - Δ (E.P (Iic (a 0)) v) = _
    rw [ha₀, ← hSplit]
    abel
  rw [← hFinish]
  refine hLimit.trans_eq ?_
  dsimp only [K]
  rw [pow_succ]
  ring

/-- A polynomial bound on every low-energy compression pays the whole
strict high-energy tail with a loss of 252 input powers. The constant is
uniform in the bounded operator and the location of the energy cut. -/
theorem idealColourCut_energy_tail
    (E : Spectrum H) (Δ : Op H) {C : ℝ} (hC : 0 ≤ C)
    (hCap : ∀ D : ℝ, 0 ≤ D → ‖Δ.comp (E.P (Iic D))‖ ≤ C*(1+D)^250)
    {D : ℝ} (hD : 0 ≤ D) (p : ℕ) {v z : H.E}
    (hz : Graph (E.power (252+(p : ℝ))) v z) :
    ‖Δ (E.P (Ioi D) v)‖ ≤ (2:ℝ)^251*C*(1+D)^(-(p:ℝ))*‖z‖ := by
  have hz' : Graph (E.power ((250:ℝ)+2+(p:ℝ))) v z := by norm_num at *; exact hz
  exact idealColourCut_energy_tail_aux E Δ 250 hC hCap hD p hz'

end QG.Scalar.Dynamics.Radiation
