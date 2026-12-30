import QG.Scalar.Scattering.Clustering.ClusterPropagation
import QG.Scalar.Scattering.LowerClock.FittedJointPowersTail
import QG.Scalar.Fields.Operators.MarkedNumberSaving

/-! Sum the small-energy estimate and the occupation smoothing estimate
at an occupation-dependent dividing energy. This gives the joint graph
on the marked input without commuting the flow with a joint power. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition Fields QG.Spectral
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private projection_Ioi_sub from QG.Scalar.Scattering.LowerClock.FittedJointPowersTail
open private propSlice propSlice_hasSum propSlice_idem from QG.Scalar.Scattering.Clustering.ClusterPropagation

variable {c : Constants} {x : Realized c}

/-- Small energy on one occupation. The size of the energy interval
in this estimate is uniform in occupation. -/
def LowerEnergyBound (x : Realized c) (Z : Op x.H) (q : ℝ) : Prop :=
  ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {h}, h ∈ Ioc 0 η → ∀ n : ℕ, ∀ {u : x.H.E},
    boundedEnergy x h u → x.F.number.P {(n : ℝ)} u = u →
      ‖Z u‖ ≤ C * ((n : ℝ)+1) * h^q * ‖u‖

/-- Arbitrary decay in the input occupation, with the operator and
the installed energy interval held fixed. -/
def LowerCountDecay (x : Realized c) (Z : Op x.H) : Prop :=
  ∀ r : ℕ, ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) {u : x.H.E}, x.F.number.P {(n : ℝ)} u = u →
    ‖Z u‖ ≤ C / ((n : ℝ)+1)^r * ‖u‖

private theorem lowerGain_marked_tail (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {p : ℝ} (hp : 0 < p) {j : ℕ} {v z : x.H.E}
    (hz : Graph (((markedEnergyOccupation c.hbar).spectral S).mult
      (fun q => ((q.1^p/(1+q.2)^j : ℝ) : ℂ))) v z)
    (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ‖propSlice x n v - x.F.energy.P (Iic a) (propSlice x n v)‖ ≤
      ((n : ℝ)+1)^j / a^p * ‖z‖ := by
  let E := (markedEnergyOccupation c.hbar).spectral S
  let I := Ioi a ×ˢ ({(n : ℝ)} : Set ℝ)
  let f (q : ℝ × ℝ) : ℂ := ((q.1^p/(1+q.2)^j : ℝ) : ℂ)
  let L := ((n : ℝ)+1)^j / a^p
  have hI : MeasurableSet I := measurableSet_Ioi.prod (measurableSet_singleton _)
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hdom : ∀ᵐ q ∂E.law v, ‖ind I q‖ ≤ L * ‖f q‖ := .of_forall fun q => by
    by_cases hq : q ∈ I
    · have he : a < q.1 := hq.1
      have hn : q.2 = (n : ℝ) := hq.2
      have hq₀ := ha.trans he
      rw [ind, indicator_of_mem hq, Pi.one_apply, norm_one]
      simp only [f, hn, add_comm (1 : ℝ) (n : ℝ), Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ q.1^p/((n : ℝ)+1)^j by positivity)]
      calc
        1 ≤ q.1^p/a^p := (one_le_div (by positivity)).mpr (Real.rpow_le_rpow ha.le he.le hp.le)
        _ = L * (q.1^p/((n : ℝ)+1)^j) := by dsimp [L]; field_simp
    · rw [ind, indicator_of_notMem hq, norm_zero]
      exact mul_nonneg hL (norm_nonneg _)
  obtain ⟨u, hu, hnorm⟩ := graphOfDomination (indBB hI).1 hf hz hL hdom
  have hP := graphBounded E (indBB hI) v
  rw [boundedInd E hI] at hP
  have he : E.P I v = x.F.energy.P (Ioi a) (propSlice x n v) := by
    apply S.ext
    intro m
    have h₁ := x.F.particles _ (measurable_fst (t := Ioi a) measurableSet_Ioi) m (propSlice x n v)
    rw [← x.F.totalEnergy _ measurableSet_Ioi] at h₁
    have h₂ := x.F.count {(n : ℝ)} (measurableSet_singleton _) m v
    have hw (r : ℕ) (w : x.H.E) : x.F.wave r w = S.wave r w := by rw [hF]; rfl
    simp only [hw] at h₁ h₂
    filter_upwards [(markedEnergyOccupation c.hbar).spectral_event S I hI m v, h₁, h₂]
      with k hk hk₁ hk₂
    refine hk.trans (Eq.trans ?_ hk₁.symm)
    change S.wave m (propSlice x n v) k = _ at hk₂
    rw [hk₂]
    by_cases ha : a < (freeTotal c.hbar k).1 <;>
      simp [I, markedEnergyOccupation, ha]
  rw [he, projection_Ioi_sub] at hP
  rw [← graphUnique hu hP]
  exact hnorm

private theorem lowerGain_halving {q d r A M : ℝ} (hq : 0 < q) (hd : 0 < d) (hr : 0 < r)
    (hM : 0 ≤ M) (f : ℝ → ℝ) (hf : ∀ t ∈ Ioc 0 r, f t ≤ A*t^q)
    (hstep : ∀ t ∈ Ioc 0 r, f t ≤ f (t/2) + M*t^d) :
    f r ≤ M / (1-(1/2 : ℝ)^d) * r^d := by
  let C := M / (1-(1/2 : ℝ)^d)
  have he : 0 < 1-(1/2 : ℝ)^d := sub_pos.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) hd)
  have hC : 0 ≤ C := div_nonneg hM he.le
  have hrec (t : ℝ) (ht : t ∈ Ioc 0 r) :
      f t - C*t^d ≤ f (t/2) - C*(t/2)^d := by
    have hC' : C * (1-(1/2 : ℝ)^d) = M := div_mul_cancel₀ _ he.ne'
    have hp : C * (t/2)^d + M*t^d = C*t^d := by
      rw [show t/2 = t*(1/2) by ring, Real.mul_rpow ht.1.le (by norm_num), ← hC']
      ring
    linarith [hstep t ht]
  let a (n : ℕ) := r * (1/2 : ℝ)^n
  have ha (n : ℕ) : a n ∈ Ioc 0 r :=
    ⟨by dsimp [a]; positivity, mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have hle (n : ℕ) : f r - C*r^d ≤ f (a n) - C*(a n)^d := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      rw [show a (n+1) = a n/2 by dsimp only [a]; rw [pow_succ]; ring]
      exact ih.trans (hrec _ (ha n))
  have hlim : Tendsto a atTop (𝓝 0) := by
    simpa only [a, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul r
  have hlim' : Tendsto (fun n => A*(a n)^q) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.zero_rpow hq.ne', mul_zero] using
      (((Real.continuousAt_rpow_const 0 q (.inr hq.le)).tendsto.comp hlim).const_mul A)
  apply sub_nonpos.mp
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim' fun n =>
    (hle n).trans ((sub_le_self _ (mul_nonneg hC (Real.rpow_nonneg (ha n).1.le _))).trans
      (hf _ (ha n)))

variable {Z : Op x.H} {q p : ℝ}

private theorem lowerGain_low {h C : ℝ} (hC : 0 ≤ C) (hh : 0 < h)
    (hp : 0 < p) (hpq : p < q)
    (hZ : ∀ {b}, b ∈ Ioc 0 h → ∀ n : ℕ, ∀ {u : x.H.E},
      boundedEnergy x b u → propSlice x n u = u →
        ‖Z u‖ ≤ C * ((n : ℝ)+1) * b^q * ‖u‖)
    {u : x.H.E} (n j : ℕ) (hn : propSlice x n u = u) {K : ℝ} (hK : 0 ≤ K)
    (htail : ∀ a > (0 : ℝ), ‖u - x.F.energy.P (Iic a) u‖ ≤ ((n : ℝ)+1)^j / a^p * K) :
    ‖Z (x.F.energy.P (Iic h) u)‖ ≤
      (C * 2^p * ((n : ℝ)+1)^(j+1) * K) / (1-(1/2 : ℝ)^(q-p)) * h^(q-p) := by
  let P (t : ℝ) := x.F.energy.P (Iic t)
  let M := C * 2^p * ((n : ℝ)+1)^(j+1) * K
  have hP {t : ℝ} (v : x.H.E) : boundedEnergy x t (P t v) := by
    change (x.F.energy.P (Iic t) * x.F.energy.P (Iic t)) v = _
    rw [← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hN (t : ℝ) : propSlice x n (P t u) = P t u := by
    have h := DFunLike.congr_fun
      (energy_number_commute x (measurableSet_Iic (a:=t)) (measurableSet_singleton (n:ℝ))).eq u
    change P t (propSlice x n u) = _ at h
    rw [hn] at h
    exact h.symm
  have hcontract (t : ℝ) (v : x.H.E) : ‖P t v‖ ≤ ‖v‖ :=
    (fromSpectral x.F.energy).toEvents.contract measurableSet_Iic v
  apply lowerGain_halving (hp.trans hpq) (sub_pos.mpr hpq) hh
    (A := C * ((n : ℝ)+1) * ‖u‖) (by dsimp [M]; positivity : 0 ≤ M)
    (fun t => ‖Z (P t u)‖)
  · intro t ht
    refine (hZ ht n (hP u) (hN t)).trans ?_
    exact (mul_le_mul_of_nonneg_left (hcontract _ _) (by positivity [ht.1])).trans_eq (by ring)
  intro t ht
  have h₂ : 0 < t := ht.1
  let v := u - P (t/2) u
  have hcut : P t v = P t u - P (t/2) u := by
    rw [show P t v = P t u - (x.F.energy.P (Iic t) * x.F.energy.P (Iic (t/2))) u
      from map_sub _ _ _, ← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iic,
      inter_eq_right.mpr (Iic_subset_Iic.mpr (half_le_self h₂.le))]
  have hnv : propSlice x n (P t v) = P t v := by rw [hcut, map_sub, hN, hN]
  have hstep := hZ ht n (hP v) hnv
  calc
    _ ≤ ‖Z (P (t/2) u)‖ + ‖Z (P t v)‖ := by
      rw [hcut, map_sub, add_comm]
      exact norm_le_norm_sub_add _ _
    _ ≤ ‖Z (P (t/2) u)‖ + C * ((n : ℝ)+1) * t^q * (((n : ℝ)+1)^j / (t/2)^p * K) :=
      add_le_add le_rfl (hstep.trans (mul_le_mul_of_nonneg_left
        ((hcontract t v).trans (htail _ (half_pos h₂))) (by positivity)))
    _ = _ := by
      rw [Real.div_rpow h₂.le (by norm_num), Real.rpow_sub h₂]
      dsimp only [M]
      rw [pow_succ]
      field_simp

private theorem lowerGain_prices {η : ℝ} (hη : 0 < η) (hpq : p < q)
    (j : ℕ) :
    ∃ r : ℕ, ∀ n : ℕ, ∃ a ∈ Ioc 0 η,
      ((n : ℝ)+1)^(j+1) * a^(q-p) = η^(q-p) / ((n : ℝ)+1)^2 ∧
      1 / ((n : ℝ)+1)^r * (((n : ℝ)+1)^j / a^p) ≤ 1 / η^p / ((n : ℝ)+1)^2 := by
  let s := ((j : ℝ)+3)/(q-p)
  have hs : 0 < s := div_pos (by positivity) (sub_pos.mpr hpq)
  obtain ⟨r, hr⟩ := exists_nat_gt ((j : ℝ)+s*p+2)
  refine ⟨r, fun n => ?_⟩
  let N := (n : ℝ)+1
  have hn : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hn₀ := zero_lt_one.trans_le hn
  refine ⟨η/N^s, ⟨by positivity, div_le_self hη.le
    (Real.one_le_rpow hn hs.le)⟩, ?_, ?_⟩
  · rw [Real.div_rpow hη.le (by positivity), ← Real.rpow_mul hn₀.le,
      show s * (q-p) = (j : ℝ)+3 from div_mul_cancel₀ _ (sub_pos.mpr hpq).ne',
      Real.rpow_add hn₀, Real.rpow_natCast, Real.rpow_ofNat, pow_succ]
    change N^j * N * (η^(q-p)/(N^j * N^3)) = η^(q-p)/N^2
    field_simp
  · have hpow : N^j * (N^s)^p * N^2 ≤ N^r := by
      have ht := Real.rpow_le_rpow_of_exponent_le hn hr.le
      rwa [Real.rpow_add hn₀, Real.rpow_add hn₀, Real.rpow_natCast, Real.rpow_two,
        Real.rpow_mul hn₀.le, Real.rpow_natCast] at ht
    change 1 / N^r * (N^j/(η/N^s)^p) ≤ 1/η^p/N^2
    rw [Real.div_rpow hη.le (by positivity)]
    field_simp
    convert hpow using 1

set_option maxHeartbeats 600000 in
/-- The marked energy and occupation are tested on the same vector.
An arbitrarily small strict surplus in the energy exponent pays every
prescribed inverse occupation power on the input. -/
theorem LowerEnergyBound.marked (hsmall : LowerEnergyBound x Z q)
    (hdecay : LowerCountDecay x Z) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hp : 0 < p) (hpq : p < q) (j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {v z : x.H.E},
      Graph (((markedEnergyOccupation c.hbar).spectral S).mult
        (fun q => ((q.1^p/(1+q.2)^j : ℝ) : ℂ))) v z → ‖Z v‖ ≤ C * ‖z‖ := by
  obtain ⟨η, hη, C, hC, hZ⟩ := hsmall
  obtain ⟨r, hprice⟩ := lowerGain_prices hη hpq j
  obtain ⟨D, hD, hhigh⟩ := hdecay r
  let G := 1-(1/2 : ℝ)^(q-p)
  have hG : 0 < G := sub_pos.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hpq))
  let K := D/η^p + C * 2^p / G * η^(q-p)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let w (n : ℕ) := 1 / ((n : ℝ)+1)^2
  have hw (n) : 0 ≤ w n := by dsimp [w]; positivity
  have hsum : Summable w := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
    simpa only [w, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h
  refine ⟨(∑' n, w n) * K, mul_nonneg (tsum_nonneg hw) hK, ?_⟩
  intro v z hz
  have hpiece (n : ℕ) : ‖Z (propSlice x n v)‖ ≤ w n * K * ‖z‖ := by
    obtain ⟨a, ha, hlow, htop⟩ := hprice n
    let u := propSlice x n v
    let P := x.F.energy.P (Iic a)
    have hn := propSlice_idem n v
    have htail (b : ℝ) (hb : 0 < b) :
        ‖u - x.F.energy.P (Iic b) u‖ ≤ ((n : ℝ)+1)^j / b^p * ‖z‖ :=
      lowerGain_marked_tail S hF hp hz n hb
    have hN : propSlice x n (u-P u) = u-P u := by
      have h := DFunLike.congr_fun
        (energy_number_commute x (measurableSet_Iic (a:=a)) (measurableSet_singleton (n:ℝ))).eq u
      change P (propSlice x n u) = propSlice x n (P u) at h
      change propSlice x n u = u at hn
      rw [map_sub, ← h, hn]
    have hl := lowerGain_low hC ha.1 hp hpq (Z := Z)
      (fun hb => hZ ⟨hb.1, hb.2.trans ha.2⟩) n j hn (norm_nonneg z) htail
    have hh := (hhigh n hN).trans
      (mul_le_mul_of_nonneg_left (htail a ha.1) (by positivity))
    calc
      _ ≤ ‖Z (u-P u)‖ + ‖Z (P u)‖ := by rw [map_sub]; exact norm_le_norm_sub_add _ _
      _ ≤ D * (1 / ((n : ℝ)+1)^r * (((n : ℝ)+1)^j / a^p)) * ‖z‖ +
          C * 2^p / G * (((n : ℝ)+1)^(j+1) * a^(q-p)) * ‖z‖ :=
        (add_le_add hh hl).trans_eq (by dsimp only [G]; ring)
      _ ≤ D * (1 / η^p / ((n : ℝ)+1)^2) * ‖z‖ +
          C * 2^p / G * (η^(q-p) / ((n : ℝ)+1)^2) * ‖z‖ := by
        rw [hlow]
        exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htop hD)
          (norm_nonneg _)) le_rfl
      _ = _ := by dsimp only [w, K]; ring
  have hmaj := (hsum.mul_right K).mul_right ‖z‖
  have hnorm := hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hpiece
  have he := ((propSlice_hasSum v).mapL Z).tsum_eq
  calc
    _ = ‖∑' n, Z (propSlice x n v)‖ := congrArg norm he.symm
    _ ≤ ∑' n, ‖Z (propSlice x n v)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, w n * K * ‖z‖ := hnorm.tsum_le_tsum hpiece hmaj
    _ = _ := by rw [tsum_mul_right, tsum_mul_right]

end QG.Scalar.Scattering
