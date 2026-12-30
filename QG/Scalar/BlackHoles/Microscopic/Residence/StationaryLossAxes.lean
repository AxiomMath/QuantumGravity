import QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceMesh
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryEscape

/-! Retained monopoles and positive floored cavity residuals in both ordinary ranges. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical Topology

namespace QG.Scalar.Microscopic

variable {s : IdleLaw.Setting} {d : Mesh s}

open private spacing_mul_mass from QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceMesh

private theorem nearest_grid_between {a b ω : ℝ} (ha : 0 ≤ a) (hω : 0 < ω)
    (hw : ω ≤ b - a) :
    (Driven.nearest ((a+b)/2/ω) : ℝ) * ω ∈ Icc a b := by
  have hz : 0 ≤ (a+b)/2/ω := div_nonneg (by linarith) hω.le
  obtain ⟨hl, hu⟩ := abs_le.mp (QG.Scalar.Records.nearest ((a+b)/2/ω) hz)
  have hlo := mul_le_mul_of_nonneg_right hl hω.le
  have hhi := mul_le_mul_of_nonneg_right hu hω.le
  rw [sub_mul, div_mul_cancel₀ _ hω.ne'] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private theorem charge_debit_of_mass {m j : ℕ} (hs : 0 < spacing s)
    (h : 10 * IdleLaw.mass s j ≤ IdleLaw.mass s m) : 10 * j ≤ m := by
  have hc : (10 : ℝ) * (j : ℝ) ≤ (m : ℝ) := by
    apply le_of_mul_le_mul_right _ hs
    simpa only [IdleLaw.mass, mul_assoc] using h
  exact_mod_cast hc

/-- The main-band midpoint has an actual nearest bin when one grid step
fits inside the band. On the low range the first rounding is on the
inverse-temperature grid and the second is the allocation's own rounding. -/
theorem stationaryAllocation_retained_monopole (hR : 0 < s.2.1) (hL : 0 < length₂ s)
    {m : ℕ} (hr : main d m ∨ lowRange d m) (hE : 2 ≤ IdleLaw.mass s m)
    (hwidth : 2 * Real.pi / length₂ s ≤ d.high - d.low)
    (hgrid : 2 * Real.pi / length₂ s ≤ 1 / 10)
    (hhigh : 5 * d.high ≤ s.2.1) :
    ∃ j : ℕ, (monopole, j) ∈ (stationaryAllocation (d := d) hR hL).I m ∧
      10 * j ≤ m := by
  let D := stationaryAllocation (d := d) hR hL
  let ω := 2 * Real.pi / length₂ s
  let E := IdleLaw.mass s m
  have hω : 0 < ω := by positivity
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hR hL)
  have hE₀ : 0 < E := by linarith
  have hunit : s.2.1 * spacing s = ω := spacing_mul_mass hR hL
  rcases hr with hm | hm
  · let j := Driven.nearest ((d.low + d.high) / 2 / ω)
    have hbin : (j : ℝ) * ω ∈ Icc d.low d.high :=
      nearest_grid_between d.allowed.2.1.le hω hwidth
    have hfreq : s.2.1 * IdleLaw.mass s j = (j : ℝ) * ω := by
      rw [IdleLaw.mass, mul_left_comm, hunit]
    have hj : 0 < j := by
      by_contra! hj
      have hz : j = 0 := Nat.eq_zero_of_le_zero hj
      have hlo := hbin.1
      simp [hz] at hlo
      exact d.allowed.2.1.not_ge hlo
    refine ⟨j, (D.bands m (monopole, j)).mpr ⟨hj, ?_⟩, charge_debit_of_mass hs ?_⟩
    · rw [ite_eq_left hm, hfreq]
      exact ⟨d.allowed.1.1, hbin⟩
    · have hbound : 10 * IdleLaw.mass s j ≤ 2 := by
        apply (le_of_mul_le_mul_left _ hR)
        rw [← mul_assoc, mul_comm s.2.1 10, mul_assoc, hfreq]
        linarith [hbin.2]
      exact hbound.trans hE
  · let n := Driven.nearest (((0.1 : ℝ) + 0.2) / 2 / ω)
    let y := (n : ℝ) * 2 * Real.pi / length₂ s
    let z := E * spacing s
    let j := Driven.nearest (y / z)
    have hy : y ∈ Icc (0.1 : ℝ) 0.2 := by
      have h := nearest_grid_between (a := (0.1 : ℝ)) (b := 0.2) (by norm_num) hω
        (hgrid.trans_eq (by norm_num))
      simpa only [y, n, ω, ← mul_div_assoc, mul_assoc] using h
    have hz : 0 < z := mul_pos hE₀ hs
    have hnmain : ¬main d m := fun h => hm.2.not_ge h.1
    have hhalf : E ≤ s.2.1 / 2 := hm.2.le.trans (by
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using
        mul_le_mul_of_nonneg_right d.allowed.2.2.2.1.2.le hR.le)
    have hz₁ : z ≤ 1 / 10 := calc
      z ≤ (s.2.1 / 2) * spacing s := mul_le_mul_of_nonneg_right hhalf hs.le
      _ = ω / 2 := by rw [div_mul_eq_mul_div, hunit]
      _ ≤ 1 / 10 := by linarith
    obtain ⟨hlo, hhi⟩ := abs_le.mp (QG.Scalar.Records.nearest (y / z)
      (div_nonneg ((by norm_num : (0 : ℝ) ≤ 0.1).trans hy.1) hz.le))
    have hroundlo := mul_le_mul_of_nonneg_right hlo hz.le
    have hroundhi := mul_le_mul_of_nonneg_right hhi hz.le
    rw [sub_mul, div_mul_cancel₀ _ hz.ne'] at hroundlo hroundhi
    change -(1 / 2) * z ≤ (j : ℝ) * z - y at hroundlo
    change (j : ℝ) * z - y ≤ (1 / 2) * z at hroundhi
    have hj : 0 < j := by
      by_contra! hj
      have hj₀ : j = 0 := Nat.eq_zero_of_le_zero hj
      simp only [hj₀, Nat.cast_zero, zero_mul] at hroundlo
      linarith [hy.1]
    refine ⟨j, (D.bands m (monopole, j)).mpr ⟨hj, ?_⟩, charge_debit_of_mass hs ?_⟩
    · rw [ite_eq_right hnmain]
      exact ⟨hm, rfl, n, hy, rfl⟩
    · apply le_of_mul_le_mul_left _ hE₀
      have hfreq : E * IdleLaw.mass s j = (j : ℝ) * z := by
        unfold z IdleLaw.mass
        ring
      rw [← mul_assoc, mul_comm E 10, mul_assoc, hfreq]
      change 10 * ((j : ℝ) * z) ≤ E * E
      have hsq : 4 ≤ E * E := by nlinarith [mul_nonneg hE₀.le (show 0 ≤ E - 2 by linarith)]
      linarith [hy.2]

private def residualFactorFloor (ρ δ : ℝ) : ℝ := 1 - Real.exp (-((9/10 : ℝ)*ρ*δ))

private theorem residualFactorFloor_pos {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    0 < residualFactorFloor ρ δ :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))

private theorem residualFactorFloor_le_one (ρ δ : ℝ) : residualFactorFloor ρ δ ≤ 1 :=
  sub_le_self _ (Real.exp_nonneg _)

private theorem residual_pos_of_scaledFrequency {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hrate : ρ ≤ d.rate) (hs : 0 < spacing s) {I : Finset Bin} {m l : ℕ}
    (hE : 0 < IdleLaw.mass s m) (hkeep : (9/10 : ℝ) * IdleLaw.mass s m ≤ IdleLaw.mass s l)
    (hfreq : ∀ i ∈ I, δ ≤ IdleLaw.mass s m * IdleLaw.mass s i.2)
    (hlen : 4 * Real.pi ≤ ρ * IdleLaw.mass s l)
    (hcost : (I.card : ℝ) * (-Real.log (residualFactorFloor ρ δ)) ≤
      ρ * IdleLaw.mass s l ^ 2 / 2) : 0 < residual d I l := by
  let E := IdleLaw.mass s m
  let E' := IdleLaw.mass s l
  let a := ρ * E'
  let W := Icc a (2*a)
  let b := residualFactorFloor ρ δ
  let f u := cavityGaussian d.rate E' u * cavityFactor s I u
  have hE' : 0 < E' := (mul_pos (by norm_num) hE).trans_le hkeep
  have ha : 0 < a := mul_pos hρ hE'
  have hb : 0 < b := residualFactorFloor_pos hρ hδ
  have hπ : 0 < 4 * Real.pi := by positivity
  have hr : 0 < d.rate := hρ.trans_le hrate
  have hden : Real.sqrt (4 * Real.pi * d.rate) ≤ 4 * Real.pi := calc
    _ ≤ Real.sqrt ((4 * Real.pi) ^ 2) := Real.sqrt_le_sqrt (by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left d.allowed.2.2.2.2.1.2.le hπ.le)
    _ = _ := Real.sqrt_sq hπ.le
  have hpoint (u : ℝ) (hu : u ∈ W) : (4 * Real.pi)⁻¹ ≤ f u := by
    have hu₀ : 0 < u := ha.trans_le hu.1
    have hexponent : ρ * E'^2 / 2 ≤ u * E' - u^2 / (4*d.rate) := by
      have huR : u ≤ 2 * d.rate * E' := calc
        u ≤ 2*a := hu.2
        _ = 2 * ρ * E' := (mul_assoc _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrate (by norm_num)) hE'.le
      have hquad : u^2 / (4*d.rate) ≤ u * E' / 2 := by
        apply (div_le_iff₀ (by positivity : 0 < 4*d.rate)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left huR hu₀.le]
      nlinarith only [hquad, mul_le_mul_of_nonneg_right hu.1 hE'.le]
    have hfactor : b ^ I.card ≤ cavityFactor s I u := by
      unfold cavityFactor
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => hb.le) (fun i hi => ?_)
      have hi₀ : 0 ≤ IdleLaw.mass s i.2 := mul_nonneg (Nat.cast_nonneg _) hs.le
      have hscl : (9/10 : ℝ)*ρ*δ ≤ u * IdleLaw.mass s i.2 := calc
        _ ≤ ((9/10 : ℝ)*ρ) * (E * IdleLaw.mass s i.2) :=
          mul_le_mul_of_nonneg_left (hfreq i hi) (by positivity)
        _ = (ρ * ((9/10 : ℝ)*E)) * IdleLaw.mass s i.2 := by ring
        _ ≤ a * IdleLaw.mass s i.2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hkeep hρ.le) hi₀
        _ ≤ _ := mul_le_mul_of_nonneg_right hu.1 hi₀
      unfold b residualFactorFloor
      rw [neg_mul]
      exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hscl)) 1
    have hprod : 1 ≤ Real.exp (u*E' - u^2/(4*d.rate)) * b ^ I.card := by
      rw [← Real.exp_log hb, ← Real.exp_nat_mul, ← Real.exp_add, Real.one_le_exp_iff]
      linarith only [hcost, hexponent]
    have hnum : 1 ≤ Real.exp (u*E' - u^2/(4*d.rate)) * cavityFactor s I u :=
      hprod.trans (mul_le_mul_of_nonneg_left hfactor (Real.exp_nonneg _))
    unfold f cavityGaussian
    rw [div_mul_eq_mul_div, ← one_div]
    exact (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hden).trans
      (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _))
  have hsub : W ⊆ Ioi (0 : ℝ) := fun _ hu => ha.trans_le hu.1
  have hf : IntegrableOn f (Ioi 0) := cavityResidual_integrable d hs.le I l
  have hf₀ : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ f u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (by unfold cavityGaussian; positivity) (cavityFactor_nonneg hs.le I hu.le)
  rw [residual_eq_floor]
  apply (Nat.one_le_floor_iff _).mpr
  calc
    (1 : ℝ) ≤ a * (4 * Real.pi)⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hπ, one_mul]; exact hlen
    _ = ∫ _ in W, (4 * Real.pi)⁻¹ := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith only [ha])]
      ring
    _ ≤ ∫ u in W, f u := setIntegral_mono_on
      (integrableOn_const (by simp [W, Real.volume_Icc])) (hf.mono_set hsub) measurableSet_Icc hpoint
    _ ≤ ∫ u in Ioi 0, f u := setIntegral_mono_set hf hf₀ hsub.eventuallyLE

private theorem residual_mass_ge {m j : ℕ} (hs : 0 < spacing s) (hj : 10 * j ≤ m) :
    (9/10 : ℝ) * IdleLaw.mass s m ≤ IdleLaw.mass s (m-j) := by
  have hjm : j ≤ m := by omega
  have hjreal : (10 : ℝ) * (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
  unfold IdleLaw.mass
  rw [Nat.cast_sub hjm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) hs.le

/-- Uniform ordinary loss for the actual stationary allocation. Fix a
lower rate, lower bin edge, main mass fraction, upper bin edge, number
of lines, and positive main-band width. The low-regime design margin is
chosen before the upper bound on `C` and the total-mass threshold. -/
theorem stationaryAllocation_lossAxes_uniform_largeMass (ρ a x₀ H K w : ℝ)
    (hρ : 0 < ρ) (ha : 0 < a) (hx : 0 < x₀) (hH : 0 ≤ H) (hK : 0 ≤ K) (hw : 0 < w) :
    ∃ C₀ : ℝ, ∀ Cmax : ℝ, ∃ M₀ : ℝ,
      ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
        ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ H → (d.list.card : ℝ) ≤ K →
        w ≤ d.high - d.low → C₀ ≤ d.C → d.C ≤ Cmax →
        ∃ (hR : 0 < s.2.1) (hL : 0 < length₂ s),
          ∀ m : ℕ, main d m ∨ lowRange d m →
            let D := stationaryAllocation (d := d) hR hL
            ∃ j : ℕ, (monopole, j) ∈ D.I m ∧ 10 * j ≤ m ∧
              0 < residual d (D.I m) (m-j) ∧
              ∀ F : Barrier, ∃ i : Fin (dimension d m), ordinaryVacuumResidual D F m i < 1 := by
  let δ := min (x₀ * a) (1/20)
  let N₀ := K * (H / (2 * Real.pi) + 1) + 2
  let B := -Real.log (residualFactorFloor ρ δ)
  let C₀ := Real.sqrt (4 * N₀ * B / ρ)
  have hδ : 0 < δ := lt_min (mul_pos hx ha) (by norm_num)
  have hB : 0 ≤ B := neg_nonneg.mpr (Real.log_nonpos (residualFactorFloor_pos hρ hδ).le
    (residualFactorFloor_le_one ρ δ))
  have hN₀ : 0 ≤ N₀ := by positivity
  have hπ : 0 < Real.pi := Real.pi_pos
  let T := max (20 * Real.pi + 2 * Real.pi / w + 2) (4 * Real.pi / (ρ * (9/10)))
  refine ⟨C₀, fun Cmax => ?_⟩
  have hlog := (tendsto_atTop.1 (Real.tendsto_exp_div_pow_atTop 1) (Cmax / x₀ + 1)).and
    (eventually_ge_atTop T)
  have hev := (Real.tendsto_log_atTop.eventually hlog).and (eventually_ge_atTop (max 1 (5 * H)))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hev
  refine ⟨M₀, fun {s} hM d hrate hlo hxlo hhi hcard hwidth hC₀ hCmax => ?_⟩
  obtain ⟨⟨hlarge, htT⟩, hRmax⟩ := hM₀ s.2.1 hM
  let t := Real.log s.2.1
  let L := length₂ s
  have hR : 0 < s.2.1 := zero_lt_one.trans_le ((le_max_left _ _).trans hRmax)
  have ht₂ : 2 ≤ t := by
    have h := (le_max_left _ _).trans htT
    linarith only [h, hπ, show 0 ≤ 2 * Real.pi / w by positivity]
  have ht : 0 < t := by linarith only [ht₂]
  have hLt : t ≤ L := by
    change t ≤ t^2
    nlinarith only [mul_nonneg ht.le (show 0 ≤ t - 1 by linarith only [ht₂])]
  have hL : 0 < L := ht.trans_le hLt
  have hL₁ : 1 ≤ L := by linarith only [ht₂, hLt]
  have hLπ : 20 * Real.pi ≤ L := by
    have h := (le_max_left _ _).trans htT
    linarith only [h, hLt, show 0 ≤ 2 * Real.pi / w by positivity]
  have hLw : 2 * Real.pi / w ≤ L := by
    have h := (le_max_left _ _).trans htT
    linarith only [h, hLt, hπ]
  have hlowE : Cmax * t ≤ x₀ * s.2.1 := by
    change Cmax / x₀ + 1 ≤ Real.exp t / t ^ 1 at hlarge
    rw [pow_one, Real.exp_log hR, le_div_iff₀ ht] at hlarge
    have hp := mul_le_mul_of_nonneg_left hlarge hx.le
    rw [show x₀ * ((Cmax / x₀ + 1) * t) = (Cmax + x₀) * t by field_simp] at hp
    nlinarith only [hp, mul_nonneg hx.le ht.le]
  refine ⟨hR, hL, fun m hr => ?_⟩
  let D := stationaryAllocation (d := d) hR hL
  let E := IdleLaw.mass s m
  have hc : 1 < d.C := d.allowed.2.2.2.2.2.2.1
  have hc₀ : 0 < d.C := zero_lt_one.trans hc
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hR hL)
  have hCE : d.C * t ≤ E := by
    rcases hr with hm | hm
    · exact ((mul_le_mul_of_nonneg_right hCmax ht.le).trans hlowE).trans
        ((mul_le_mul_of_nonneg_right hxlo hR.le).trans hm.1)
    · simpa only [length₂, Real.sqrt_sq ht.le, t] using hm.1.le
  have htE : t ≤ E := ((le_mul_of_one_le_left ht.le hc.le).trans hCE)
  have hE : 0 < E := ht.trans_le htE
  have hm : 0 < m := by
    by_contra! hzero
    have heq : m = 0 := Nat.eq_zero_of_le_zero hzero
    simp [E, heq, IdleLaw.mass] at hE
  have hstep : 2 * Real.pi / length₂ s ≤ d.high - d.low := by
    refine ((div_le_iff₀ hL).mpr ?_ : 2 * Real.pi / length₂ s ≤ w).trans hwidth
    rw [mul_comm w]
    exact (div_le_iff₀ hw).mp hLw
  have hsmall : 2 * Real.pi / length₂ s ≤ 1/10 :=
    (div_le_iff₀ hL).mpr (by linarith only [hLπ])
  have hhigh : 5 * d.high ≤ s.2.1 :=
    (mul_le_mul_of_nonneg_left hhi (by norm_num)).trans ((le_max_right _ _).trans hRmax)
  obtain ⟨j, hj, hdebit⟩ := stationaryAllocation_retained_monopole hR hL hr (ht₂.trans htE)
    hstep hsmall hhigh
  have hkeep := residual_mass_ge hs hdebit
  let E' := IdleLaw.mass s (m-j)
  have hE' : 0 < E' := (mul_pos (by norm_num) hE).trans_le hkeep
  have hlen : 4 * Real.pi ≤ ρ * E' := by
    have h := (div_le_iff₀ (by positivity : 0 < ρ * (9/10))).mp ((le_max_right _ _).trans htT)
    have h' := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left htE
      (by norm_num : (0 : ℝ) ≤ 9/10)).trans hkeep) hρ.le
    nlinarith only [h, h']
  have hN : ((D.I m).card : ℝ) ≤ N₀ * L := stationaryList_card_le D hR hL₁ hcard hhi m
  have hC₂ : 4 * N₀ * B / ρ ≤ d.C ^ 2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _) hc₀.le).mpr hC₀
    change (Real.sqrt (4 * N₀ * B / ρ)) ^ 2 ≤ d.C ^ 2 at h
    simpa only [Real.sq_sqrt (show 0 ≤ 4 * N₀ * B / ρ by positivity)] using h
  have hED : (9/10 : ℝ) * (d.C * t) ≤ E' :=
    (mul_le_mul_of_nonneg_left hCE (by norm_num)).trans hkeep
  have hE₂ : (9/10 : ℝ)^2 * (d.C ^ 2 * L) ≤ E' ^ 2 := by
    have h := (sq_le_sq₀ (by positivity) hE'.le).mpr hED
    simpa only [mul_pow, L, length₂] using h
  have hcost : ((D.I m).card : ℝ) * B ≤ ρ * E'^2 / 2 := calc
    _ ≤ N₀ * L * B := mul_le_mul_of_nonneg_right hN hB
    _ ≤ ρ * (d.C ^ 2 * L) / 4 := by
      have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hρ).mp hC₂) hL.le
      nlinarith only [h]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hE₂ hρ.le
      have hpos : 0 ≤ ρ * (d.C ^ 2 * L) := by positivity
      nlinarith only [h, hpos]
  have hres : 0 < residual d (D.I m) (m-j) :=
    residual_pos_of_scaledFrequency hρ hδ hrate hs hE hkeep
      (stationaryList_scaledFrequency_ge D hR (by linarith only [hLπ, hπ]) hlo hx hxlo) hlen hcost
  exact ⟨j, hj, hdebit, hres, fun F => ordinary_monopole_loss_axis (F := F) D hs hm hj hdebit hres⟩

end QG.Scalar.Microscopic
