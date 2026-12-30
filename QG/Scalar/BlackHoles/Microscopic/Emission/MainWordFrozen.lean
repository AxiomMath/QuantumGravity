import QG.Scalar.BlackHoles.Microscopic.Emission.MainWordRelative

/-! Log likelihood along the continuous nominal main-mass family. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Scalar.Records
open scoped BigOperators Classical Topology

namespace QG.Scalar.Microscopic.MainWordFrozen

open MainMassReference MainWordTemperature MainWordGaussian MainWordRelative QG.Scalar.Barriers
open private thermalParameter from QG.Scalar.BlackHoles.Microscopic.Residence.CavityThermalTrace
open private log_binWeight_eq shiftedExp_sub_transmission from QG.Scalar.BlackHoles.Microscopic.Emission.MainWordTemperature
open private exp_sub_abs_le from QG.Scalar.BlackHoles.Microscopic.Emission.MainWordGaussian

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

private theorem log_sub_abs_le {a u v : ℝ} (ha : 0 < a) (hu : a ≤ u) (hv : a ≤ v) :
    |Real.log u - Real.log v| ≤ a⁻¹ * |u - v| := by
  have hD (z : ℝ) (hz : z ∈ Ici a) := Real.hasDerivAt_log (ha.trans_le hz).ne'
  have hB (z : ℝ) (hz : z ∈ Ici a) : ‖deriv Real.log z‖ ≤ a⁻¹ := by
    rw [(hD z hz).deriv, Real.norm_of_nonneg (inv_nonneg.mpr (ha.trans_le hz).le)]
    exact inv_anti₀ ha hz
  simpa only [Real.norm_eq_abs] using (Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hD z hz).differentiableAt) hB (convex_Ici a) hv hu)

private theorem bin_log_abs_sub_le {k β β' T T' b τ X Y e : ℝ} {n : ℕ}
    (hk : 0 < k) (hβ : 0 < β) (hβ' : 0 < β') (hT : 0 ≤ T) (hT' : 0 ≤ T')
    (hb : 0 < b) (hτ : 0 < τ) (hY : 0 ≤ Y) (he : 0 ≤ e)
    (hD : b ≤ shiftedExp k 1 β) (hD' : b ≤ shiftedExp k 1 β')
    (hDdiff : |shiftedExp k 1 β - shiftedExp k 1 β'| ≤ X * e)
    (hTdiff : |T - T'| ≤ Y * e)
    (hcount : n = 0 ∨ (τ ≤ T ∧ τ ≤ T')) :
    |Real.log (geometricOccupationWeight (thermalParameter k T β) n) -
      Real.log (geometricOccupationWeight (thermalParameter k T' β') n)| ≤
      (((X + Y) / b + Y / τ) * ((n : ℝ) + 2)) * e := by
  let D := shiftedExp k 1 β
  let D' := shiftedExp k 1 β'
  let A := shiftedExp k (1 - T) β
  let A' := shiftedExp k (1 - T') β'
  let L (v : ℝ) := if n = 0 then 0 else (n : ℝ) * Real.log v
  let J := (X + Y) / b
  let V := Y / τ
  have hY' : 0 ≤ Y * e := mul_nonneg hY he
  have hV : 0 ≤ V := div_nonneg hY hτ.le
  have hbA : b ≤ A := by
    dsimp only [A]
    rw [shiftedExp_sub_transmission]
    linarith only [hD, hT]
  have hbA' : b ≤ A' := by
    dsimp only [A']
    rw [shiftedExp_sub_transmission]
    linarith only [hD', hT']
  have hA : |A - A'| ≤ (X + Y) * e := by
    dsimp only [A, A']
    rw [shiftedExp_sub_transmission, shiftedExp_sub_transmission,
      show D + T - (D' + T') = (D - D') + (T - T') by ring, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hDdiff hTdiff)
  have hlogD : |Real.log D - Real.log D'| ≤ J * e := by
    calc
      _ ≤ b⁻¹ * |D - D'| := log_sub_abs_le hb hD hD'
      _ ≤ b⁻¹ * ((X + Y) * e) := mul_le_mul_of_nonneg_left
        (by linarith only [hDdiff, hY', add_mul X Y e]) (inv_nonneg.mpr hb.le)
      _ = _ := by unfold J; ring
  have hlogA : |Real.log A - Real.log A'| ≤ J * e := by
    calc
      _ ≤ b⁻¹ * |A - A'| := log_sub_abs_le hb hbA hbA'
      _ ≤ b⁻¹ * ((X + Y) * e) := mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr hb.le)
      _ = _ := by unfold J; ring
  have hlogT : |L T - L T'| ≤ (n : ℝ) * (V * e) := by
    rcases hcount with rfl | ⟨ht, ht'⟩
    · simp [L]
    · by_cases hn : n = 0
      · simp [hn, L]
      dsimp only [L]
      rw [ite_eq_right hn, ite_eq_right hn, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ τ⁻¹ * |T - T'| := log_sub_abs_le hτ ht ht'
        _ ≤ τ⁻¹ * (Y * e) := mul_le_mul_of_nonneg_left hTdiff (inv_nonneg.mpr hτ.le)
        _ = _ := by unfold V; ring
  have hpos := hcount.imp_right (fun h => hτ.trans_le h.1)
  have hpos' := hcount.imp_right (fun h => hτ.trans_le h.2)
  rw [log_binWeight_eq hk hT hβ hpos, log_binWeight_eq hk hT' hβ' hpos']
  change |Real.log D - ((n : ℝ) + 1) * Real.log A + L T -
    (Real.log D' - ((n : ℝ) + 1) * Real.log A' + L T')| ≤ (J + V) * ((n : ℝ) + 2) * e
  have hsplit : Real.log D - ((n : ℝ) + 1) * Real.log A + L T -
      (Real.log D' - ((n : ℝ) + 1) * Real.log A' + L T') =
      (Real.log D - Real.log D' - ((n : ℝ) + 1) * (Real.log A - Real.log A')) + (L T - L T') := by ring
  rw [hsplit]
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  calc
    _ ≤ |Real.log D - Real.log D'| + ((n : ℝ) + 1) * |Real.log A - Real.log A'| +
        |L T - L T'| := by
      have h := abs_add_le (Real.log D - Real.log D')
        (-(((n : ℝ) + 1) * (Real.log A - Real.log A')))
      rw [abs_neg, abs_mul, abs_of_nonneg hn] at h
      exact (abs_add_le _ _).trans (add_le_add (by simpa only [sub_eq_add_neg] using h) le_rfl)
    _ ≤ J * e + ((n : ℝ) + 1) * (J * e) + (n : ℝ) * (V * e) :=
      add_le_add (add_le_add hlogD (mul_le_mul_of_nonneg_left hlogA hn)) hlogT
    _ ≤ _ := by
      have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hV he)
      linarith only [h]


open private abs_wordSum_le from QG.Scalar.BlackHoles.Microscopic.Emission.MainWordTemperature

/-- Actual transmission of a main bin at continuous normalized mass. -/
def mainBinTransmissionAt (s : IdleLaw.Setting) (F : Barrier) (i : Bin) (x : ℝ) : ℝ :=
  Γ F i.1.type i.1.degree (x * scaledFrequency s i.2)

private def nominalBinWeight (d : Mesh s) (F : Barrier) (α : IdleLaw.Word) (i : Bin) (x : ℝ) : ℝ :=
  geometricOccupationWeight
    (thermalParameter (scaledFrequency s i.2) (mainBinTransmissionAt s F i x) (2 * d.rate * x)) (α i)

/-- The nominal main-list product at continuous normalized mass. -/
def nominalMainWord (d : Mesh s) (F : Barrier) (α : IdleLaw.Word) (x : ℝ) : ℝ :=
  ∏ i ∈ mainBins d, nominalBinWeight d F α i x

/-- At an original main source, the continuous product is the installed conditional
likelihood at the nominal temperature. -/
theorem nominalMainWord_eq_mainLikelihood (g : Gates F d) (hM : 0 < s.2.1)
    (hL : 0 < length₂ s) {m : ℕ} (hm : main d m) {α : IdleLaw.Word}
    (hα : part α (mainBins d)) :
    nominalMainWord d F α (IdleLaw.mass s m / s.2.1) =
      mainLikelihood g m α (nominalTemperature d m) := by
  have hβ : 0 < nominalTemperature d m := by
    unfold nominalTemperature nativeCenter
    have hrate := d.allowed.2.2.2.2.1.1
    have hE := (mul_pos d.allowed.2.2.2.1.1 hM).trans_le hm.1
    positivity
  rw [mainLikelihood_eq_product g hM hL hm hα hβ]
  unfold nominalMainWord
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold nominalBinWeight mainBinTransmissionAt binTransmission nominalTemperature nativeCenter
  rw [mul_div_assoc, show IdleLaw.mass s m / s.2.1 * scaledFrequency s i.2 =
    IdleLaw.mass s m * IdleLaw.mass s i.2 by
      unfold scaledFrequency
      rw [← mul_assoc, div_mul_cancel₀ _ hM.ne']]

/-- A uniform per-bin Lipschitz coefficient for varying both nominal temperature
and physical transmission. The derivative cap is for transmission as a function
of its physical argument. -/
def logMassCoefficient (βlo βhi klo khi rateMax τ D : ℝ) : ℝ :=
  let b := denominatorFloor βlo klo
  let X := Real.exp (khi * βhi) * (2 * rateMax * khi)
  let Y := D * khi
  (X + Y) / b + Y / τ

private theorem gamma_sub_abs_le (F : Barrier) (i : ModeIndex) {p q D z z' : ℝ}
    (hp : 0 < p) (hD : ∀ v ∈ Icc p q, ‖deriv (Γ F i.type i.degree) v‖ ≤ D)
    (hz : z ∈ Icc p q) (hz' : z' ∈ Icc p q) :
    |Γ F i.type i.degree z - Γ F i.type i.degree z'| ≤ D * |z - z'| := by
  have hd (v : ℝ) (hv : v ∈ Icc p q) : DifferentiableAt ℝ (Γ F i.type i.degree) v :=
    ((gamma_smooth F i.high 1).differentiableOn (by norm_num)).differentiableAt
      (lt_mem_nhds (hp.trans_le hv.1))
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le hd hD (convex_Icc p q) hz' hz

/-- On the normalized main-mass interval, the log of the entire nominal product
is Lipschitz with a coefficient linear in the bin count and total occupation. -/
theorem nominalMainWord_log_abs_sub_le (d : Mesh s) (F : Barrier) (α : IdleLaw.Word)
    (hM : 0 < s.2.1) (hL : 0 < length₂ s)
    {xlo xhi klo khi βlo βhi rateMax τ D x y : ℝ}
    (hxlo : 0 < xlo) (hklo : 0 < klo) (hβlo : 0 < βlo) (hrate : d.rate ≤ rateMax)
    (hτ : 0 < τ) (hD : 0 ≤ D) (hlow : klo ≤ d.low) (hhigh : d.high ≤ khi)
    (hx : x ∈ Icc xlo xhi) (hy : y ∈ Icc xlo xhi)
    (hβ : 2 * d.rate * x ∈ Icc βlo βhi) (hβ' : 2 * d.rate * y ∈ Icc βlo βhi)
    (hder : ∀ i ∈ d.list, ∀ z ∈ Icc (xlo * klo) (xhi * khi),
      ‖deriv (Γ F i.type i.degree) z‖ ≤ D)
    (hfloor : ∀ i ∈ mainBins d, ∀ v ∈ Icc xlo xhi,
      α i = 0 ∨ τ ≤ mainBinTransmissionAt s F i v) :
    |Real.log (nominalMainWord d F α x) - Real.log (nominalMainWord d F α y)| ≤
      logMassCoefficient βlo βhi klo khi rateMax τ D *
        (2 * ((mainBins d).card : ℝ) + (wordCount d α : ℝ)) * |x - y| := by
  let b := denominatorFloor βlo klo
  let X := Real.exp (khi * βhi) * (2 * rateMax * khi)
  let Y := D * khi
  let J := logMassCoefficient βlo βhi klo khi rateMax τ D
  let Δ := |x - y|
  have hr := d.allowed.2.2.2.2.1.1
  have hR := hr.trans_le hrate
  have hhi := hklo.le.trans ((hlow.trans d.allowed.2.2.1.le).trans hhigh)
  have hβx := hβlo.trans_le hβ.1
  have hβy := hβlo.trans_le hβ'.1
  have hb : 0 < b := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hklo hβlo))
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hidx (i : Bin) (hi : i ∈ mainBins d) :
      i.1 ∈ d.list ∧ scaledFrequency s i.2 ∈ Icc klo khi := by
    obtain ⟨hm, hk⟩ := (mem_mainBins_iff d hM hL i).mp hi
    exact ⟨hm, hlow.trans hk.1, hk.2.trans hhigh⟩
  have hz (i : Bin) (hi : i ∈ mainBins d) (v : ℝ) (hv : v ∈ Icc xlo xhi) :
      v * scaledFrequency s i.2 ∈ Icc (xlo * klo) (xhi * khi) := by
    have hk := (hidx i hi).2
    exact ⟨mul_le_mul hv.1 hk.1 hklo.le (hxlo.le.trans hv.1),
      mul_le_mul hv.2 hk.2 (hklo.le.trans hk.1) (hxlo.le.trans (hv.1.trans hv.2))⟩
  have hT (i : Bin) (hi : i ∈ mainBins d) (v : ℝ) (hv : v ∈ Icc xlo xhi) :
      0 ≤ mainBinTransmissionAt s F i v :=
    (transmission_bounds F i.1.high ((mul_pos hxlo hklo).trans_le (hz i hi v hv).1)).1.le
  have hpos (i : Bin) (hi : i ∈ mainBins d) (v : ℝ) (hv : v ∈ Icc xlo xhi)
      (hβv : 0 < 2 * d.rate * v) : nominalBinWeight d F α i v ≠ 0 :=
    ((binWeight_pos_iff (hklo.trans_le (hidx i hi).2.1) (hT i hi v hv) hβv _).mpr
      ((hfloor i hi v hv).imp_right (hτ.trans_le ·))).ne'
  have hbin (i : Bin) (hi : i ∈ mainBins d) :
      |Real.log (nominalBinWeight d F α i x) - Real.log (nominalBinWeight d F α i y)| ≤
        (J * Δ) * ((α i : ℝ) + 2) := by
    let k := scaledFrequency s i.2
    let β := 2 * d.rate * x
    let β' := 2 * d.rate * y
    let t := mainBinTransmissionAt s F i x
    let t' := mainBinTransmissionAt s F i y
    have hk := (hidx i hi).2
    have hk₀ := hklo.trans_le hk.1
    have hDlo (v : ℝ) (hv : βlo ≤ v) : b ≤ shiftedExp k 1 v := by
      unfold b denominatorFloor shiftedExp
      exact sub_le_sub_right (Real.exp_le_exp.mpr
        (mul_le_mul hk.1 hv hβlo.le hk₀.le)) _
    have hDdiff : |shiftedExp k 1 β - shiftedExp k 1 β'| ≤ X * Δ := by
      unfold shiftedExp
      rw [sub_sub_sub_cancel_right]
      have harg (v : ℝ) (hv : v ∈ Icc βlo βhi) : k * v ≤ khi * βhi :=
        mul_le_mul hk.2 hv.2 (hβlo.le.trans hv.1) hhi
      have he := exp_sub_abs_le (harg β hβ) (harg β' hβ')
      have hargDiff : |k * β - k * β'| ≤ (2 * rateMax * khi) * Δ := by
        rw [show k * β - k * β' = (2 * d.rate * k) * (x - y) by unfold β β'; ring, abs_mul]
        rw [abs_of_nonneg (by positivity : 0 ≤ 2 * d.rate * k)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hrate (by norm_num)) hk.2 hk₀.le (by positivity))
          (abs_nonneg _)
      exact he.trans (by unfold X; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hargDiff (Real.exp_nonneg _))
    have hTdiff : |t - t'| ≤ Y * Δ := calc
      _ ≤ D * |x * k - y * k| := gamma_sub_abs_le F i.1 (mul_pos hxlo hklo)
        (hder i.1 (hidx i hi).1) (hz i hi x hx) (hz i hi y hy)
      _ = (D * k) * Δ := by rw [← sub_mul, abs_mul, abs_of_nonneg hk₀.le]; unfold Δ; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk.2 hD) (abs_nonneg _)
    have hcount : α i = 0 ∨ (τ ≤ t ∧ τ ≤ t') := by
      by_cases h : α i = 0
      · exact Or.inl h
      · exact Or.inr ⟨(hfloor i hi x hx).resolve_left h, (hfloor i hi y hy).resolve_left h⟩
    have h := bin_log_abs_sub_le hk₀ hβx hβy (hT i hi x hx) (hT i hi y hy)
      hb hτ hY (abs_nonneg _) (hDlo β hβ.1) (hDlo β' hβ'.1) hDdiff hTdiff hcount
    rw [mul_right_comm J Δ]
    exact h
  unfold nominalMainWord
  rw [Real.log_prod (fun i hi => hpos i hi x hx hβx), Real.log_prod (fun i hi => hpos i hi y hy hβy),
    ← Finset.sum_sub_distrib]
  have h := abs_wordSum_le hbin
  change _ ≤ J * (2 * ((mainBins d).card : ℝ) + (wordCount d α : ℝ)) * Δ
  rwa [mul_right_comm J Δ] at h

/-- Actual nominal log likelihood at two original main sources in the same
mesh. A fixed barrier and finite family supply both the compact transmission
floor and the physical transmission derivative cap before the mesh and word. -/
theorem mainLikelihood_nominal_log_abs_sub_le_fixedModes (F : Barrier) (modes : Finset ModeIndex)
    (xlo xhi klo khi ρ rateMax : ℝ)
    (hxlo : 0 < xlo) (hxband : xlo ≤ xhi) (hklo : 0 < klo) (hρ : 0 < ρ)
    (hrateBand : ρ ≤ rateMax) :
    ∃ τ D : ℝ, 0 < τ ∧ 0 ≤ D ∧
      ∀ {s : IdleLaw.Setting} (d : Mesh s), 0 < s.2.1 → 0 < length₂ s →
        klo ≤ d.low → d.high ≤ khi → ρ ≤ d.rate → d.rate ≤ rateMax → d.list ⊆ modes →
        ∀ (g : Gates F d) {m n : ℕ}, main d m → main d n →
          IdleLaw.mass s m / s.2.1 ∈ Icc xlo xhi → IdleLaw.mass s n / s.2.1 ∈ Icc xlo xhi →
          ∀ {α : IdleLaw.Word}, part α (mainBins d) →
            |Real.log (mainLikelihood g m α (nominalTemperature d m)) -
              Real.log (mainLikelihood g n α (nominalTemperature d n))| ≤
                logMassCoefficient (2 * ρ * xlo) (2 * rateMax * xhi) klo khi rateMax τ D *
                  (2 * ((mainBins d).card : ℝ) + (wordCount d α : ℝ)) *
                    |IdleLaw.mass s m / s.2.1 - IdleLaw.mass s n / s.2.1| := by
  let p := xlo * klo
  let q := xhi * khi
  have hp : 0 < p := mul_pos hxlo hklo
  obtain ⟨τ, hτ, htrans⟩ := compact_transmission_floor F modes (q := q) hp
  obtain ⟨D, hD, hder⟩ := gamma_derivative_bound F modes (q := q) hp
  refine ⟨τ, D, hτ, hD, fun {s} d hM hL hlo hhi hr hr' hmodes g {m n} hm hn hx hy {α} hα => ?_⟩
  let βlo := 2 * ρ * xlo
  let βhi := 2 * rateMax * xhi
  have hβlo : 0 < βlo := by unfold βlo; positivity
  have hβ (v : ℝ) (hv : v ∈ Icc xlo xhi) : 2 * d.rate * v ∈ Icc βlo βhi :=
    ⟨mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) hv.1 hxlo.le (mul_nonneg (by norm_num) (hρ.le.trans hr)),
      mul_le_mul (mul_le_mul_of_nonneg_left hr' (by norm_num)) hv.2
        (hxlo.le.trans hv.1) (mul_nonneg (by norm_num) (hρ.le.trans hrateBand))⟩
  rw [← nominalMainWord_eq_mainLikelihood g hM hL hm hα, ← nominalMainWord_eq_mainLikelihood g hM hL hn hα]
  refine nominalMainWord_log_abs_sub_le d F α hM hL hxlo hklo hβlo hr' hτ hD hlo hhi hx hy
    (hβ _ hx) (hβ _ hy) (fun i hi z hz => hder i (hmodes hi) z hz) ?_
  intro i hi v hv
  obtain ⟨him, hk⟩ := (mem_mainBins_iff d hM hL i).mp hi
  have hk' := hlo.trans hk.1
  have hz : v * scaledFrequency s i.2 ∈ Icc p q :=
    ⟨mul_le_mul hv.1 hk' hklo.le (hxlo.le.trans hv.1),
      mul_le_mul hv.2 (hk.2.trans hhi) (hklo.le.trans hk') (hxlo.le.trans hxband)⟩
  exact Or.inr (htrans i.1 (hmodes him) _ hz)
end QG.Scalar.Microscopic.MainWordFrozen
