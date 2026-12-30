import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInterval
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareFlow

/-! Propagation into the common opening energy, number and square cut. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Scattering Recognition QG.Spectral Fields
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)
open private stone_add from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine
open private boundedAdd boundedSub from QG.Spectral.Continuous
open private colour_weight_bb from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourEnergy
open private ceil_price from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRates
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

section

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
    {C : ℝ} {A : Set ℝ}
    (g : Interval c s visible first stage K near T C A)

private theorem opening_colour_one_side {d t : ℝ} (hd : 0 < d) (ht : |t| ≤ c.hbar⁻¹)
    (form : NewtonColourForm c g.generator d) {σ p : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (src : ∀ e ∈ I, σ * min (max 0 e) (4*d) ≤ p)
    (dst : ∀ e ∈ J, p + 3*d/4000 ≤ σ * min (max 0 e) (4*d))
    {v : completedHilbert.E} (hv : (base c).F.energy.P I v = v) :
    ‖(base c).F.energy.P J (g.flow t v)‖ ≤ Real.exp (-d/4000) * ‖v‖ := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let f := newtonColourWeight d σ
  let W : Op completedHilbert := E.bounded f
  have hf : IsBoundedBorel f := colour_weight_bb hd σ
  have hvW : ‖W v‖ ≤ Real.exp p * ‖v‖ := by
    have hEq : W v = E.bounded (f * ind I) v := by
      rw [← boundedMul E hf (indBB hI), boundedInd E hI, show E.P I v = v from hv]
    rw [hEq]
    apply (E.bounded _).le_of_opNorm_le
    apply boundedNorm E (bbMul hf (indBB hI)) (Real.exp_nonneg _)
    intro e
    by_cases he : e ∈ I
    · rw [Pi.mul_apply, show ind I e = 1 by simp [ind, he], mul_one]
      rw [show f e = _ from newtonColourWeight.eq_def d σ e, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (src e he)
    · simpa only [Pi.mul_apply, show ind I e = 0 by simp [ind, he], mul_zero, norm_zero]
        using Real.exp_nonneg p
  let flow : BoundedInteraction.Group completedHilbert :=
    { U := g.flow
      add := stone_add g.stone
      continuous := fun x => by
        simp_rw [g.stone.1]
        exact continuousBoundedOrbit g.generator x (f := Recognition.wave)
          (by unfold Function.uncurry Recognition.wave; fun_prop)
          zero_le_one (fun s e => (waveNorm s e).le) }
  have hc := c.quantum
  have hRate : 0 ≤ c.hbar * d / 2000 := by positivity
  have hGrowth : ‖W (g.flow t v)‖ ≤ Real.exp (d/2000) * ‖W v‖ := by
    refine (radialCore_norm_le flow g.stone g.core W hRate ?_ t v).trans ?_
    · intro u hu y hy
      obtain ⟨n, _, _, hn⟩ := show u ∈ collisionCore (base c) from hu
      obtain ⟨w,hw,_⟩ := g.step n u (by assumption) hn
      have he : Complex.I • w = y := ((g.stone.2 u w).mpr hw).unique hy
      rw [← he, map_smul, inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_sub, abs_neg]
      exact form σ hσ u (by assumption) w hw
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left ht hRate).trans_eq (by field_simp)
  have hDom (e : ℝ) : ‖ind J e‖ ≤ Real.exp (-(p + 3*d/4000)) * ‖f e‖ := by
    by_cases he : e ∈ J
    · rw [show ind J e = 1 by simp [ind, he], norm_one, show f e = _ from
        newtonColourWeight.eq_def d σ e, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
      exact Real.one_le_exp (by linarith only [dst e he])
    · rw [show ind J e = 0 by simp [ind, he], norm_zero]
      positivity
  obtain ⟨u,hu,huN⟩ := graphOfDomination (indBB hJ).1 hf.1
    (graphBounded E hf (g.flow t v)) (Real.exp_nonneg _) (ae_of_all _ hDom)
  rw [graphUnique hu (graphBounded E (indBB hJ) _), boundedInd E hJ] at huN
  refine huN.trans ?_
  calc
    _ ≤ Real.exp (-(p + 3*d/4000)) * (Real.exp (d/2000) * (Real.exp p * ‖v‖)) :=
      mul_le_mul_of_nonneg_left (hGrowth.trans
        (mul_le_mul_of_nonneg_left hvW (Real.exp_nonneg _))) (Real.exp_nonneg _)
    _ = _ := by rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf


private theorem opening_colour_energy {d t : ℝ} (hd : 0 < d) (ht : |t| ≤ c.hbar⁻¹)
    (hForm : NewtonColourForm c g.generator d) {v : completedHilbert.E}
    (hv : (base c).F.energy.P (newtonColourBand d (1/4)) v = v) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let u := g.flow t v
    ‖u - E.P (newtonColourBand d 1) u‖ ≤ 2 * Real.exp (-d/4000) * ‖v‖ := by
  intro E u
  let lo := d - d/1000
  let hi := d + d/1000
  let a := d - (1/4 : ℝ) * (d/1000)
  let b := d + (1/4 : ℝ) * (d/1000)
  have hLo := opening_colour_one_side g hd ht hForm (p := -a) (Or.inr rfl)
    (I := newtonColourBand d (1/4)) measurableSet_Icc (measurableSet_Iio (a := lo))
    (fun e he => by
      rw [neg_one_mul, neg_le_neg_iff]
      exact le_min (he.1.trans (le_max_right ..)) (by dsimp only [a]; linarith))
    (fun e he => by
      rw [neg_one_mul]
      have h : min (max 0 e) (4*d) ≤ lo :=
        min_le_of_left_le (max_le (by dsimp only [lo]; linarith) he.le)
      dsimp only [a, lo] at *
      linarith only [h]) hv
  have hHi := opening_colour_one_side g hd ht hForm (p := b) (Or.inl rfl)
    (I := newtonColourBand d (1/4)) measurableSet_Icc (measurableSet_Ioi (a := hi))
    (fun e he => by
      rw [one_mul]
      exact min_le_of_left_le (max_le (by dsimp only [b]; linarith) he.2))
    (fun e he => by
      rw [one_mul]
      have h : hi ≤ min (max 0 e) (4*d) :=
        le_min (he.le.trans (le_max_right ..)) (by dsimp only [hi]; linarith)
      dsimp only [b, hi] at *
      linarith only [h]) hv
  have hInd : (1 : ℝ → ℂ) - ind (Icc lo hi) = ind (Iio lo) + ind (Ioi hi) := by
    funext x
    have hlu : lo ≤ hi := by dsimp only [lo, hi]; linarith
    rcases lt_or_ge x lo with hx | hx
    · simp [ind, hx, hx.not_ge, (hx.le.trans hlu).not_gt]
    rcases le_or_gt x hi with hy | hy
    · simp [ind, hx, hx.not_gt, hy, hy.not_gt]
    · simp [ind, hx, hx.not_gt, hy, hy.not_ge]
  have hSplit := congrArg (fun f => E.bounded f u) hInd
  simp only [boundedSub E bbOne (indBB measurableSet_Icc), boundedOne, boundedInd E measurableSet_Icc,
    boundedAdd E (indBB measurableSet_Iio) (indBB measurableSet_Ioi),
    boundedInd E measurableSet_Iio, boundedInd E measurableSet_Ioi] at hSplit
  rw [show newtonColourBand d 1 = Icc lo hi by simp only [newtonColourBand, one_mul, lo, hi],
    hSplit]
  exact (norm_add_le _ _).trans ((add_le_add hLo hHi).trans_eq (by ring))

end

/-- The energy, count and square tails fit into one contractive cut at each signed time. -/
theorem opening_square_move (c : Constants) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ d : ℝ in atTop, ∀ R ≥ d^(-1/8 : ℝ),
    ∀ {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
      {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
      {A : Set ℝ} (g : Interval c s visible first stage K near T C A),
    NewtonColourForm c g.generator d → OpeningSquareForm c g.generator d R →
    ∀ {t : ℝ}, |t| ≤ c.hbar⁻¹ →
    let E : Spectrum completedHilbert := (base c).F.energy
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
    ∀ {v : completedHilbert.E}, E.P (newtonColourBand d (1/4)) v = v →
      finiteCount (base c) ⌈d^3⌉₊ v → Sq.P (Iic (R/4)) v = v →
      ∃ w : completedHilbert.E, ‖w‖ ≤ ‖v‖ ∧ E.P (newtonColourBand d 1) w = w ∧
        finiteCount (base c) ⌈d^4⌉₊ w ∧ Sq.P (Iic (R/2)) w = w ∧
        ‖g.flow t v - w‖ ≤ (d^6)⁻¹ * ‖v‖ := by
  obtain ⟨B, hB, hCount⟩ := newton_colour_count c hC 12 c.hbar⁻¹
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  let cost := 3 + B * (3 : ℝ)^12
  have hExp : Tendsto (fun d : ℝ => d^12 * Real.exp (-d/4000)) atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((12 : ℕ) : ℝ) (1/4000)
      (by norm_num)).congr fun d => ?_
    rw [Real.rpow_natCast, show -(1/4000 : ℝ) * d = -d/4000 by ring]
  filter_upwards [opening_square_flow c, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop cost, hExp.eventually_le_const zero_lt_one] with d hFlow hd hCost hDecay
  intro R hR s visible first stage K near T A g hEnergy hSquare t ht E Sq v hvE hvN hvSq
  let a := ⌈d^3⌉₊
  let n := ⌈d^4⌉₊
  let u := g.flow t v
  let Q := Sq.P (Iic (R/2))
  let N : Spectrum completedHilbert := (base c).F.number
  have hd₀ := zero_lt_one.trans_le hd
  have hR₀ : 0 ≤ R := (Real.rpow_pos_of_pos hd₀ _).le.trans hR
  have hPow (p : ℕ) : 0 < d^p := pow_pos hd₀ p
  have hMeas : MeasurableSet (newtonColourBand d 1) := measurableSet_Icc
  have hStart : Sq.P (Iic (3*R/8)) v = v := by
    have h := outer_projection_of_subset Sq (I := Iic (R/4)) (J := Iic (3*R/8))
      measurableSet_Iic measurableSet_Iic (Iic_subset_Iic.mpr (by linarith only [hR₀])) v
    rwa [hvSq] at h
  have hSquareErr : ‖u - Q u‖ ≤ (d^50)⁻¹ * ‖v‖ := by
    have h := hFlow R hR g hSquare ht (a := 3*R/8)
      (by linarith only [hR₀]) (by linarith only [hR₀]) v hStart
    simpa only [show 3*R/8 + R/8 = R/2 by ring] using h
  have hEnergyErr := opening_colour_energy g hd₀ ht hEnergy hvE
  have hNumberErr := hCount g t ht a n v hvN
  let x := E.P (newtonColourBand d 1) (N.P (Iic (n : ℝ)) u)
  have hx : x ∈ collisionCore (base c) ∧ finiteCount (base c) n x ∧
      E.P (newtonColourBand d 1) x = x ∧ ‖x‖ ≤ ‖u‖ ∧
      ‖u - x‖ ≤ ‖u - E.P (newtonColourBand d 1) u‖ +
        ‖u - N.P (Iic (n : ℝ)) u‖ := by
    simpa only [newtonColourBand, one_mul, x] using
      newton_colour_cut c (d - d/1000) (d + d/1000) n u
  obtain ⟨_, hxN, hxE, hxNorm, hxErr⟩ := hx
  let w := Q x
  let S := relativeEntry_countSquareEnergy c.hbar
  have hQ (y : completedHilbert.E) : ‖Q y‖ ≤ ‖y‖ :=
    (fromSpectral Sq).toEvents.contract measurableSet_Iic y
  have hFixE : E.P (newtonColourBand d 1) w = w := by
    have h := DFunLike.congr_fun (wickVertexDyadic_observable_event_comp completedSectors
      (ShellObservable.charge c.hbar) S (measurable_fst hMeas)
      (measurableSet_Iic (a := R/2))) x
    change E.P (newtonColourBand d 1) (Q x) = Q (E.P (newtonColourBand d 1) x) at h
    exact h.trans (congrArg Q hxE)
  have hFixN : finiteCount (base c) n w := by
    have h := DFunLike.congr_fun (wickVertexDyadic_observable_event_comp completedSectors
      ShellObservable.number S (measurableSet_Iic (a := (n : ℝ)))
      (measurableSet_Iic (a := R/2))) x
    change N.P (Iic (n : ℝ)) (Q x) = Q (N.P (Iic (n : ℝ)) x) at h
    exact h.trans (congrArg Q hxN)
  have hFixSq : Q w = w :=
    outer_projection_of_subset Sq measurableSet_Iic measurableSet_Iic Subset.rfl x
  have hTotal : ‖u - w‖ ≤ ((d^50)⁻¹ + 2 * Real.exp (-d/4000) +
      B * ((1 + (a : ℝ))/(1 + (n : ℝ)))^12) * ‖v‖ := by
    calc
      _ = ‖(u - Q u) + Q (u - x)‖ := by rw [map_sub, sub_add_sub_cancel]
      _ ≤ ‖u - Q u‖ + ‖u - x‖ := (norm_add_le _ _).trans (add_le_add le_rfl (hQ _))
      _ ≤ _ := (add_le_add hSquareErr (hxErr.trans (add_le_add hEnergyErr hNumberErr))).trans_eq
        (by ring)
  have hRatio : (1 + (a : ℝ))/(1 + (n : ℝ)) ≤ 3/d := by
    rw [div_le_div_iff₀ (by positivity) hd₀]
    calc
      (1 + (a : ℝ)) * d ≤ (3*d^3) * d := mul_le_mul_of_nonneg_right
        (by rw [add_comm 1]; exact ceil_price (one_le_pow₀ hd : 1 ≤ d^3)) hd₀.le
      _ = 3*d^4 := by ring
      _ ≤ 3 * (1 + (n : ℝ)) := mul_le_mul_of_nonneg_left
        ((Nat.le_ceil (d^4)).trans (le_add_of_nonneg_left zero_le_one)) (by norm_num)
  have hCountCost : B * ((1 + (a : ℝ))/(1 + (n : ℝ)))^12 ≤ B * 3^12 / d^12 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRatio 12) hB₀).trans_eq ?_
    rw [div_pow, mul_div_assoc]
  have hExpCost : Real.exp (-d/4000) ≤ 1 / d^12 :=
    (le_div_iff₀ (hPow 12)).mpr (by rw [mul_comm]; exact hDecay)
  have hSquareCost : (d^50)⁻¹ ≤ 1 / d^12 := by
    rw [one_div]
    exact inv_anti₀ (hPow 12) (pow_le_pow_right₀ hd (by decide))
  have hAllCost : (d^50)⁻¹ + 2 * Real.exp (-d/4000) +
      B * ((1 + (a : ℝ))/(1 + (n : ℝ)))^12 ≤ (d^6)⁻¹ := by
    calc
      _ ≤ 1/d^12 + 2*(1/d^12) + B*3^12/d^12 :=
        add_le_add (add_le_add hSquareCost (mul_le_mul_of_nonneg_left hExpCost (by norm_num)))
          hCountCost
      _ = cost / d^12 := by dsimp only [cost]; ring
      _ ≤ (d^6)⁻¹ := by
        rw [← one_div (d^6), div_le_div_iff₀ (hPow 12) (hPow 6), one_mul]
        calc
          cost * d^6 ≤ d^6 * d^6 := mul_le_mul_of_nonneg_right
            (hCost.trans (le_self_pow₀ hd (by decide))) (hPow 6).le
          _ = d^12 := by rw [← pow_add]
  exact ⟨w, (hQ x).trans (hxNorm.trans_eq ((g.flow t).norm_map v)),
    hFixE, hFixN, hFixSq, hTotal.trans (mul_le_mul_of_nonneg_right hAllCost (norm_nonneg _))⟩

end QG.Scalar.Dynamics.Einstein
