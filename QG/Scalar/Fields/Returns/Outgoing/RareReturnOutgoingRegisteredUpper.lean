import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingHighFitSupport
import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionIdentification

/-! Support exclusions before the upper insertion on the reached soft column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical Canonical.RadialDelay Scattering QG.Spectral
open private flow_run_eq_of_entries from QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds
open private delaySinglePieceSet from QG.Scalar.Scattering.Delay.DelayPieceProjection
open private Piece P correction correction_support from QG.Scalar.Scattering.Delay.DelayMeshUnitary
open private delayPulsePiece delayPulsePiece_support from QG.Scalar.Scattering.Delay.DelayPulseAssembly
open private activeMeshGenerator activeMeshGenerator_support from QG.Scalar.Scattering.Delay.DelayPhysicalPulse
open private energy_bounded_wave from QG.Boson.JointFlight
open private outgoing_high_three_empty from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingHighFitSupport
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
variable {pack : Packets x} {collision : CollisionData} {factors : Factors x}

private theorem delay_stage_sqrt_bound (W : Windows) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      1 + (W.stage ((n : ℝ)^(1/4 : ℝ)) : ℝ) ≤ C * Real.sqrt n := by
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp W.slow
  let C := 3 + (W.stage r₀ : ℝ)
  have hC : 3 ≤ C := by dsimp only [C]; linarith [Nat.cast_nonneg (α := ℝ) (W.stage r₀)]
  refine ⟨C, by linarith, ?_⟩
  intro n hn
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_le_sqrt hnR
  rw [Real.sqrt_one] at hs
  let r := (n : ℝ)^(1/4 : ℝ)
  have hr : r ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  by_cases h : r₀ ≤ r
  · have hl : Real.log (1+r) ≤ r := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1+r by dsimp only [r]; positivity)
      linarith
    calc
      _ ≤ 2 + r := by linarith [hr₀ r h]
      _ ≤ 3 * Real.sqrt n := by linarith
      _ ≤ C * Real.sqrt n := mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)
  · have hle : (W.stage r : ℝ) ≤ W.stage r₀ := by exact_mod_cast W.increasing (le_of_not_ge h)
    calc
      _ ≤ C := by dsimp only [C]; linarith
      _ ≤ _ := le_mul_of_one_le_right (by linarith) hs

private theorem delay_window_count (W : Windows) {C a : ℝ} (hC : 0 < C)
    (hStage : ∀ n : ℕ, 1 ≤ n → 1+(W.stage ((n : ℝ)^(1/4 : ℝ)) : ℝ) ≤ C*Real.sqrt n)
    {n : ℕ} {k : Shell n} (hk : k ∈ windowSet c W n) (hCap : energy c k ≤ a) :
    (n : ℝ) ≤ C^2*a^4 := by
  rcases hk with ⟨hn, hHigh, hBand, _⟩
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hE : 0 < energy c k := W.positive.trans_le hHigh
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn₀
  have hsq := Real.sq_sqrt hn₀.le
  have hNum := (le_div_iff₀ hn₀).mp hBand.1
  have hMul := (div_le_iff₀ (by positivity :
      0 < 1+(W.stage ((n : ℝ)^(1/4 : ℝ)) : ℝ))).mp
        (by simpa only [div_eq_mul_inv, one_mul, mul_comm] using hNum)
  have hnE : (n : ℝ) ≤ energy c k ^ 2 * (C * Real.sqrt n) :=
    hMul.trans (mul_le_mul_of_nonneg_left (hStage n (by omega)) (sq_nonneg _))
  have hnE' : Real.sqrt n ≤ C * energy c k ^ 2 := by
    apply (le_of_mul_le_mul_right _ hs)
    calc
      Real.sqrt n * Real.sqrt n = (n : ℝ) := by nlinarith only [hsq]
      _ ≤ energy c k ^ 2 * (C * Real.sqrt n) := hnE
      _ = C * energy c k ^ 2 * Real.sqrt n := by ring
  calc
    _ = (Real.sqrt n)^2 := hsq.symm
    _ ≤ (C * energy c k ^ 2)^2 := pow_le_pow_left₀ hs.le hnE' _
    _ ≤ C^2*a^4 := by
      rw [mul_pow, ← pow_mul]
      gcongr

private theorem delay_window_excluded (W : Windows) {C a b : ℝ} (hC : 0 < C) (hb : 0 ≤ b)
    (hStage : ∀ n : ℕ, 1 ≤ n → 1+(W.stage ((n : ℝ)^(1/4 : ℝ)) : ℝ) ≤ C*Real.sqrt n)
    (hSmall : (C^2*a^4)*b < W.high) {n : ℕ} {k : Shell n}
    (hCap : energy c k ≤ a) (hLeg : ∀ i, legEnergy c (k i) ≤ b) : k ∉ windowSet c W n := by
  intro hw
  have hSum : energy c k ≤ (n : ℝ)*b := by
    unfold energy legEnergy at *
    rw [freeTotal_time, Finset.sum_div]
    calc
      _ ≤ ∑ _ : Fin n, b := Finset.sum_le_sum fun i _ => hLeg i
      _ = _ := by simp [mul_comm]
  exact (not_le_of_gt hSmall) (hw.2.1.trans (hSum.trans
    (mul_le_mul_of_nonneg_right (delay_window_count W hC hStage hw hCap) hb)))

/-- The two defining closed flows identify every pulse with the canonical
physical pulse, including the pulse carried by the selected radial product. -/
theorem rareReturn_outgoing_pulse_apply_eq
    {d : Design c M} (Z : RadialPulse.Pulse collision pack ϑ d) :
    Z.apply = (delayCanonicalPulse pack collision d ϑ).apply := by
  let Y := delayCanonicalPulse pack collision d ϑ
  have hFirst : Z.first.run = Y.first.run := by
    apply flow_run_eq_of_entries Z.first Y.first Z.activeStar Y.activeStar
    intro N u v a b ha hb
    obtain ⟨fa, ha, hfa⟩ := ha
    obtain ⟨fb, hb, hfb⟩ := hb
    have hEq : fa = fb := by
      funext i
      exact ((ha i.1 i.2).2).trans ((hb i.1 i.2).2).symm
    subst fb
    exact hfa.unique hfb
  have hTotal : Z.total.op = Y.total.op := Z.total.op_unique Y.total
  have hSecond : Z.second.run = Y.second.run := by
    have hY := Y.delayed
    rw [← hTotal] at hY
    apply flow_run_eq_of_entries Z.second Y.second Z.delayed hY
    intro N u v a b ha hb
    obtain ⟨fa, ha, hfa⟩ := ha
    obtain ⟨fb, hb, hfb⟩ := hb
    have hEq : fa = fb := by
      funext i
      exact ((ha i.1 i.2).2.2).trans ((hb i.1 i.2).2.2).symm
    subst fb
    exact hfa.unique hfb
  change (Z.first.run 1).trans (Z.second.run (-1)) = (Y.first.run 1).trans (Y.second.run (-1))
  rw [hFirst, hSecond]

/-- A vector with no wave on any fast window is fixed by the entire pulse,
with both exponential factors in their installed order. -/
theorem rareReturn_outgoing_pulse_fixes_off_windows
    {d : Design c M} (Z : RadialPulse.Pulse collision pack ϑ d) {v : x.H.E}
    (hWindow : ∀ n, ∀ᵐ k ∂volume, k ∈ windowSet c d.windows n → x.F.wave n v k = 0) :
    Z.apply v = v := by
  rw [rareReturn_outgoing_pulse_apply_eq Z, delayCanonicalPulse_apply]
  have hP (i : Piece) : P d i v = 0 := by
    apply wave_extensionality x.F
    intro n
    let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    have h0 : x.F.wave n (0 : x.H.E) =ᵐ[volume] 0 := by
      simpa [S] using S.wave_smul n 0 v
    filter_upwards [delayPna_wave x d i.1 i.2 v n, h0, hWindow n] with k hk hz hw
    rw [hk, hz]
    by_cases hi : i.1 = n
    · obtain ⟨m, a⟩ := i
      change m = n at hi
      subst m
      simp only [delaySinglePieceSet, dite_true]
      by_cases hp : k ∈ pieceSet c d.windows n a
      · rw [indicator_of_mem hp, hw hp.1]
        rfl
      · exact indicator_of_notMem hp _
    · simp [delaySinglePieceSet, hi]
  let X := activeMeshGenerator pack collision d ϑ
  let U := delayPulsePiece pack collision d ϑ X false
  have hzero (i : Piece) : correction U i v = 0 := by
    rw [← DFunLike.congr_fun
      (correction_support d U (delayPulsePiece_support pack collision d ϑ X
        (activeMeshGenerator_support pack collision d ϑ) false) i).2 v,
      mul_apply_eq_comp, hP i, map_zero]
  change v + ∑' i, correction U i v = v
  simp only [hzero, tsum_zero, add_zero]

/-- On a bounded part of the closed upper interval, sufficient one-leg
softness removes the pulse, fit, lower clock and exchange from both
entries of the reached free-energy graph. -/
theorem rareReturn_outgoing_upper_bounded_prefix
    (R : RadialProduct.Data pack collision factors) (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    ∃ C > (0 : ℝ), ∀ {a B : ℝ}, 0 ≤ B → 8*(B/c.mass) < R.M.B →
      (C^2*a^4)*(B/c.mass) < R.d.windows.high →
      2*(R.d.windows.stage (2*a/R.V.blocks.a) : ℝ)*(2*a/R.V.blocks.a)*(B/c.mass) ≤ 1 →
      ∀ {v y : x.H.E}, Graph x.F.energy.operator v y →
      (∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, B < c.hbar * ‖k i‖) → S.wave n v k = 0) →
      let P := x.F.energy.P (Icc (c.mass*R.M.B) (c.mass*a))
      factors.radial (P v) = R.upper.insert.run 1 (P v) ∧
        factors.radial (P y) = R.upper.insert.run 1 (P y) := by
  obtain ⟨C, hC, hStage⟩ := delay_stage_sqrt_bound R.d.windows
  refine ⟨C, hC, ?_⟩
  intro a B hB hFloor hSmall hGuard v y hy hSoft P
  let I := Icc (c.mass*R.M.B) (c.mass*a)
  have hMass := planck_pos c
  have hb := div_nonneg hB hMass.le
  have hSupport (z : x.H.E) (hz : ∀ n, ∀ᵐ k ∂volume,
      (∃ i : Fin n, B < c.hbar * ‖k i‖) → S.wave n z k = 0) :
      ∀ n, ∀ᵐ k ∂volume, S.wave n (P z) k ≠ 0 →
        8*(B/c.mass) < energy c k ∧ energy c k ≤ a ∧ ∀ i, legEnergy c (k i) ≤ B/c.mass := by
    intro n
    have he := energy_bounded_wave S (h := c.hbar) (indBB (measurableSet_Icc (a := c.mass*R.M.B)
      (b := c.mass*a))) n z
    rw [boundedInd _ measurableSet_Icc, ← hF] at he
    filter_upwards [he, hz n] with k he hk hn
    change S.wave n (P z) k = _ at he
    have hIn : (freeTotal c.hbar k).1 ∈ I := by
      by_contra hOut
      apply hn
      change (freeTotal c.hbar k).1 ∉ Icc (c.mass*R.M.B) (c.mass*a) at hOut
      rw [he]
      simp [ind, hOut]
    refine ⟨hFloor.trans_le ((le_div_iff₀ hMass).mpr (by simpa only [mul_comm] using hIn.1)),
      (div_le_iff₀ hMass).mpr (by simpa only [mul_comm] using hIn.2), fun i => ?_⟩
    apply div_le_div_of_nonneg_right _ hMass.le
    by_contra! hHard
    exact hn (by rw [he, hk ⟨i,hHard⟩, smul_zero])
  have hyS : Graph ((S.fock c.hbar).energy.mult freq) v y := by rwa [← hF]
  have hSoftY : ∀ n, ∀ᵐ k ∂volume,
      (∃ i : Fin n, B < c.hbar * ‖k i‖) → S.wave n y k = 0 := by
    intro n
    filter_upwards [hSoft n, (S.energy_graph (hbar := c.hbar) freqMeas v y).mp hyS n] with k hs hg hk
    rw [hg, hs hk, smul_zero]
  have hFix (z : x.H.E) (hz : ∀ n, ∀ᵐ k ∂volume,
      (∃ i : Fin n, B < c.hbar * ‖k i‖) → S.wave n z k = 0) :
      factors.radial (P z) = R.upper.insert.run 1 (P z) := by
    obtain ⟨hX, hFit⟩ := rareReturn_outgoing_high_fit_fixes R.upper.fit S hF hb hGuard (hSupport z hz)
    have hThree := outgoing_high_three_empty S hF hb
      (fun n => (hSupport z hz n).mono fun _ h hne => ⟨(h hne).1, (h hne).2.2⟩)
    have hSwap := rareReturn_outgoing_high_frame_swap_fixes R.upper.frame hX hThree
    have hPulse := rareReturn_outgoing_pulse_fixes_off_windows R.pulse (v := P z) (by
      intro n
      filter_upwards [hSupport z hz n] with k hk hw
      by_contra hne
      rw [hF] at hne
      obtain ⟨_, hCap, hLeg⟩ := hk hne
      exact delay_window_excluded R.d.windows hC hb hStage hSmall hCap hLeg hw)
    have hOutside : x.F.energy.P (Ioo 0 (c.mass*R.M.B))ᶜ (P z) = P z := by
      have hSub : I ⊆ (Ioo 0 (c.mass*R.M.B))ᶜ := fun _ he hin => (not_lt_of_ge he.1) hin.2
      change (x.F.energy.P (Ioo 0 (c.mass*R.M.B))ᶜ * x.F.energy.P I) z = _
      rw [← x.F.energy.inter _ _ measurableSet_Ioo.compl measurableSet_Icc,
        inter_eq_right.mpr hSub]
    obtain ⟨hs, hi⟩ := R.lowOutside (P z)
    rw [hOutside] at hs hi
    have hLower : R.low.apply (P z) = P z := by
      change R.low.insert.run 1 (R.low.shift.run 1 (P z)) = P z
      rw [hs, hi]
    rw [R.product, hPulse, hFit, hLower, hSwap]
  exact ⟨hFix v hSoft, hFix y hSoftY⟩

/-- A unitary reducing an energy cell has generator defect bounded by
its width on that cell. This uses the actual upper insertion and allows
arbitrary occupation inside the cell. -/
theorem rareReturn_outgoing_upper_insert_cell_defect
    (R : RadialProduct.Data pack collision factors) {full : Bool}
    (g : GeneratorLaw pack collision full) (j : ℕ) {v y : x.H.E}
    (hCell : cellProjection x R.M j v = v) (hy : Graph x.F.energy.operator v y) :
    let U := R.upper.insert.run 1
    ∃ e, Graph x.F.energy.operator (U v) (U y + e) ∧
      ‖e‖ ≤ (c.mass*(R.M.edge (j+1)-R.M.edge j))*‖v‖ := by
  intro U
  let D := UpperClock.cellEvent c R.M j
  let d := c.mass*R.M.edge j
  let a := c.mass*R.M.edge (j+1)
  let m := (a+d)/2
  let δ := (a-d)/2
  have hδ : 0 ≤ δ := by
    dsimp only [δ, a, d]
    exact div_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (R.M.ordered.monotone (Nat.le_succ j)) (planck_pos c).le)) (by norm_num)
  have hD : MeasurableSet D := UpperClock.cellEvent_measurable c R.M j
  have hm (w : x.H.E) (hw : cellProjection x R.M j w = w) {z : x.H.E}
      (hz : Graph x.F.energy.operator w z) : ‖z - (m : ℂ) • w‖ ≤ δ * ‖w‖ := by
    have hLaw : ∀ᵐ e ∂x.F.energy.law w, e ∈ D := by
      change x.F.energy.P D w = w at hw
      rw [← hw, projLaw x.F.energy hD]
      exact ae_restrict_mem hD
    have hg : Measurable (fun _ : ℝ => (-(m : ℂ))) := measurable_const
    have hMeas := freqMeas.add hg
    have hGraph := graphAdd freqMeas hg hz (graphConst x.F.energy w (-(m : ℂ)))
    rw [neg_smul, ← sub_eq_add_neg] at hGraph
    obtain ⟨z', hz', hzN⟩ := graphOfDomination hMeas bbOne.1 (graphOne x.F.energy w) hδ (by
      filter_upwards [hLaw] with e he
      change e ∈ UpperClock.cellEvent c R.M j at he
      rw [UpperClock.cellEvent_eq_Ico] at he
      change ‖(e : ℂ) + -(m : ℂ)‖ ≤ δ * ‖(1 : ℂ)‖
      rw [← Complex.ofReal_neg, ← Complex.ofReal_add, Complex.norm_real, norm_one, mul_one,
        Real.norm_eq_abs, abs_le]
      exact ⟨by dsimp only [δ, m]; linarith [he.1], by dsimp only [δ, m]; linarith [he.2]⟩)
    rwa [graphUnique hz' hGraph] at hzN
  have hCell' : cellProjection x R.M j (U v) = U v := by
    change cellProjection x R.M j (R.upper.insert.run 1 v) = R.upper.insert.run 1 v
    rw [R.upper.insert_commutes_cell_all g j 1 v, hCell]
  have ha : 0 < a := mul_pos (planck_pos c) (R.M.low.trans_le
    (R.M.first ▸ R.M.ordered.monotone (Nat.zero_le (j+1))))
  have hCap := UpperClock.cellProjection_boundedEnergy x R.M j (U v)
  rw [hCell'] at hCap
  have hz := coarseFreeEnergy_graph x (div_pos ha (by norm_num : (0 : ℝ) < 32)) (U v)
  rw [show 32*(a/32) = a by ring, show x.F.energy.P (Iic a) (U v) = U v from hCap] at hz
  let z := coarseFreeEnergy x (a/32) (U v)
  change Graph x.F.energy.operator (U v) z at hz
  refine ⟨z - U y, ?_, ?_⟩
  · rwa [add_sub_cancel]
  · have hEq : z - U y = (z - (m : ℂ) • U v) - U (y - (m : ℂ) • v) := by
      rw [map_sub, map_smul]
      abel
    rw [hEq]
    calc
      _ ≤ ‖z - (m : ℂ) • U v‖ + ‖U (y - (m : ℂ) • v)‖ := norm_sub_le _ _
      _ ≤ δ*‖U v‖ + δ*‖v‖ := by rw [U.norm_map]; exact add_le_add (hm _ hCell' hz) (hm _ hCell hy)
      _ = _ := by rw [U.norm_map]; dsimp only [δ, a, d]; ring

/-- The bounded-energy part contributes the defect of the upper insertion
alone. The upper tail costs the full radial defect on its actual image.
Their sum is the closed upper premise of the signed lower assembly. -/
theorem rareReturn_outgoing_closed_upper_of_split
    (R : RadialProduct.Data pack collision factors) {a : ℝ} (ha : R.M.B ≤ a)
    {v y : x.H.E} {Kmid Ktail : ℝ} (hy : Graph x.F.energy.operator v y) :
    let E := x.F.energy
    let U := R.upper.insert.run 1
    let hi := E.P (Ici (c.mass*R.M.B))
    let mid := E.P (Icc (c.mass*R.M.B) (c.mass*a))
    let tail := E.P (Ioi (c.mass*a))
    factors.radial (mid v) = U (mid v) → factors.radial (mid y) = U (mid y) →
    (Graph E.operator (mid v) (mid y) →
      ∃ e, Graph E.operator (U (mid v)) (U (mid y) + e) ∧ ‖e‖ ≤ Kmid) →
    (Graph E.operator (tail v) (tail y) →
      ∃ e, Graph E.operator (factors.radial (tail v)) (factors.radial (tail y) + e) ∧ ‖e‖ ≤ Ktail) →
    ∃ e, Graph E.operator (factors.radial (hi v)) (factors.radial (hi y) + e) ∧
      ‖e‖ ≤ Kmid + Ktail := by
  intro E U hi mid tail hPrefixV hPrefixY hMid hTail
  have hLe := mul_le_mul_of_nonneg_left ha (planck_pos c).le
  have hSplit (w : x.H.E) : mid w + tail w = hi w := by
    have hP : E.P (Iic (c.mass*a)) * hi = mid := by
      dsimp only [hi, mid]
      rw [← E.inter _ _ measurableSet_Iic measurableSet_Ici]
      congr 1
      ext e
      exact and_comm
    have hTail' : tail * hi = tail := by
      dsimp only [tail, hi]
      rw [← E.inter _ _ measurableSet_Ioi measurableSet_Ici,
        inter_eq_left.mpr (show Ioi (c.mass*a) ⊆ Ici (c.mass*R.M.B) from fun _ he => hLe.trans (le_of_lt he))]
    have h := response_projection_complement (x := x) (Iic (c.mass*a)) measurableSet_Iic (hi w)
    rw [compl_Iic] at h
    change (E.P (Iic (c.mass*a)) * hi) w + (tail * hi) w = hi w at h
    rwa [hP, hTail'] at h
  obtain ⟨em, hm, hmN⟩ := hMid (projectionGraph measurableSet_Icc freqMeas hy)
  obtain ⟨et, ht, htN⟩ := hTail (projectionGraph measurableSet_Ioi freqMeas hy)
  rw [← hPrefixV, ← hPrefixY] at hm
  have hGraph := graphMem.mpr (E.operator.graph.add_mem (graphMem.mp hm) (graphMem.mp ht))
  change Graph E.operator (factors.radial (mid v) + factors.radial (tail v))
    (factors.radial (mid y) + em + (factors.radial (tail y) + et)) at hGraph
  rw [← map_add, hSplit, show factors.radial (mid y) + em + (factors.radial (tail y) + et) =
    (factors.radial (mid y) + factors.radial (tail y)) + (em+et) by abel, ← map_add, hSplit] at hGraph
  exact ⟨em+et, hGraph, (norm_add_le _ _).trans (add_le_add hmN htN)⟩

private theorem delay_stage_linear_bound (W : Windows) :
    ∃ D ≥ (1 : ℝ), ∀ r ≥ 0, (W.stage r : ℝ) ≤ D*(1+r) := by
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp W.slow
  let D := 1 + (W.stage r₀ : ℝ)
  have hD : 1 ≤ D := by dsimp only [D]; linarith [Nat.cast_nonneg (α := ℝ) (W.stage r₀)]
  refine ⟨D, hD, fun r hr => ?_⟩
  by_cases h : r₀ ≤ r
  · have hl := Real.log_le_sub_one_of_pos (show 0 < 1+r by linarith)
    exact (show (W.stage r : ℝ) ≤ 1+r by linarith [hr₀ r h]).trans
      (le_mul_of_one_le_left (by linarith) hD)
  · have hle : (W.stage r : ℝ) ≤ W.stage r₀ := by exact_mod_cast W.increasing (le_of_not_ge h)
    exact (show (W.stage r : ℝ) ≤ D by dsimp only [D]; linarith).trans
      (le_mul_of_one_le_right (by linarith) (by linarith))

/-- On the same signed first-kick orbit as the registered lower theorem,
the entire reached closed upper column splits at the growing energy
cut `c.mass * L^(1/32)`. Its bounded part reaches the insertion directly.
The insertion defect on that part and the full radial defect on the
unbounded complement are the remaining applied estimates. -/
theorem rareReturn_outgoing_registered_upper_signed_of_split
    (radial : RadialProduct.Data pack collision factors) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (A : Shear c) (f : Amp) {d η : ℝ} (hη : 0 < η) (hη₁ : η < 1/2) :
    ∀ᶠ L : ℝ in atTop, ∀ R : ℝ, 1 ≤ R → R ≤ L^(1/100 : ℝ) →
      ∀ b s : ℝ, ∀ w y ePre : x.H.E,
        let E := x.F.energy
        let U := radial.upper.insert.run 1
        let V := (((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
          factors.binding).trans factors.placement).trans factors.regular)
        let u := rareReturnOutgoingFirstKickFrame A S f L b w
        let v := V (E.P (Ioi d) (x.F.free s u))
        let r := V (E.P (Ioi d) (x.F.free s y)) + ePre
        let hi := E.P (Ici (c.mass*radial.M.B))
        let mid := E.P (Icc (c.mass*radial.M.B) (c.mass*L^(1/32 : ℝ)))
        let tail := E.P (Ioi (c.mass*L^(1/32 : ℝ)))
        Graph E.operator v r →
        (∀ n, ∀ᵐ k ∂volume,
          (∃ i : Fin n, R*L^η/L < c.hbar * ‖k i‖) → S.wave n (hi v) k = 0) →
        (factors.radial (mid v) = U (mid v) ∧ factors.radial (mid r) = U (mid r)) ∧
        (∀ Kmid Ktail : ℝ,
          (Graph E.operator (mid v) (mid r) →
            ∃ e, Graph E.operator (U (mid v)) (U (mid r) + e) ∧ ‖e‖ ≤ Kmid) →
          (Graph E.operator (tail v) (tail r) →
            ∃ e, Graph E.operator (factors.radial (tail v)) (factors.radial (tail r) + e) ∧ ‖e‖ ≤ Ktail) →
          ∃ e, Graph E.operator (factors.radial (hi v)) (factors.radial (hi r) + e) ∧
            ‖e‖ ≤ Kmid + Ktail) := by
  obtain ⟨C, hC, hPrefix⟩ := rareReturn_outgoing_upper_bounded_prefix radial S hF
  obtain ⟨D, hD, hStage⟩ := delay_stage_linear_bound radial.d.windows
  let k := 2/radial.V.blocks.a
  let G := 2*D*(1+k)*k
  have hk : 0 ≤ k := div_nonneg (by norm_num) radial.upper.fit.region.a_pos.le
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hM := planck_pos c
  have hDecay : Tendsto (fun L : ℝ => L^(-(1/8) : ℝ)/c.mass) atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/8)).div_const c.mass
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/32)).eventually_ge_atTop radial.M.B,
    (hDecay.const_mul 8).eventually_lt_const (by simpa using radial.M.low),
    (hDecay.const_mul (C^2)).eventually_lt_const (by simpa using radial.d.windows.positive),
    (hDecay.const_mul G).eventually_lt_const (show G*0 < 1 by simp)] with
    L hL hEdge hFloor hSmall hGuard
  intro R hR hRup b s w y ePre E U V u v r hi mid tail hPre hSoft
  let B := R*L^η/L
  let a := L^(1/32 : ℝ)
  have hL₀ := zero_lt_one.trans_le hL
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hBa : B ≤ L^(-(1/4) : ℝ) := calc
    _ ≤ (L^(1/100 : ℝ)*L^η)/L := by dsimp only [B]; gcongr
    _ = L^(1/100+η-1 : ℝ) := by
      rw [← Real.rpow_add hL₀]
      conv_lhs => arg 2; rw [← Real.rpow_one L]
      rw [← Real.rpow_sub hL₀]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have ha : 1 ≤ a := by
    rw [← Real.rpow_zero L]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hExp : a^4 * B ≤ L^(-(1/8) : ℝ) := calc
    _ ≤ a^4 * L^(-(1/4) : ℝ) := by gcongr
    _ = _ := by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le, ← Real.rpow_add hL₀]
      norm_num
  have hPrice : a^4 * (B/c.mass) ≤ L^(-(1/8) : ℝ)/c.mass := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hExp hM.le
  have hBase : B/c.mass ≤ a^4 * (B/c.mass) :=
    le_mul_of_one_le_left (div_nonneg hB hM.le) (one_le_pow₀ ha)
  have hFloor' : 8*(B/c.mass) < radial.M.B := by
    simpa only [mul_zero] using (mul_le_mul_of_nonneg_left (hBase.trans hPrice) (by norm_num : (0:ℝ) ≤ 8)).trans_lt hFloor
  have hSmall' : (C^2*a^4)*(B/c.mass) < radial.d.windows.high := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hPrice (sq_nonneg _)).trans_lt hSmall
  have hArg : 2*a/radial.V.blocks.a = k*a := by dsimp only [k]; ring
  have hGuard' : 2*(radial.d.windows.stage (2*a/radial.V.blocks.a) : ℝ)*
      (2*a/radial.V.blocks.a)*(B/c.mass) ≤ 1 := by
    rw [hArg]
    have hStage' : (radial.d.windows.stage (k*a) : ℝ) ≤ D*((1+k)*a) :=
      (hStage _ (mul_nonneg hk (zero_le_one.trans ha))).trans (by gcongr; linarith)
    calc
      _ ≤ 2*(D*((1+k)*a))*(k*a)*(B/c.mass) := by gcongr
      _ = G*(a^2*(B/c.mass)) := by dsimp only [G]; ring
      _ ≤ G*(a^4*(B/c.mass)) := by gcongr; norm_num
      _ ≤ _ := (mul_le_mul_of_nonneg_left hPrice hG).trans hGuard.le
  have hMidHi (z : x.H.E) : mid (hi z) = mid z := by
    change (mid * hi) z = mid z
    dsimp only [mid, hi]
    rw [← E.inter _ _ measurableSet_Icc measurableSet_Ici,
      inter_eq_left.mpr (show Icc (c.mass*radial.M.B) (c.mass*a) ⊆ Ici (c.mass*radial.M.B)
        from fun _ he => he.1)]
  have hp := hPrefix hB hFloor' hSmall' hGuard'
    (projectionGraph measurableSet_Ici freqMeas hPre) hSoft
  change factors.radial (mid (hi v)) = U (mid (hi v)) ∧
    factors.radial (mid (hi r)) = U (mid (hi r)) at hp
  rw [hMidHi, hMidHi] at hp
  exact ⟨hp, fun _ _ => rareReturn_outgoing_closed_upper_of_split radial hEdge hPre hp.1 hp.2⟩

end QG.Scalar.Fields
