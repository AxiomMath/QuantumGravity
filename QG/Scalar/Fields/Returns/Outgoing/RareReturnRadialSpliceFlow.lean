import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceColumn
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftTranslate
import QG.Scalar.Scattering.LowerClock.LowerClockInsertionGraph
import Mathlib.Analysis.Calculus.MeanValue

/-! The signed orbit of the installed lower splice and its fixed-count Hilbert price. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields
open ScalarModel Recognition Scattering Canonical RadialGroup LogMass

open private lowerClock_flow_difference_in_low lowerClock_gate_in_low
  from QG.Scalar.Scattering.LowerClock.LowerClockInsertionGraph
open private hardShiftHomogeneousGraph_of_cut from QG.Scalar.Scattering.Shifts.HardShiftReverseEnergy
open private lowerClock_free_finiteCount lowerClock_free_boundedEnergy
  from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds
open private free_cancel from QG.Scalar.Scattering.Radial.RadialTranslateComposition
open private fock_graph_bounded from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
open private lowerClock_free_zero from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ} {w : ℕ → Option ℝ} {full : Bool}

private theorem rareReturn_flow_derivative_at (F : Flow x) {u y : x.H.E}
    (hy : HasDerivAt (fun t => F.run t u) y 0) (s : ℝ) :
    HasDerivAt (fun t => F.run t u) (F.run s y) s := by
  have h₀ := ((unitaryOp (F.run s)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hy
  change HasDerivAt (fun t => F.run s (F.run t u)) (F.run s y) 0 at h₀
  have h₁ : HasDerivAt (fun t => F.run (s+t) u) (F.run s y) (s-s) := by
    rw [sub_self]
    simpa only [F.group] using h₀
  have h₂ := h₁.comp_sub_const s s
  convert h₂ using 1
  ext t
  congr 2
  ring

private theorem rareReturn_flow_displacement_le (F : Flow x) {u y : x.H.E}
    (hy : HasDerivAt (fun t => F.run t u) y 0) (s : ℝ) :
    ‖F.run s u - u‖ ≤ |s| * ‖y‖ := by
  have hd (r : ℝ) := rareReturn_flow_derivative_at F hy r
  have hMean := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun r _ => (hd r).differentiableAt) (C := ‖y‖)
    (fun r _ => by rw [(hd r).deriv, (F.run r).norm_map]) (mem_univ 0) (mem_univ s)
  simpa only [F.zero, sub_zero, Real.norm_eq_abs, mul_comm ‖y‖] using hMean

private theorem rareReturn_insert_displacement_in_low (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (g : GeneratorLaw p A full) (T : Carrier x ϑ w) (F : Flow x)
    (hF : F.entries (LowerClock.splice p A ϑ d B T.op)) (s : ℝ) (u : x.H.E) :
    LowerClock.low x B (F.run s u - u) = F.run s u - u := by
  apply lowerClock_flow_difference_in_low F B _ s u
  intro v hv y hy
  let z : collisionCoreSubmodule x := ⟨v, hv⟩
  rw [hy.unique (rareReturn_lowerClock_insert_derivative G hA hS hrows g T F hF z)]
  have hG := DFunLike.congr_fun G.compressed v
  change LowerClock.gate x B (G.op (LowerClock.gate x B v)) = G.op v at hG
  have hlow : LowerClock.low x B (G.op v) = G.op v := by
    rw [← hG, lowerClock_gate_in_low]
  change LowerClock.low x B
      (LowerClock.totalAction g T B z + (G.op v - LowerClock.gate x B _)) = _
  rw [map_add, map_sub, lowerClock_totalAction_low, hlow, lowerClock_gate_in_low]
  rfl

/-- The actual signed insertion has the fixed-count Hilbert price, uniformly
under every free conjugation. The homogeneous bound here uses the fixed
installed upper energy ceiling. -/
theorem rareReturn_lowerClock_insert_fixedCount (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (g : GeneratorLaw p A full) (T : Carrier x ϑ w)
    (hscreen : OccupationRadialRestScreen x ϑ w) (F : Flow x)
    (hF : F.entries (LowerClock.splice p A ϑ d B T.op))
    {δ C q : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hsmall : LowerClockSmallGraph x δ C) (N : ℕ) :
    ∃ η > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ {h : ℝ}, h ∈ Ioc 0 η →
      ∀ {u : x.H.E}, boundedEnergy x h u → finiteCount x N u → ∀ (t s : ℝ),
        let v := x.F.free (-s) (F.run t (x.F.free s u)) - u
        let R := |t| * (M * h * (1 + |Real.log h|)^6 * ‖u‖)
        ‖v‖ ≤ R ∧ ∃ z, Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) v z ∧
          ‖z‖ ≤ B^q * R := by
  obtain ⟨η, hη, M, hM, hbound⟩ := rareReturn_lowerClock_spliceColumn G hA hS hrows
    g T hscreen hδ hC hq hsmall N
  refine ⟨η, hη, M, hM, ?_⟩
  intro h hh u hu hN t s v R
  have hE := lowerClock_free_boundedEnergy s hu
  have hCount := lowerClock_free_finiteCount s hN
  let a : collisionCoreSubmodule x := ⟨x.F.free s u, N, h, hE, hCount⟩
  have ha := (hbound hh a hE hCount).2.1
  have hy := rareReturn_lowerClock_insert_derivative G hA hS hrows g T F hF a
  let v₀ := F.run t (x.F.free s u) - x.F.free s u
  have hV : ‖v₀‖ ≤ R := by
    refine (rareReturn_flow_displacement_le F hy t).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    simpa only [a, free_norm, R] using ha
  have hl : LowerClock.low x B v₀ = v₀ :=
    rareReturn_insert_displacement_in_low G hA hS hrows g T F hF t _
  have hB : boundedEnergy x B v₀ := hl ▸ LowerClock.low_boundedEnergy B v₀
  obtain ⟨z, hz, hzn⟩ := hardShiftHomogeneousGraph_of_cut G.energy.1.le hq hB
  have hf : x.F.free (-s) (x.F.free s u) = u := by
    simpa only [neg_neg] using free_cancel x (-s) u
  have hv : v = x.F.free (-s) v₀ := by dsimp only [v, v₀]; rw [map_sub, hf]
  rw [hv]
  refine ⟨by simpa only [free_norm] using hV, x.F.free (-s) z, ?_, ?_⟩
  · exact fock_graph_bounded x.F (radialFockEnergySymbol_measurable 0 q) (forwardBB c.hbar (-s)) hz
  · rw [free_norm]
    exact hzn.trans (mul_le_mul_of_nonneg_left hV (Real.rpow_nonneg G.energy.1.le _))

/-- At fixed input count both signs of the complete lower product have the
order-zero Hilbert price, with separate uniformity in the lab free time. -/
theorem rareReturn_lowerClock_product_fixedCount_hilbert
    (R : LowerClock.Data p A ϑ d B) (G : LowerClockGatedOperator p A ϑ d B)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (g : GeneratorLaw p A full)
    (hscreen : OccupationRadialRestScreen x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))))
    (hB : 0 < B) (hBhalf : B ≤ c.mass/2) (hR : R.shifts = hardShiftData c hB hBhalf)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hsmall : LowerClockSmallGraph x δ C) (N : ℕ) :
    ∃ η > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ {h : ℝ}, h ∈ Ioc 0 η →
      ∀ {u : x.H.E}, boundedEnergy x h u → finiteCount x N u → ∀ (s : ℝ) (inv : Bool),
        let U := if inv then R.apply.symm else R.apply
        ‖x.F.free (-s) (U (x.F.free s u)) - u‖ ≤ M * h * (1 + |Real.log h|)^6 * ‖u‖ := by
  have hmass := planck_pos c
  obtain ⟨η, hη, M₀, hM₀, hinsert⟩ := rareReturn_lowerClock_insert_fixedCount G hA hS hrows
    g R.total hscreen R.insert R.lifted hδ hC (by norm_num : (0 : ℝ) ≤ 0) hsmall N
  obtain ⟨M₁, hM₁, hshift⟩ := rareReturn_hardShift_installed_translate R hB hBhalf hR
    (by norm_num : (0 : ℝ) ≤ 0) N
  let D := 1 + |Real.log c.mass|
  refine ⟨min η (c.mass/2), lt_min hη (by positivity), M₀ + M₁*D, by positivity, ?_⟩
  intro h hh u hu hCount s inv U
  let v := x.F.free s u
  have hv := lowerClock_free_boundedEnergy s hu
  have hvCount := lowerClock_free_finiteCount s hCount
  have hη' : h ∈ Ioc 0 η := ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
  have hhalf : 2*h ≤ c.mass := by linarith [hh.2.trans (min_le_right η (c.mass/2))]
  have h₀ : ‖R.insert.run 1 v - v‖ ≤ M₀ * h * (1 + |Real.log h|)^6 * ‖v‖ := by
    simpa only [neg_zero, lowerClock_free_zero, one_apply_eq_self, abs_one, one_mul] using
      (hinsert hη' hv hvCount 1 0).1
  have h₁ : ‖R.shift.run 1 v - v‖ ≤ M₁ * h * (1 + |Real.log (h/c.mass)|) * ‖v‖ := by
    simpa only [neg_zero, lowerClock_free_zero, one_apply_eq_self] using
      (hshift hh.1 hhalf (by norm_num : |(1 : ℝ)| ≤ 1) 0 hv hvCount).1
  let L := 1 + |Real.log h|
  have hL : 1 ≤ L := le_add_of_nonneg_right (abs_nonneg _)
  have hlog : 1 + |Real.log (h/c.mass)| ≤ D * L^6 := by
    have hhlog : 1 + |Real.log (h/c.mass)| ≤ D * L := by
      rw [Real.log_div hh.1.ne' hmass.ne']
      dsimp only [D, L]
      nlinarith [abs_sub (Real.log h) (Real.log c.mass),
        mul_nonneg (abs_nonneg (Real.log c.mass)) (abs_nonneg (Real.log h))]
    exact hhlog.trans (mul_le_mul_of_nonneg_left
      (by simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 6)) (by positivity))
  have h₁' : ‖R.shift.run 1 v - v‖ ≤ (M₁*D) * h * L^6 * ‖v‖ := by
    refine h₁.trans ?_
    calc
      _ ≤ M₁ * h * (D * L^6) * ‖v‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog (mul_nonneg hM₁ hh.1.le)) (norm_nonneg _)
      _ = _ := by ring
  have hprod : ‖R.apply v - v‖ ≤ (M₀ + M₁*D) * h * L^6 * ‖v‖ := by
    calc
      _ ≤ ‖R.insert.run 1 (R.shift.run 1 v) - R.insert.run 1 v‖ + ‖R.insert.run 1 v - v‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖R.shift.run 1 v - v‖ + ‖R.insert.run 1 v - v‖ := by
        rw [← map_sub, (R.insert.run 1).norm_map]
      _ ≤ (M₁*D) * h * L^6 * ‖v‖ + M₀ * h * L^6 * ‖v‖ := add_le_add h₁' h₀
      _ = _ := by ring
  have hnorm : ‖U v - v‖ = ‖R.apply v - v‖ := by
    cases inv
    · rfl
    · change ‖R.apply.symm v - v‖ = ‖R.apply v - v‖
      rw [← (R.apply.norm_map (R.apply.symm v - v)), map_sub, R.apply.apply_symm_apply, norm_sub_rev]
  have hf : x.F.free (-s) v = u := by
    simpa only [v, neg_neg] using free_cancel x (-s) u
  change ‖x.F.free (-s) (U v) - u‖ ≤ (M₀ + M₁*D) * h * L^6 * ‖u‖
  rw [← hf, ← map_sub, free_norm, hnorm]
  simpa only [v, free_norm] using hprod

end QG.Scalar.Fields
