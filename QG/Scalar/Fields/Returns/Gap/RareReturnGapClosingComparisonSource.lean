import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonWait

/-! Signed Duhamel transfer after subtraction of a transported source. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private undilate_free from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private response_stone_group response_stone_continuous response_moving_clock_deriv
  from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
open private response_uniform_cuts_graph from QG.Scalar.Fields.Probes.Moments.ResponseWeightedClockComparison
open private orbit_graph group_zero from QG.Boson.Propagation

variable {c : Constants} {x : Realized c}

/-- Subtract a source primitive from the installed wait difference. The
local error is the difference of the generator commutator and the source
in the comoving output frame, at the original signed flight dates. The
primitive's derivative retains the exact conversion `-L*T/ℏ`. Its
endpoint contribution may be large. Only the residual is norm-bounded. -/
theorem rareReturn_closing_wait_graph_subtract_source (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {L : ℝ} (hL : 0 < L) (T p : ℝ) {v v' : x.H.E}
    (hv : Graph x.F.energy.operator v v') {M : ℝ} (hM : 0 ≤ M)
    (source primitive : ℝ → x.H.E) :
    let t := L*T
    let U := x.J.trans x.energyMap
    let D := (x.F.scaling L).symm
    (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt primitive ((-t / c.hbar) • (Complex.I • source s)) s) →
    (∀ s ∈ Icc (0 : ℝ) 1, ∃ a : x.H.E,
      Graph x.F.energy.operator (U (x.F.free (t*s) v)) a ∧
      x.F.energy.graphBound p
        (x.F.free (T-T*s) (D (a - U (x.F.free (t*s) v'))) - source s) M) →
    x.F.energy.graphBound p
      (D (x.F.free t (U v) - U (x.F.free t v)) - (primitive 1 - primitive 0))
      (|t| / c.hbar * M) := by
  intro t U D hPrim hGap
  let τ := -t / c.hbar
  let W (a : ℝ) := unitaryPhase x.F.energy (waveBB a)
    (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hW : Stone x.F.energy W := stoneOfGroup _ fun _ _ => rfl
  have hFlight (a : ℝ) (u : x.H.E) : W a u = x.F.free (-c.hbar * a) u := by
    change x.F.energy.bounded (wave a) u = x.F.energy.bounded (forward c.hbar (-c.hbar * a)) u
    rw [waveForward c.quantum]
    congr 2
    field_simp [c.quantum.ne']
  have hTime (s : ℝ) : -c.hbar * (τ*s) = t*s := by dsimp only [τ]; field_simp [c.quantum.ne']
  have hEnd : -c.hbar * τ = t := by simpa only [mul_one] using hTime 1
  have hRest (s : ℝ) : -c.hbar * (τ - τ*s) = L*(T-T*s) := by
    rw [mul_sub, hEnd, hTime]
    dsimp only [t]
    ring
  let F (s : ℝ) := W (τ - τ*s) (U (W (τ*s) v))
  let Z (s : ℝ) := -D (F s) - primitive s
  have hDeriv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ∃ r,
      HasDerivAt Z (τ • (Complex.I • r)) s ∧ x.F.energy.graphBound p r M := by
    obtain ⟨a, ha, hNorm⟩ := hGap s hs
    have ha' : Graph x.F.energy.operator (U (W (τ*s) v)) a := by rwa [hFlight, hTime]
    have hLin : HasDerivAt (fun q : ℝ => τ * q) τ s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul τ
    have hLin' : HasDerivAt (fun q : ℝ => τ - τ*q) (-τ) s := hLin.const_sub τ
    have hInner := (orbit_graph hW (response_stone_group hW) hv (τ*s)).1.scomp s hLin
    have hMovedInner := Cutoffs.fixedDerivative (unitaryOp U) hInner
    have hOuter := (orbit_graph hW (response_stone_group hW) ha' (τ-τ*s)).1.scomp s hLin'
    have hCont (u : x.H.E) : ContinuousAt (fun q => W (τ-τ*q) u) s :=
      ((response_stone_continuous hW u).comp (by fun_prop)).continuousAt
    have hD := response_moving_clock_deriv (fun q => W (τ-τ*q)) hCont hMovedInner hOuter
    let e := U (W (τ*s) v') - a
    have hDF : HasDerivAt F (τ • (Complex.I • W (τ-τ*s) e)) s := by
      change HasDerivAt F ((-τ) • (Complex.I • W (τ-τ*s) a) +
         W (τ-τ*s) (U (τ • (Complex.I • W (τ*s) v')))) s at hD
      convert hD using 1
      dsimp only [e]
      rw [map_real_smul U U.continuous, map_real_smul (W _) (W _).continuous,
        map_smul, map_smul, map_sub, smul_sub, smul_sub, neg_smul]
      abel
    have hDZ := (Cutoffs.fixedDerivative (unitaryOp D) hDF).neg.sub (hPrim s hs)
    let r := D (W (τ-τ*s) (-e)) - source s
    refine ⟨r, ?_, ?_⟩
    · change HasDerivAt Z (-(D (τ • (Complex.I • W (τ-τ*s) e))) -
        τ • (Complex.I • source s)) s at hDZ
      convert hDZ using 1
      dsimp only [r]
      rw [map_neg, map_neg, smul_sub, smul_sub, smul_neg, smul_neg,
        map_real_smul D D.continuous, map_smul]
    · have hm : D (W (τ-τ*s) (-e)) = x.F.free (T-T*s)
          (D (a - U (x.F.free (t*s) v'))) := by
        rw [hFlight, hRest]
        change D (x.F.free (L*(T-T*s)) (-(U (W (τ*s) v') - a))) = _
        rw [hFlight, hTime, neg_sub]
        exact undilate_free S hF hL (T-T*s) _
      change x.F.energy.graphBound p (D (W (τ-τ*s) (-e)) - source s) M
      rwa [hm]
  have hEndpoint : Z 1 - Z 0 =
      D (x.F.free t (U v) - U (x.F.free t v)) - (primitive 1 - primitive 0) := by
    simp only [Z, F, mul_one, mul_zero, sub_self, sub_zero,
      group_zero (response_stone_group hW), hFlight τ, hEnd, map_sub]
    abel
  rw [← hEndpoint]
  apply response_uniform_cuts_graph x.F.energy (powerMeas p) _
    (mul_nonneg (div_nonneg (abs_nonneg _) c.quantum.le) hM)
  intro n
  let P := x.F.energy.bounded (cut (powerSymbol p) n)
  have hP (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∃ r, HasDerivAt (fun q => P (Z q)) r s ∧ ‖r‖ ≤ (|t| / c.hbar) * M := by
    obtain ⟨r, hd, y, hy, hn⟩ := hDeriv s hs
    have hProj : ‖P r‖ ≤ M := by
      dsimp only [P]
      rw [(graphBandIff x.F.energy (powerMeas p)).mp hy n, ← boundedInd x.F.energy (bandMeas (powerMeas p) n)]
      have hNorm : ‖x.F.energy.bounded (ind (band (powerSymbol p) n))‖ ≤ 1 :=
        boundedNorm _ (indBB (bandMeas (powerMeas p) n)) zero_le_one (fun e => by
          by_cases he : e ∈ band (powerSymbol p) n <;> simp [ind, he])
      exact ((x.F.energy.bounded _).le_of_opNorm_le hNorm y).trans (by simpa only [one_mul] using hn)
    refine ⟨P (τ • (Complex.I • r)), (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hd, ?_⟩
    rw [map_real_smul P P.continuous, map_smul, norm_smul, Real.norm_eq_abs, norm_smul,
      Complex.norm_I, one_mul, show |τ| = |t| / c.hbar by simp only [τ, abs_div, abs_neg, abs_of_pos c.quantum]]
    exact mul_le_mul_of_nonneg_left hProj (div_nonneg (abs_nonneg _) c.quantum.le)
  rw [show x.F.energy.bounded (cut (powerSymbol p) n) (Z 1 - Z 0) = P (Z 1) - P (Z 0) from map_sub P _ _]
  exact norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f' := deriv (fun q => P (Z q)))
    (fun s hs => (hP s hs).choose_spec.1.deriv ▸ (hP s hs).choose_spec.1.hasDerivWithinAt)
    (fun s hs => by
      obtain ⟨r, hd, hn⟩ := hP s (Ico_subset_Icc_self hs)
      rwa [hd.deriv])

end QG.Scalar.Fields
