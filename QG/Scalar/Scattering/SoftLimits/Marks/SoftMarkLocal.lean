import QG.Scalar.Scattering.DatedPackets.DatedFlightLocality
import QG.Scalar.Scattering.Trees.Expansion.FastTreeWalk

/-! Propagation of a low momentum leg through the physical cubic kernels and walks. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

/-- A nonzero vertex with one leg at most `a ^ p` has every leg at most
`a ^ q` for sufficiently small positive `a`. -/
theorem FastTreeVertex.locality (c : Constants) (D : RareGapCut)
    (hstage : ∀ n : ℕ, (3 : ℝ) ≤ D.stage ((2 : ℝ) ^ (D.first + n)) ∧
      (D.stage ((2 : ℝ) ^ (D.first + n)) : ℝ) ≤ 1 + Real.log (1 + (2 : ℝ) ^ (D.first + n)))
    {p q : ℝ} (hq : 0 < q) (hqp : q < p) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ (V : FastTreeVertex) (j : ℕ) (x y d : Component)
      (z : Space3 × Space3) (i l : Fin 3),
      V.kernel c (lateShear c).cut D j x y d z ≠ 0 →
      ‖planeTriple z i‖ ≤ a ^ p → ‖planeTriple z l‖ ≤ a ^ q := by
  have hp := hq.trans hqp
  let ε : ℝ := 1 - q / p
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one hp).mpr hqp)
  have haPos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have hL : Tendsto (fun a : ℝ => (a ^ p)⁻¹) (𝓝[>] 0) atTop := by
    refine Tendsto.congr' ?_ (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hp))
    filter_upwards [haPos] with a ha
    exact Real.rpow_neg ha.le p
  filter_upwards [haPos,
    hL.eventually (datedFlight_cutoff_local (lateShear c).cut hε),
    hL.eventually (datedFlight_gap_local (lateShear c).cut D hstage hε)] with a ha hs hg
  have hscale : ((a ^ p)⁻¹) ^ (-1 + ε) = a ^ q := by
    rw [← Real.rpow_neg ha.le, ← Real.rpow_mul ha.le]
    congr 1
    calc
      -p * (-1 + ε) = q / p * p := by dsimp [ε]; ring
      _ = q := div_mul_cancel₀ q hp.ne'
  intro V j x y d z i l hK hi
  have hi' : ‖planeTriple z i‖ ≤ 1 / (a ^ p)⁻¹ := by
    simpa only [one_div, inv_inv] using hi
  rw [← hscale]
  cases V with
  | shear =>
    apply hs (planeTriple z) i l _ hi'
    intro hz
    apply hK
    simp only [FastTreeVertex.kernel, FastTreeVertex.value, rareShearFilter, inv_one, one_smul,
      hz, Complex.ofReal_zero, zero_mul]
  | gap I =>
    have hsum : (∑ n ∈ I j, rareReturn_gapShell (lateShear c).cut D n z) ≠ 0 := by
      intro hz
      apply hK
      simp only [FastTreeVertex.kernel, FastTreeVertex.value, fastTreeFilter, one_smul,
        hz, Complex.ofReal_zero, zero_mul]
    obtain ⟨n, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    exact hg n z i l hn hi'

private theorem softMarkLocal_parent_norm (z : Space3 × Space3) :
    ‖planeTriple z 2‖ = ‖z.1 + z.2‖ := by
  change ‖-z.1 - z.2‖ = ‖z.1 + z.2‖
  rw [show -z.1 - z.2 = -(z.1 + z.2) by abel, norm_neg]

/-- For each fixed input index, a finite walk preserves a low leg almost everywhere.
For sufficiently small positive scales, the output threshold can use any
positive exponent strictly below the input exponent. -/
theorem FastTreeWalk.low_leg {ι : Type} {c : Constants} {D : RareGapCut} {n m d : ℕ}
    {u : ℕ → ι → Sector n} {v : ℕ → ι → Sector m} (h : FastTreeWalk c D u d v)
    (hstage : ∀ n : ℕ, (3 : ℝ) ≤ D.stage ((2 : ℝ) ^ (D.first + n)) ∧
      (D.stage ((2 : ℝ) ^ (D.first + n)) : ℝ) ≤ 1 + Real.log (1 + (2 : ℝ) ^ (D.first + n)))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) {p q : ℝ} (hq : 0 < q) (hqp : q < p)
    (b : ι) (hu : ∀ᶠ j in atTop, ∀ᵐ k : Shell n ∂volume,
      u j b k ≠ 0 → ∃ i : Fin n, ‖k i‖ ≤ a j ^ p) :
    ∀ᶠ j in atTop, ∀ᵐ k : Shell m ∂volume, v j b k ≠ 0 → ∃ i : Fin m, ‖k i‖ ≤ a j ^ q := by
  classical
  have haPos : ∀ᶠ j in atTop, 0 < a j := ha.eventually self_mem_nhdsWithin
  have haOne : ∀ᶠ j in atTop, a j ≤ 1 :=
    ((tendsto_nhdsWithin_iff.mp ha).1.eventually (gt_mem_nhds zero_lt_one)).mono
      fun _ hj => hj.le
  induction h generalizing q with
  | start =>
    filter_upwards [hu, haPos, haOne] with j hj hjPos hjOne
    filter_upwards [hj] with k hk hne
    obtain ⟨i, hi⟩ := hk hne
    exact ⟨i, hi.trans (Real.rpow_le_rpow_of_exponent_ge hjPos hjOne hqp.le)⟩
  | zero =>
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ hne => (hne rfl).elim
  | @add m d v w _ _ ih ih' =>
    filter_upwards [ih hq hqp, ih' hq hqp] with j hj hj'
    filter_upwards [hj, hj'] with k hk hk' hne
    by_cases hv : v j b k = 0
    · apply hk'
      simpa only [Pi.add_apply, hv, zero_add] using hne
    · exact hk hv
  | spin _ s ih =>
    filter_upwards [ih hq hqp] with j hj
    filter_upwards [hj] with k hk hne
    apply hk
    intro hv
    apply hne
    funext i
    simp only [fastTreeSpin, hv, Pi.zero_apply, mul_zero]
  | perm _ σ ih =>
    filter_upwards [ih hq hqp] with j hj
    filter_upwards [(shell_perm_preserving σ).quasiMeasurePreserving.ae hj] with k hk hne
    obtain ⟨i, hi⟩ := hk (by
      intro hv
      apply hne
      funext s
      simp only [fastTreePerm, hv, Pi.zero_apply])
    exact ⟨σ i, hi⟩
  | @split m d v _ V ih =>
    let r := (p + q) / 2
    have hqr : q < r := by dsimp [r]; linarith
    have hrp : r < p := by dsimp [r]; linarith
    filter_upwards [ih (hq.trans hqr) hrp,
      ha.eventually (FastTreeVertex.locality c D hstage hq hqr), haPos, haOne]
      with j hj hlocal hjPos hjOne
    filter_upwards [(fastTreeIncident_quasi m).ae hj] with k hk hne
    have hs : ∃ i, fastTreeSplit (V.kernel c (lateShear c).cut D j) (v j b) k i ≠ 0 := by
      by_contra! hz
      exact hne (funext hz)
    obtain ⟨i, hi⟩ := hs
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
      simpa only [fastTreeSplit] using hi)
    obtain ⟨l, hl⟩ := hk (by
      intro hv
      exact hx (by simp only [hv, Pi.zero_apply, mul_zero]))
    induction l using Fin.cases with
    | zero =>
      refine ⟨0, ?_⟩
      apply hlocal V j (i 0) (i 1) x (k 0, k 1) 2 0 (left_ne_zero_of_mul hx)
      simpa only [softMarkLocal_parent_norm, fastTreeIncident, Fin.cons_zero] using hl
    | succ l =>
      exact ⟨l.succ.succ, hl.trans (Real.rpow_le_rpow_of_exponent_ge hjPos hjOne hqr.le)⟩
  | @join m d v _ V ih =>
    let r := (p + q) / 2
    have hqr : q < r := by dsimp [r]; linarith
    have hrp : r < p := by dsimp [r]; linarith
    filter_upwards [ih (hq.trans hqr) hrp,
      ha.eventually (FastTreeVertex.locality c D hstage hq hqr), haPos, haOne]
      with j hj hlocal hjPos hjOne
    have hchart := (fastTreeChart_preserving m).symm (fastTreeChart m)
    have hpull : ∀ᵐ z : Shell (m+1) × Space3 ∂((volume : Measure (Shell (m+1))).prod volume),
        v j b (fastTreeDaughters z.1 z.2) ≠ 0 →
        ∃ i : Fin (m+2), ‖fastTreeDaughters z.1 z.2 i‖ ≤ a j ^ r := by
      rw [← Measure.volume_eq_prod]
      simpa only [fastTreeChart_symm] using hchart.quasiMeasurePreserving.ae hj
    filter_upwards [Measure.ae_ae_of_ae_prod hpull] with k hk hne
    by_contra hlarge
    apply hne
    funext i
    have hz (x y : Component) :
        (∫ t : Space3, conj (V.kernel c (lateShear c).cut D j x y (i 0) (t, k 0 - t)) *
          v j b (fastTreeDaughters k t) (Fin.cons x (Fin.cons y (Fin.tail i)))) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hk] with t ht
      by_cases hK : V.kernel c (lateShear c).cut D j x y (i 0) (t, k 0 - t) = 0
      · simp only [hK, map_zero, zero_mul, Pi.zero_apply]
      have hv : v j b (fastTreeDaughters k t) = 0 := by
        by_contra hv
        obtain ⟨l, hl⟩ := ht hv
        apply hlarge
        have hparent (s : Fin 3) (hs : ‖planeTriple (t, k 0 - t) s‖ ≤ a j ^ r) :
            ‖k 0‖ ≤ a j ^ q := by
          have hh := hlocal V j x y (i 0) (t, k 0 - t) s 2 hK hs
          simpa only [softMarkLocal_parent_norm, add_sub_cancel, Prod.fst, Prod.snd] using hh
        induction l using Fin.cases with
        | zero => exact ⟨0, hparent 0 hl⟩
        | succ l =>
          induction l using Fin.cases with
          | zero => exact ⟨0, hparent 1 hl⟩
          | succ l =>
            exact ⟨l.succ, hl.trans (Real.rpow_le_rpow_of_exponent_ge hjPos hjOne hqr.le)⟩
      simp only [hv, Pi.zero_apply, mul_zero]
    simp only [fastTreeJoin, hz, Finset.sum_const_zero, Pi.zero_apply]
  | congr _ he ih =>
    filter_upwards [ih hq hqp] with j hj
    filter_upwards [hj, he j b] with k hk heq hne
    exact hk (heq ▸ hne)

end QG.Scalar.Scattering
