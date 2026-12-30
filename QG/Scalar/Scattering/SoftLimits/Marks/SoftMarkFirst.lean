import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkLower
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkInsert
import QG.Scalar.Scattering.Shifts.SoftShiftMiss

/-! The first-weight mixed pairings at the two independent lower dates. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical Fields Recognition RadialRegistration

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : RadialDelay.Windows} {start : ℝ}
    {S : Sectors x.H} {a : ℕ → ℝ} {K H : ℝ}

private theorem softMarkFirst_soft_sharp {n : ℕ} {r : ℝ} {v : x.H.E}
    (h : DatedSoftLayer x S n 0 r K v) (hF : x.F = S.fock c.hbar) :
    x.F.number.P {(n : ℝ)} v = v := by
  rw [hF]
  change orderedCount S n v = v
  have hsum := orderedLow_sum S h.degree.low
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega))] at hsum
  · exact hsum
  · intro m _ hmn
    by_contra hn
    have hm := h.degree m hn
    omega

/-- The first-weight mixed pairings tend to zero at the cubic normalization
under the diagonal insertion bounds and the shift-power exclusions. -/
theorem RadialRegistration.Calibrated.lower_mixed_first (h : Calibrated p A f W start)
    (R : RadialProduct.Data p A f) (hp : LowerClockPrescription R.low)
    (gain : LowerGainOrdinaryRows p A) (hF : x.F = S.fock c.hbar)
    (ha : Tendsto a atTop (𝓝[>] 0)) (t s : ℕ → ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (U V : ℕ → ℕ → x.H.E)
    (hu : ∀ᶠ l in atTop, ∀ i ≤ 3, DatedHardLayer x S 2 i (a l) K (U l i))
    (hv : ∀ᶠ l in atTop, ∀ j ≤ 3, DatedSoftLayer x S 3 j (a l) H (V l j))
    (hdiag : ∃ C ≥ (0:ℝ), ∀ᶠ l in atTop, ∀ (n : ℕ), n ≤ 1 →
      ∀ {u v : x.H.E}, boundedEnergy x (datedBudget (a l)^5) u →
      boundedEnergy x (datedBudget (a l)^5) v →
      x.F.number.P {((2+n : ℕ) : ℝ)} u = u → x.F.number.P {((2+n : ℕ) : ℝ)} v = v →
      datedLegFloor S (a l ^ 4) u = u → datedLegFloor S (a l ^ 4) v = 0 →
      FastFlowSmallPair R.low.insert (C*datedBudget (a l)^12*‖u‖*‖v‖) u v)
    (hmiss : ∀ᶠ l in atTop,
      let J := delayFreeConjugate x (hardShiftGatedSkew (x := x) R.low.shifts.small.1 hp.half)
      ∀ t s : ℝ, ∀ i j : ℕ, i+j ≤ 3 →
        ⟪(J s ^ j) (V l 0),(J t ^ i) (orderedCount S 3 (U l 1))⟫_ℂ = 0 ∧
        ∀ m : ℕ, ⟪(J s ^ j) (orderedCount S m (V l 1)), (J t ^ i) (U l 0)⟫_ℂ = 0) :
    let X := fun l i => datedLower R.low (t l) (U l i)
    let Y := fun l j => datedLower R.low (s l) (V l j)
    Tendsto (fun l => (⟪Y l 0,X l 1⟫_ℂ + ⟪Y l 1,X l 0⟫_ℂ) / (a l : ℂ)^3) atTop (𝓝 0) := by
  intro X Y
  obtain ⟨D, hD, hdiag⟩ := hdiag
  obtain ⟨ηi, hηi, I, hI, hinsert⟩ := softMark_insert R.low hp h.core h.generator gain 3
  obtain ⟨ηc, hηc, _, _, hcol⟩ := fastInsertion_column_count R.low hp h.core h.generator gain 3
  obtain ⟨ηf, hηf, F, hFbound, hfour⟩ := datedInsertion_two_four R.low hp h.core h.generator gain
  obtain ⟨M, hM, hshift⟩ := softShift_miss x R.low.shifts.small.1 hp.half
  let L := R.low
  let J := delayFreeConjugate x (hardShiftGatedSkew (x := x) L.shifts.small.1 hp.half)
  let W₀ := delayFreeConjugate x (unitaryOp (L.shift.run 1))
  have hmass : 0 < c.mass / 32 := by positivity [planck_pos c]
  let Cdiag := I+2*D+M
  let Cfour := F+M
  have hCdiag : 0 ≤ Cdiag := by dsimp only [Cdiag]; positivity
  have hCfour : 0 ≤ Cfour := by dsimp only [Cfour]; positivity
  have hterms : ∀ᶠ l in atTop, let b := datedBudget (a l)
      ‖⟪Y l 0,datedLower L (t l) (orderedCount S 3 (U l 1))⟫_ℂ‖ ≤
        Cdiag*b^12*((b^5)^1*K)*((b^5)^0*H) ∧
      ‖⟪datedLower L (s l) (orderedCount S 2 (V l 1)),X l 0⟫_ℂ‖ ≤
        Cdiag*b^12*((b^5)^0*K)*((b^5)^1*H) ∧
      ‖⟪datedLower L (s l) (orderedCount S 4 (V l 1)),X l 0⟫_ℂ‖ ≤
        Cfour*b^12*((b^5)^0*K)*((b^5)^1*H) := by
    filter_upwards [hu, hv, hdiag, hmiss,
      datedBudget_window ha c (lt_min hηi (lt_min hηc (lt_min hηf hmass)))]
      with l hul hvl hdiag_l hmiss_l hw
    let b := datedBudget (a l)
    obtain ⟨hb, hb₁, hsmall, _⟩ := hw
    obtain ⟨hbi, hbc, hbf, hbm⟩ : b^5 ≤ ηi ∧ b^5 ≤ ηc ∧ b^5 ≤ ηf ∧ b^5 ≤ c.mass/32 := by
      simpa only [le_min_iff] using hsmall
    have hEmono : b^5 ≤ 2*b^5 := by linarith [pow_pos hb 5]
    have hShift {u v : x.H.E} (heu : boundedEnergy x (b^5) u) (hev : boundedEnergy x (b^5) v)
        (hm : ∀ i j : ℕ, i+j ≤ 3 → ⟪(J (s l) ^ j) v,(J (t l) ^ i) u⟫_ℂ = 0) :
        ‖⟪W₀ (s l) v,W₀ (t l) u⟫_ℂ‖ ≤ M*b^16*‖u‖*‖v‖ := by
      dsimp only [W₀, L]
      rw [Fields.rareReturn_hardShift_flow_eq_of_data R.low R.low.shifts.small.1 hp.half hp.shifts]
      exact hshift hb (by linarith) heu hev (t l) (s l) hm
    have hReduce {C : ℝ} (hC : 0 ≤ C) {q : ℕ} (hq : 12 ≤ q) (u v : x.H.E) :
        C*b^q*‖u‖*‖v‖ ≤ C*b^12*‖u‖*‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.le hb₁ hq) hC)
        (norm_nonneg _)) (norm_nonneg _)
    have hDiag {n : ℕ} (hn : n ≤ 1) {u v : x.H.E}
        (heu : boundedEnergy x (b^5) u) (hev : boundedEnergy x (b^5) v)
        (hnu : x.F.number.P {((2+n : ℕ) : ℝ)} u = u)
        (hnv : x.F.number.P {((2+n : ℕ) : ℝ)} v = v)
        (hfu : datedLegFloor S (a l ^ 4) u = u) (hfv : datedLegFloor S (a l ^ 4) v = 0)
        (hm : ∀ i j : ℕ, i+j ≤ 3 → ⟪(J (s l) ^ j) v,(J (t l) ^ i) u⟫_ℂ = 0) :
        ‖⟪datedLower L (s l) v,datedLower L (t l) u⟫_ℂ‖ ≤ Cdiag*b^12*‖u‖*‖v‖ := by
      have hcu := finiteCount_mono (show 2+n ≤ 3 by omega) (fastSharp_finite hnu)
      have hcv := finiteCount_mono (show 2+n ≤ 3 by omega) (fastSharp_finite hnv)
      have hcolumn := hcol hb hbc (boundedEnergy_mono hEmono heu) hcu
      have hrow := hdiag_l n hn heu hev hnu hnv hfu hfv
      let e (r : ℝ) := ⟪x.F.free r v, deriv (fun q => L.insert.run q (x.F.free r u)) 0⟫_ℂ
      let y := ⟪datedLower L (s l) v,datedLower L (t l) u⟫_ℂ
      let z := ⟪W₀ (s l) v,W₀ (t l) u⟫_ℂ
      have he (r : ℝ) : ‖e r‖ ≤ D*b^12*‖u‖*‖v‖ := by
        obtain ⟨w, hw, _⟩ := hcolumn r
        dsimp only [e]
        rw [hw.deriv]
        exact hrow r w hw
      have herr : ‖y-z-(e (t l)-e (s l))‖ ≤ I*b^13*‖u‖*‖v‖ :=
        hinsert hb hb₁ hbi heu hev hcu hcv (t l) (s l)
      calc
        _ ≤ (‖y-z-(e (t l)-e (s l))‖ + ‖e (t l)-e (s l)‖) + ‖z‖ :=
          (norm_le_norm_sub_add y z).trans (add_le_add (norm_le_norm_sub_add _ _) le_rfl)
        _ ≤ (I*b^12*‖u‖*‖v‖ + (D*b^12*‖u‖*‖v‖ + D*b^12*‖u‖*‖v‖)) +
            M*b^12*‖u‖*‖v‖ :=
          add_le_add (add_le_add (herr.trans (hReduce hI (by decide) u v))
            ((norm_sub_le _ _).trans (add_le_add (he _) (he _))))
            ((hShift heu hev hm).trans (hReduce hM (by decide) u v))
        _ = _ := by dsimp only [Cdiag]; ring
    have hPrice {C : ℝ} (hC : 0 ≤ C) {u v : x.H.E} {i j : ℕ}
        (hpu : ‖u‖ ≤ (b^5)^i*K) (hpv : ‖v‖ ≤ (b^5)^j*H) :
        C*b^12*‖u‖*‖v‖ ≤ C*b^12*((b^5)^i*K)*((b^5)^j*H) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpu (by positivity)) hpv
        (norm_nonneg _) (by positivity)
    have hU₀ := hul 0 (by decide)
    have hU₁ := hul 1 (by decide)
    have hU₃ := hU₁.count hF 3
    have hV₀ := hvl 0 (by decide)
    have hV₁ := hvl 1 (by decide)
    have hU₂n := hU₀.sharp hF
    have hU₃n := (datedCount_bound hF 3 hU₁.energy).1
    have hV₃n := softMarkFirst_soft_sharp hV₀ hF
    obtain ⟨hV₂n, hV₂e, hV₂p⟩ := datedCount_bound hF 2 hV₁.energy
    obtain ⟨hV₄n, hV₄e, hV₄p⟩ := datedCount_bound hF 4 hV₁.energy
    have hV₂f : datedLegFloor S (a l ^ 4) (orderedCount S 2 (V l 1)) = 0 := by
      rw [datedLegFloor_count, hV₁.floor, map_zero]
    have h33 := hDiag (n := 1) (by decide) hU₃.energy hV₀.energy hU₃n hV₃n hU₃.floor hV₀.floor
      (fun i j hij => (hmiss_l (t l) (s l) i j hij).1)
    have h22 := hDiag (n := 0) (by decide) hU₀.energy hV₂e hU₂n hV₂n hU₀.floor hV₂f
      (fun i j hij => (hmiss_l (t l) (s l) i j hij).2 2)
    have h24 : ‖⟪datedLower L (s l) (orderedCount S 4 (V l 1)),X l 0⟫_ℂ‖ ≤
        Cfour*b^12*‖U l 0‖*‖orderedCount S 4 (V l 1)‖ := by
      let z := ⟪W₀ (s l) (orderedCount S 4 (V l 1)),W₀ (t l) (U l 0)⟫_ℂ
      have hin : ‖⟪datedLower L (s l) (orderedCount S 4 (V l 1)),X l 0⟫_ℂ-z‖ ≤
          F*b^12*‖U l 0‖*‖orderedCount S 4 (V l 1)‖ :=
        hfour hb hb₁ hbf hU₀.energy hV₄e (by simpa using hU₂n) (by simpa using hV₄n) (t l) (s l)
      have hs := hShift hU₀.energy hV₄e (fun i j hij => (hmiss_l (t l) (s l) i j hij).2 4)
      calc
        _ ≤ ‖⟪datedLower L (s l) (orderedCount S 4 (V l 1)),X l 0⟫_ℂ-z‖ + ‖z‖ :=
          norm_le_norm_sub_add _ _
        _ ≤ F*b^12*‖U l 0‖*‖orderedCount S 4 (V l 1)‖ +
            M*b^12*‖U l 0‖*‖orderedCount S 4 (V l 1)‖ :=
          add_le_add hin (hs.trans (hReduce hM (by decide) _ _))
        _ = _ := by dsimp only [Cfour]; ring
    exact ⟨h33.trans (hPrice hCdiag hU₃.price hV₀.price),
      h22.trans (hPrice hCdiag hU₀.price (hV₂p.trans hV₁.price)),
      h24.trans (hPrice hCfour hU₀.price (hV₄p.trans hV₁.price))⟩
  have hthree := datedBudget_pair ha (i := 1) (j := 0) (q := 12) (by decide) hK hH hCdiag
    (hterms.mono fun _ h => h.1)
  have htwo := datedBudget_pair ha (i := 0) (j := 1) (q := 12) (by decide) hK hH hCdiag
    (hterms.mono fun _ h => h.2.1)
  have hfour := datedBudget_pair ha (i := 0) (j := 1) (q := 12) (by decide) hK hH hCfour
    (hterms.mono fun _ h => h.2.2)
  have hsum := hthree.add (htwo.add hfour)
  rw [add_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hu, hv, (datedBudget_energy ha).eventually (gt_mem_nhds R.low.shifts.small.1)]
    with l hul hvl hsmall
  have hU₁ := hul 1 (by decide)
  have hV₀ := hvl 0 (by decide)
  have hV₁ := hvl 1 (by decide)
  obtain ⟨hn₁, he₁, _⟩ := datedCount_bound hF 1 hU₁.energy
  have hzero := h.lower_one_three R hsmall he₁ hV₀.energy
    (by simpa using hn₁) (by simpa using softMarkFirst_soft_sharp hV₀ hF) (t l) (s l)
  have hU : U l 1 = orderedCount S 1 (U l 1) + orderedCount S 3 (U l 1) :=
    hU₁.degree.first (by decide)
  have hV : V l 1 = orderedCount S 2 (V l 1) + orderedCount S 4 (V l 1) :=
    hV₁.degree.first (by decide)
  have eU : X l 1 = datedLower L (t l) (orderedCount S 1 (U l 1)) +
      datedLower L (t l) (orderedCount S 3 (U l 1)) :=
    (congrArg (datedLower L (t l)) hU).trans (map_add _ _ _)
  have eV : Y l 1 = datedLower L (s l) (orderedCount S 2 (V l 1)) +
      datedLower L (s l) (orderedCount S 4 (V l 1)) :=
    (congrArg (datedLower L (s l)) hV).trans (map_add _ _ _)
  rw [eU, eV, inner_add_right, inner_add_left]
  simp only [X, Y, L, hzero, zero_add, add_div]

end QG.Scalar.Scattering
