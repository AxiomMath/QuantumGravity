import QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrant

/-! Physical moments visible in the installed pilot's weighted price. -/

noncomputable section
open scoped Classical ENNReal

namespace QG.Scalar.Laboratory.NativePilotAdmission

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations QG.Recognition
open QG.ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.NativePilotGrant (sectorStock sector_reduced veto_sector_moments quote_of_sector_moments)
open private oneKraus_comp_mul pullOp_eq_oneKraus from QG.Scalar.Measurements.Survey.Apparatus.NativePilotBranches

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : QG.Canonical.Background x} {Harm : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b Harm} {N : ℕ} {L C : ℝ} {T : PilotPlan w P N L C}
  {i : Fin 6} {r : Record} {ρ stock : State x.H}

private theorem prefix_cost_nonneg (s : Record) (j : Fin (T.arms i s).P)
    (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ (ρ.read (pilotPowerPrefix T i s j t (x.D.energy.bounded (cost a)))).re := by
  unfold pilotPowerPrefix
  rw [pullOp_eq_oneKraus, oneKraus_comp_mul]
  exact (Complex.hasSum_re (sandwichSum ρ _ _)).nonneg fun n => costPositive x.D.energy ha _

/-- A positive reached history and a sector with nonzero phase weight
inherit an explicit first moment from the fixed-time installed price. -/
theorem sector_mean_bound_of_price {base : ℝ} (price : PilotPrice T ρ base)
    (hr : r ∈ T.records.image (fun s => prefixRecord s i))
    (reached : PilotAdmission.Reached T ρ i r stock) {j : Fin (T.arms i r).P}
    (hj : (T.arms i r).weights j ≠ 0) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let a := T.arms i r
    let t := L * ((1-u)*a.start + u*a.stop)
    MeanBound (sectorStock T i r stock j t) x.D.energy
      ((base + C*c.hbar*(N:ℝ)^4/(L*b)) /
        (PilotAdmission.prefixWeight T ρ i r * a.weights j ^ 2)) := by
  let t (s : Record) := L * ((1-u)*(T.arms i s).start + u*(T.arms i s).stop)
  let p := PilotAdmission.prefixWeight T ρ i r
  let q := (T.arms i r).weights j ^ 2
  let M := base + C*c.hbar*(N:ℝ)^4/(L*b)
  have hq : 0 < q := sq_pos_of_ne_zero hj
  have hp : 0 < p := reached.1
  obtain ⟨σ, hσ, hread⟩ := (price.2.2 i u hu).2
  change MeanBound (sectorStock T i r stock j (t r)) x.D.energy (M / (p*q))
  refine ⟨iSup_le fun a => ?_, div_nonneg hσ.2 (mul_nonneg hp.le hq.le)⟩
  let B := x.D.energy.bounded (cost a.val)
  have hn (s : Record) (l : Fin (T.arms i s).P) :
      0 ≤ (T.arms i s).weights l ^ 2 * (ρ.read (pilotPowerPrefix T i s l (t s) B)).re :=
    mul_nonneg (sq_nonneg _) (prefix_cost_nonneg (T := T) (ρ := ρ) s l (t s) a.property.le)
  have hsingle : q * (ρ.read (pilotPowerPrefix T i r j (t r) B)).re ≤ (σ.read B).re := by
    rw [hread B]
    simp only [Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hrow (s : Record) : 0 ≤ ∑ l, (T.arms i s).weights l ^ 2 *
        (ρ.read (pilotPowerPrefix T i s l (t s) B)).re := Finset.sum_nonneg fun l _ => hn s l
    exact (Finset.single_le_sum (fun l _ => hn r l) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun s _ => hrow s) hr)
  have he : (ρ.read (pilotPowerPrefix T i r j (t r) B)).re =
      p * ((sectorStock T i r stock j (t r)).read B).re := by
    change (ρ.read (oneKraus (T.prior r i) (PilotAdmission.sectorPrefix T i r j (t r) B))).re = _
    rw [reached.2, sector_reduced]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, p]
  have hcut : (σ.read B).re ≤ M := (ENNReal.ofReal_le_ofReal_iff hσ.2).mp
    ((le_iSup (fun a : {s : ℝ // 0 < s} =>
      ENNReal.ofReal (σ.read (x.D.energy.bounded (cost a.val))).re) a).trans hσ.1)
  rw [he, ← mul_assoc, mul_comm q p] at hsingle
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (mul_pos hp hq)).mpr (by
    rw [mul_comm]
    exact hsingle.trans hcut))

/-- The same conditional bound holds at every physical stop in the arm. -/
theorem sector_mean_bound_at_stop {base : ℝ} (price : PilotPrice T ρ base)
    (hL : 0 < L) (hr : r ∈ T.records.image (fun s => prefixRecord s i))
    (reached : PilotAdmission.Reached T ρ i r stock) {j : Fin (T.arms i r).P}
    (hj : (T.arms i r).weights j ≠ 0) {t : ℝ}
    (ht : t ∈ Set.Icc (L*(T.arms i r).start) (L*(T.arms i r).stop)) :
    MeanBound (sectorStock T i r stock j t) x.D.energy
      ((base + C*c.hbar*(N:ℝ)^4/(L*b)) /
        (PilotAdmission.prefixWeight T ρ i r * (T.arms i r).weights j ^ 2)) := by
  let a := T.arms i r
  let u := (t-L*a.start) / (L*(a.stop-a.start))
  have hd : 0 < L*(a.stop-a.start) := mul_pos hL (sub_pos.mpr a.forward)
  have hu₁ : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.1) hd.le
  have hu₂ : u ≤ 1 := (div_le_one hd).mpr (by rw [mul_sub]; exact sub_le_sub_right ht.2 _)
  have he : t = L*((1-u)*a.start + u*a.stop) := calc
    t = L*a.start + u*(L*(a.stop-a.start)) := by
      rw [show u * (L*(a.stop-a.start)) = t-L*a.start from div_mul_cancel₀ _ hd.ne']
      ring
    _ = _ := by ring
  rw [he]
  exact sector_mean_bound_of_price price hr reached hj ⟨hu₁, hu₂⟩

private theorem sector_start (hL : 0 < L) (j : Fin (T.arms i r).P) (B : Op x.H) :
    PilotAdmission.sectorPrefix T i r j (L*(T.arms i r).start) B = B := by
  let a := T.arms i r
  have wait0 : x.wait 0 = LinearIsometryEquiv.refl ℂ x.H.E := by
    ext v
    rw [Realized.wait, x.D.wait, forwardWave, neg_zero, zero_div, waveZero, boundedOne]
    rfl
  rw [PilotAdmission.sectorPrefix, sub_self]
  have hU : a.U j (L*a.start) = LinearIsometryEquiv.refl ℂ x.H.E := by
    ext v
    change a.U j (L*a.start) v = v
    have hv := (a.flight j (L*a.start) ⟨le_rfl, mul_le_mul_of_nonneg_left a.forward.le hL.le⟩ v).2
    have hw : x.wait 0 (a.U j (L*a.start) v) = a.U j (L*a.start) v := by rw [wait0]; rfl
    simpa only [sub_self, hw, intervalIntegral.integral_same, smul_zero, add_zero] using hv
  change pullOp (if T.authorized i r then a.U j (L*a.start) else x.wait 0) B = B
  rw [hU, wait0, ite_self, pullOp_eq_oneKraus]
  change (oneKraus (1 : Op x.H) B) = B
  unfold oneKraus
  rw [ContinuousLinearMap.adjoint_one, show (1 : Op x.H) = ContinuousLinearMap.id ℂ x.H.E from rfl,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]

/-- At every positive stored history the normalized entrance stock has
finite physical energy. At the start all sectors have the same stock. -/
theorem incoming_finite_of_price {base : ℝ} (price : PilotPrice T ρ base) (hL : 0 < L)
    (hr : r ∈ T.records.image (fun s => prefixRecord s i))
    (reached : PilotAdmission.Reached T ρ i r stock) : stock.mean x.D.energy ≠ ⊤ := by
  obtain ⟨j, hj⟩ : ∃ j : Fin (T.arms i r).P, (T.arms i r).weights j ≠ 0 := by
    by_contra h
    push Not at h
    simpa [h] using (T.arms i r).normalized.1
  have hm := sector_mean_bound_at_stop price hL hr reached hj
    ⟨le_rfl, mul_le_mul_of_nonneg_left (T.arms i r).forward.le hL.le⟩
  have hs : SameState (sectorStock T i r stock j (L*(T.arms i r).start)) stock := fun B =>
    (sector_reduced stock j _ B).trans (congrArg stock.read (sector_start (T := T) hL j B))
  have he : (sectorStock T i r stock j (L*(T.arms i r).start)).mean x.D.energy =
      stock.mean x.D.energy := by
    unfold Density.mean
    exact iSup_congr fun a => congrArg (fun z : ℂ => ENNReal.ofReal z.re) (hs _)
  rw [← he]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm.1

/-- An actual veto needs no evolved-sector price premise. The chosen
physical quote is the finite incoming energy, with zero billed work. -/
theorem veto_quote_of_price {base : ℝ} (price : PilotPrice T ρ base) (hL : 0 < L)
    (hr : r ∈ T.records.image (fun s => prefixRecord s i))
    (reached : PilotAdmission.Reached T ρ i r stock) (veto : ¬ T.authorized i r)
    (levels : PilotAdmission.PhaseLevels T i r) :
    PilotAdmission.Quote T i r levels ρ stock (stateMean stock x.D.energy) :=
  quote_of_sector_moments levels reached price hr
    (veto_sector_moments veto stock (incoming_finite_of_price price hL hr reached))

/-- The phase envelope vanishes at its first slot. Weighted energy
readings therefore leave a genuine zero-weight sector. -/
theorem first_sector_weight_zero (a : Arm w L) : a.weights ⟨0, a.levels_positive⟩ = 0 := by
  obtain ⟨B, _, h⟩ := a.normalized.2
  have hz : a.sample 0 = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hp => lt_irrefl 0 (a.bump.2 hp).1)
  simpa [hz] using h ⟨0, a.levels_positive⟩

end QG.Scalar.Laboratory.NativePilotAdmission
