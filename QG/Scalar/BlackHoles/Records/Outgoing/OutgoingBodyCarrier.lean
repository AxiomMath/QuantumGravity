import QG.Scalar.BlackHoles.Records.Outgoing.OutgoingBodyNontravellingSplit
import QG.Scalar.BlackHoles.Records.Outgoing.HousingHaarPacket

/-! The bounded unshifted outgoing section in the actual old/body split. -/

noncomputable section

open Filter MeasureTheory Set QG.Spectral
open scoped Classical BigOperators Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven QG.Canonical.BH.Driven
open QG.Canonical.BindingRanges (scale rowSpan)
open QG.Scalar.Binding (vacancyScalarSpin)
open QG.Scalar.Binding.CalibratedRowSeeds (seedSize)
open QG.Scalar.Binding.CalibratedRowPackets (frozenFillingPrice frozenFillingPrice_continuous)
open QG.Scalar.Binding.GlobalRowSpans (SectionEnergyEnclosure)
open private stabilizes frequency_continuous from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {m n first : ℕ} {R : ℝ} {U : Set ℝ}

private theorem sectionWave_above {a r : ℝ} {g : Space3 → Sector n}
    (hm : ∀ e, Body.marker a false e ≠ 0 → r < e)
    (hg : ∀ q k σ, g q k σ ≠ 0 → ∀ i, r < frequency c (k i))
    {w : Shell (n + 3)} {σ : Spins (n + 3)}
    (h : Body.sectionWave p x a false true U g w σ ≠ 0) :
    ∀ i, r < frequency c (w i) := by
  unfold Body.sectionWave at h
  obtain ⟨τ, _, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  let y (i : Fin 3) := τ (Fin.natAdd n i)
  let z (i : Fin n) := τ (Fin.castAdd 3 i)
  let q := c.length • ∑ i, w (y i)
  let allowed := (∀ i, σ (y i) = sc) ∧ Body.row p c a false true q (w ∘ z) (σ ∘ z) ∧
    Body.price p c a true (w ∘ z) ∈ U
  change (if allowed then (∏ i, Body.marker a false (frequency c (w (y i)))) *
    g q (w ∘ z) (σ ∘ z) else (0 : ℂ)) ≠ 0 at hτ
  have ha : allowed := by
    by_contra hn
    exact hτ (ite_eq_right hn)
  rw [ite_eq_left ha] at hτ
  have hmarker (i : Fin 3) : Body.marker a false (frequency c (w (y i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hτ)) i
      (Finset.mem_univ i)
  suffices hh : ∀ i, r < frequency c (w (τ i)) from fun i => by simpa using hh (τ.symm i)
  exact Fin.addCases (hg q (w ∘ z) (σ ∘ z) (right_ne_zero_of_mul hτ)) (fun i => hm _ (hmarker i))

/-- Every shell outside the single prescribed occupation is zero, and the
nonzero section coefficients lie off the entire travelling band. -/
theorem outgoingSection_offBand {v : x.H.E} {g : Space3 → Sector n}
    (ha : 0 < scale m)
    (hmark : R ^ (-7 / 8 : ℝ) ≤ (scale m) ^ (-1 / 2 : ℝ) -
      (20 * (scale m) ^ (3 / 4 : ℝ))⁻¹)
    (hg : ∀ q k σ, g q k σ ≠ 0 → ∀ i, R ^ (-7 / 8 : ℝ) < frequency c (k i))
    (hz : ∀ j, j ≠ n + 3 → x.F.wave j v =ᵐ[volume] 0)
    (hw : x.F.wave (n + 3) v =ᵐ[volume] Body.sectionWave p x (scale m) false true U g) :
    ∀ j, ∀ᵐ k : Shell j ∂volume, ∀ σ, x.F.wave j v k σ ≠ 0 →
      ∀ i, ¬ outerBand R (frequency c (k i)) := by
  intro j
  by_cases hj : j = n + 3
  · subst j
    filter_upwards [hw] with k hk σ hn i hi
    have h := sectionWave_above (fun _ => housingMarker_above ha hmark) hg
      (show Body.sectionWave p x (scale m) false true U g k σ ≠ 0 from
        congrFun hk σ ▸ hn) i
    exact h.not_ge hi.2
  · filter_upwards [hz j hj] with k hk σ hn _ _
    exact hn (congrFun hk σ)

/-- A single unshifted canonical section has a zero upper energy event for
the physical nontravelling frequency, on the full original Fock space. -/
theorem outgoingSection_budget {v : x.H.E} {g : Space3 → Sector n}
    (E : SectionEnergyEnclosure p x (p.κ ^ (-8 / 3 : ℝ)) first) (hm : first ≤ m)
    (hz : ∀ j, j ≠ n + 3 → x.F.wave j v =ᵐ[volume] 0)
    (hw : x.F.wave (n + 3) v =ᵐ[volume] Body.sectionWave p x (scale m) false true U g) :
    (outgoingBodyFrequency x R).P (Ioi (2 * p.κ ^ (-8 / 3 : ℝ) * (scale m) ^ (5 / 3 : ℝ))) v = 0 := by
  apply outgoingBodyFrequency_zero_iff_shell.mpr
  intro j
  by_cases hj : j = n + 3
  · subst j
    filter_upwards [hw] with k hk hn
    have hσ : ∃ σ, Body.sectionWave p x (scale m) false true U g k σ ≠ 0 := by
      by_contra! h
      apply hn
      rw [hk]
      exact funext h
    obtain ⟨σ, hσ⟩ := hσ
    refine le_trans (b := Body.energy c k) ?_ (E m hm false true n U g k σ hσ).2
    exact Finset.sum_le_sum fun i _ => by
      split_ifs
      · exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      · exact le_rfl
  · filter_upwards [hz j hj] with k hk hn
    exact (hn hk).elim

/-- Realize an unshifted section in the actual body register at the unit
old vacuum, with the same canonical row and spectral cutoff. -/
theorem outgoingSection_mount (T : Sides x R) {old : T.O.E} (hold : ‖old‖ = 1)
    {blank : T.Z.E} (hblank : T.divide.pair old blank = x.o)
    {v : x.H.E} {g : Space3 → Sector n}
    (E : SectionEnergyEnclosure p x (p.κ ^ (-8 / 3 : ℝ)) first) (hm : first ≤ m)
    (ha : 0 < scale m)
    (hmark : R ^ (-7 / 8 : ℝ) ≤ (scale m) ^ (-1 / 2 : ℝ) -
      (20 * (scale m) ^ (3 / 4 : ℝ))⁻¹)
    (hg : ∀ q k σ, g q k σ ≠ 0 → ∀ i, R ^ (-7 / 8 : ℝ) < frequency c (k i))
    (hz : ∀ j, j ≠ n + 3 → x.F.wave j v =ᵐ[volume] 0)
    (hw : x.F.wave (n + 3) v =ᵐ[volume] Body.sectionWave p x (scale m) false true U g) :
    ∃ w : T.Z.E, ‖w‖ = ‖v‖ ∧ T.divide.pair old w = v ∧ v ∈ rowSpan x p m false U ∧
      (outgoingBodyFrequency x R).P (Ioi (2 * p.κ ^ (-8 / 3 : ℝ) * (scale m) ^ (5 / 3 : ℝ))) v = 0 := by
  obtain ⟨w, hwv⟩ := outgoingBodyVacuumMount_of_offBand_wave T hold hblank
    (outgoingSection_offBand ha hmark hg hz hw)
  refine ⟨w, ?_, hwv, subset_closure (Submodule.subset_span ⟨n, g, true, hz, hw⟩),
    outgoingSection_budget E hm hz hw⟩
  rw [← hwv, LinearIsometry.norm_map]

set_option maxHeartbeats 1000000 in
private theorem retuned_residual_ball {s t η L : ℝ} (H : HousingRetunedSeparation p m)
    (hcount : ((seedSize m true : ℕ) : ℝ) + 3 ≤ (scale m) ^ 5)
    (hs : s ∈ Icc (scale m / 2) (2 * scale m)) (ht : t ∈ Icc (scale m / 2) (2 * scale m))
    (hround : |s - scale m| < 8 * (scale m) ^ (3 / 4 : ℝ))
    (hclose : |s - t| < (scale m) ^ (1 / 10 : ℝ)) (hU : IsOpen U) (hsU : s ∈ U)
    (hη : 0 < η) (hL : 0 < L) :
    ∃ ε > 0, ∀ u ∈ Metric.ball ((0 : Space3), housingRetunedMomenta p c m s t) ε,
      (∀ i, (scale m) ^ (-3 / 4 : ℝ) < frequency c (u.2 i)) ∧
      Body.row p c (scale m) false true u.1 u.2 (vacancyScalarSpin (seedSize m true)) ∧
      Body.price p c (scale m) true u.2 ∈ U ∧
      |Body.bandSum c u.2 (Body.hardBand (scale m)) - t| < η ∧
      ‖u.1 + c.length • ∑ i, u.2 i‖ < L := by
  let a := scale m
  let n := seedSize m true
  let K := housingRetunedMomenta p c m s t
  let z : Space3 × Shell n := (0, K)
  let e (i : Fin n) (u : Space3 × Shell n) := frequency c (u.2 i)
  let F (u : Space3 × Shell n) := frozenFillingPrice p c a true K u.2
  let J (u : Space3 × Shell n) := ∑ i, if e i z ∈ Body.hardBand a then e i u else 0
  let tot (u : Space3 × Shell n) := u.1 + c.length • ∑ i, u.2 i
  have hc := housingRetunedMomenta_reads p c H hs ht
  have he (i : Fin n) : Continuous (e i) :=
    (frequency_continuous c).comp ((continuous_apply i).comp continuous_snd)
  have hbands (i : Fin n) : ∀ᶠ u in 𝓝 z,
      (e i u ∈ Body.filling a ↔ e i z ∈ Body.filling a) ∧
      (e i u ∈ Body.hardBand a ↔ e i z ∈ Body.hardBand a) ∧
      a ^ (-3 / 4 : ℝ) < e i u ∧ (31 / 30) * a ^ (-3 / 5 : ℝ) < e i u := by
    have hf : e i z ∈ Ioo (a ^ (-2 / 5 : ℝ)) (a ^ (-1 / 4 : ℝ)) ∨
        e i z < a ^ (-2 / 5 : ℝ) ∨ a ^ (-1 / 4 : ℝ) < e i z := by
      rcases hc.support i with h | h
      · exact Or.inl h.1
      · exact Or.inr (Or.inr h.2)
    have hd : e i z ∈ Ioo (a / 25) (a / 3) ∨ e i z < a / 25 ∨ a / 3 < e i z := by
      rcases hc.support i with h | h
      · exact Or.inr (Or.inl h.2)
      · exact Or.inl h.1
    filter_upwards [stabilizes (he i) hf, stabilizes (he i) hd,
      (he i).continuousAt (isOpen_Ioi.mem_nhds (hc.aboveLow i)),
      (he i).continuousAt (isOpen_Ioi.mem_nhds (hc.aboveSecond i))] with u hf' hd' hl hm
    exact ⟨hf'.1, hd'.2, hl, hm⟩
  have hagree : ∀ᶠ u in 𝓝 z,
      Body.bandSum c u.2 (Body.low a) = 0 ∧ Body.num c u.2 {h | Body.secondMarker a h} = 0 ∧
      Body.num c u.2 (Body.hardBand a) = 8 ∧ Body.bandSum c u.2 (Body.hardBand a) = J u ∧
      Body.price p c a true u.2 = F u ∧
      (∀ i, e i u ∈ Body.filling a ∨ e i u ∈ Body.hardBand a) ∧ ∀ i, a ^ (-3 / 4 : ℝ) < e i u := by
    filter_upwards [eventually_all.mpr hbands] with u h
    have hlo i : e i u ∉ Body.low a := fun h' => (h i).2.2.1.not_ge h'.2
    have hse i : e i u ∉ {h | Body.secondMarker a h} := fun h' => by
      change |e i u - a ^ (-3 / 5 : ℝ)| ≤ a ^ (-3 / 5 : ℝ) / 30 at h'
      linarith only [(abs_le.mp h').2, (h i).2.2.2]
    have hl : Body.bandSum c u.2 (Body.low a) = 0 := by
      simp only [Body.bandSum, ← show ∀ i, e i u = frequency c (u.2 i) from fun _ => rfl,
        ite_eq_right (hlo _), Finset.sum_const_zero]
    have hlow : Body.num c u.2 {h | Body.secondMarker a h} = 0 := by
      simp [Body.num, ← show ∀ i, e i u = frequency c (u.2 i) from fun _ => rfl, hse]
    have hn : Body.num c u.2 (Body.hardBand a) = Body.num c K (Body.hardBand a) := by
      unfold Body.num
      congr 1
      ext i
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (h i).2.1
    have hj : Body.bandSum c u.2 (Body.hardBand a) = J u := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (if e i u ∈ Body.hardBand a then _ else _) = _
      rw [(h i).2.1]
    have hf : Body.price p c a true u.2 = F u := by
      have hfill : Body.bandSum c u.2 (Body.filling a) =
          ∑ i, if e i z ∈ Body.filling a then e i u else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change (if e i u ∈ Body.filling a then _ else _) = _
        rw [(h i).1]
      simp only [Body.price, ↓reduceIte, hl, hfill, add_zero, F, frozenFillingPrice, e, z]
      rfl
    refine ⟨hl, hlow, hn.trans hc.hardCount, hj, hf, fun i => ?_, fun i => (h i).2.2.1⟩
    rcases hc.support i with h' | h'
    · exact Or.inl ((h i).1.mpr (Ioo_subset_Icc_self h'.1))
    · exact Or.inr ((h i).2.1.mpr h'.1)
  have hF0 : F z = s := hagree.self_of_nhds.2.2.2.2.1.symm.trans hc.price
  have hJ0 : J z = t := hagree.self_of_nhds.2.2.2.1.symm.trans hc.hardTotal
  have htot0 : tot z = 0 := by
    change (0 : Space3) + c.length • ∑ i, K i = 0
    rw [hc.momentum, smul_zero, add_zero]
  have hF : Continuous F := (frozenFillingPrice_continuous p c a true K).comp continuous_snd
  have hJ : Continuous J := continuous_finsetSum _ fun i _ => by
    by_cases h : e i z ∈ Body.hardBand a <;> simp [h, he i, continuous_const]
  have htot : Continuous tot := continuous_fst.add
    ((continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_snd).const_smul c.length)
  have hq : ∀ᶠ u in 𝓝 z, ‖u.1‖ < a ^ (-7 / 8 : ℝ) :=
    continuous_fst.norm.continuousAt (isOpen_Iio.mem_nhds (by simpa [z] using
      (Real.rpow_pos_of_pos H.positive (-7 / 8 : ℝ))))
  have htot' : ∀ᶠ u in 𝓝 z, ‖tot u‖ < a ^ (1 / 16 : ℝ) :=
    htot.norm.continuousAt (isOpen_Iio.mem_nhds (by simpa [htot0] using
      (Real.rpow_pos_of_pos H.positive (1 / 16 : ℝ))))
  have hround' : ∀ᶠ u in 𝓝 z, |F u - a| < 8 * a ^ (3 / 4 : ℝ) :=
    (hF.sub continuous_const).abs.continuousAt (isOpen_Iio.mem_nhds (by
      change |F z - a| < _
      rwa [hF0]))
  have hclose' : ∀ᶠ u in 𝓝 z, |J u - F u| < a ^ (1 / 10 : ℝ) :=
    (hJ.sub hF).abs.continuousAt (isOpen_Iio.mem_nhds (by
      change |J z - F z| < _
      rwa [hJ0, hF0, abs_sub_comm]))
  have hcut : ∀ᶠ u in 𝓝 z, F u ∈ U := hF.continuousAt (hU.mem_nhds (by rwa [hF0]))
  have hhard : ∀ᶠ u in 𝓝 z, |J u - t| < η :=
    (hJ.sub continuous_const).abs.continuousAt (isOpen_Iio.mem_nhds (by
      change |J z - t| < η
      simpa only [hJ0, sub_self, abs_zero] using hη))
  have htotal : ∀ᶠ u in 𝓝 z, ‖tot u‖ < L :=
    htot.norm.continuousAt (isOpen_Iio.mem_nhds (by simpa only [htot0, norm_zero, mem_Iio] using hL))
  apply Metric.eventually_nhds_iff_ball.mp
  filter_upwards [hagree, hq, htot', hround', hclose', hcut, hhard, htotal]
    with u he₀ hq₀ htot₀ hround₀ hclose₀ hcut₀ hhard₀ htotal₀
  rcases he₀ with ⟨hl, hsec, hn, hj, hf, hbands₀, hhigh⟩
  refine ⟨hhigh, ?_, hf ▸ hcut₀, hj ▸ hhard₀, htotal₀⟩
  change Body.row p c a false true u.1 u.2 (vacancyScalarSpin n)
  unfold Body.row
  simp only [Bool.false_eq_true, ↓reduceIte, hl, hsec, hn, hj, hf, sub_zero,
    true_or, false_and, or_false, true_and]
  refine ⟨hq₀.le, hcount, htot₀.le, hround₀.le, ?_, (div_nonneg H.positive.le (by norm_num)), hclose₀.le⟩
  intro i
  rcases hbands₀ i with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨rfl, h⟩)

/-- Retune the antipodal filling and the four antipodal scalar pairs at
independent price centres. The physical wave uses the literal unshifted
marker and the normalized Haar residual ball, in the actual body register. -/
theorem exists_outgoingRetunedCarrier (T : Sides x R) {old : T.O.E} (hold : ‖old‖ = 1)
    {blank : T.Z.E} (hblank : T.divide.pair old blank = x.o)
    (E : SectionEnergyEnclosure p x (p.κ ^ (-8 / 3 : ℝ)) first) (hm : first ≤ m)
    {s t η L : ℝ} (H : HousingRetunedSeparation p m)
    (hcount : ((seedSize m true : ℕ) : ℝ) + 3 ≤ (scale m) ^ 5)
    (hs : s ∈ Icc (scale m / 2) (2 * scale m)) (ht : t ∈ Icc (scale m / 2) (2 * scale m))
    (hround : |s - scale m| < 8 * (scale m) ^ (3 / 4 : ℝ))
    (hclose : |s - t| < (scale m) ^ (1 / 10 : ℝ)) (hU : IsOpen U) (hsU : s ∈ U)
    (hη : 0 < η) (hL : 0 < L)
    (hmark : max (3 * bandwidth R) (R ^ (-7 / 8 : ℝ)) ≤ (scale m) ^ (-1 / 2 : ℝ) -
      (20 * (scale m) ^ (3 / 4 : ℝ))⁻¹)
    (hres : max (3 * bandwidth R) (R ^ (-7 / 8 : ℝ)) ≤ (scale m) ^ (-3 / 4 : ℝ)) :
    ∃ (w : T.Z.E) (ε α : ℝ), 0 < ε ∧ 0 < α ∧ ‖w‖ = 1 ∧
      let v := T.divide.pair old w
      let g : Space3 → Sector (seedSize m true) := fun q k σ =>
        (α : ℂ) * HousingHaar.coefficient (housingRetunedMomenta p c m s t) ε q k σ
      (∀ j, j ≠ seedSize m true + 3 → x.F.wave j v =ᵐ[volume] 0) ∧
      x.F.wave (seedSize m true + 3) v =ᵐ[volume] Body.sectionWave p x (scale m) false true U g ∧
      (∀ A : Lorentz, A.L (1, 0) = (1, 0) → x.F.boost A v = v) ∧
      v ∈ rowSpan x p m false U ∧
      (outgoingBodyFrequency x R).P (Ioi (2 * p.κ ^ (-8 / 3 : ℝ) * (scale m) ^ (5 / 3 : ℝ))) v = 0 ∧
      ∀ q k σ, g q k σ ≠ 0 → (∀ i, R ^ (-7 / 8 : ℝ) < frequency c (k i)) ∧
        |Body.bandSum c k (Body.hardBand (scale m)) - t| < η ∧ ‖q + c.length • ∑ i, k i‖ < L := by
  obtain ⟨ε, hε, hball⟩ := retuned_residual_ball (c := c) H hcount hs ht hround hclose hU hsU hη hL
  obtain ⟨v, α, hα, hv, hz, hw, hfixed⟩ := HousingHaar.normalized_high_packet (x := x) (R := R)
    H.positive hε ((le_max_left _ _).trans hmark)
    (fun u hu i => ((le_max_left _ _).trans hres).trans_lt ((hball u hu).1 i))
    (fun u hu => ⟨(hball u hu).2.1, (hball u hu).2.2.1⟩)
  have hg : ∀ q k σ, (α : ℂ) * HousingHaar.coefficient (housingRetunedMomenta p c m s t) ε q k σ ≠ 0 →
      ∀ i, R ^ (-7 / 8 : ℝ) < frequency c (k i) := by
    intro q k σ h i
    obtain ⟨A, hA, _⟩ := HousingHaar.coefficient_support (right_ne_zero_of_mul h)
    have hi := (hball _ hA).1 i
    rw [HousingHaar.frequency_shell] at hi
    exact ((le_max_right _ _).trans hres).trans_lt hi
  obtain ⟨w, hwNorm, hwMount, hrow, hbudget⟩ := outgoingSection_mount T hold hblank E hm H.positive
    ((le_max_right _ _).trans hmark) hg hz hw
  refine ⟨w, ε, α, hε, hα, hwNorm.trans hv, ?_⟩
  rw [hwMount]
  refine ⟨hz, hw, hfixed, hrow, hbudget, fun q k σ h => ⟨hg q k σ h, ?_⟩⟩
  obtain ⟨A, hA, _⟩ := HousingHaar.coefficient_support (right_ne_zero_of_mul h)
  have hhard := (hball _ hA).2.2.2.1
  have htotal := (hball _ hA).2.2.2.2
  change |Body.bandSum c (HousingHaar.shell A⁻¹ k) (Body.hardBand (scale m)) - t| < η at hhard
  change ‖QG.Scalar.Binding.BindingInternalRotation.spatial A⁻¹ q +
    c.length • ∑ i, HousingHaar.shell A⁻¹ k i‖ < L at htotal
  rw [HousingHaar.bandSum_shell] at hhard
  rw [HousingHaar.total_norm] at htotal
  exact ⟨hhard, htotal⟩

end QG.Scalar.Records
