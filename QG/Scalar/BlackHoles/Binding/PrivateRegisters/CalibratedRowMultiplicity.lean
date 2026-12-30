import QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableSpectrum

/-! Open calibrated price windows with arbitrarily large finite orthonormal
families in the exact canonical cuts. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical BigOperators Topology InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges (scale rowSpan)

namespace QG.Scalar.Binding.CalibratedRowMultiplicity

open CalibratedRowSeeds CalibratedRowPackets
open RowTableSpectrum (spectrum cut_commutes_row cut_rowRange)

variable {r : Radius} (p : Body.Calibration r) (c : Constants)

private theorem frozenFillingPrice_smul {n : ℕ} {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hard : Bool) (k : Shell n) :
    frozenFillingPrice p c a hard k (t • k) =
      t ^ (3 / 8 : ℝ) * frozenFillingPrice p c a hard k k := by
  let F (i : Fin n) := if frequency c (k i) ∈ Body.filling a then frequency c (k i) else 0
  have hscale (i : Fin n) : frequency c ((t • k) i) = t * frequency c (k i) := by
    change frequency c (t • k i) = _
    rw [frequency, norm_smul, Real.norm_of_nonneg ht, frequency]
    ring
  have hsum : (∑ i, if frequency c (k i) ∈ Body.filling a then
        frequency c ((t • k) i) else 0) = t * ∑ i, F i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases hi : frequency c (k i) ∈ Body.filling a
      · simpa only [F, ite_eq_left hi] using hscale i
      · simp only [F, ite_eq_right hi, mul_zero]
  have hF : 0 ≤ ∑ i, F i := Finset.sum_nonneg fun i _ => by
    have hf : 0 ≤ frequency c (k i) := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    exact ite_nonneg hf le_rfl
  unfold frozenFillingPrice
  rw [hsum]
  change Body.charge p hard (a * (t * ∑ i, F i)) =
    t ^ (3 / 8 : ℝ) * Body.charge p hard (a * ∑ i, F i)
  rw [mul_left_comm a t, Body.charge, Body.charge, Real.mul_rpow ht (mul_nonneg ha hF)]
  ring

private theorem packet_window (x : Realized c) {m : ℕ} {copy hard : Bool} (ha : 0 < scale m)
    (hs : Reads p c m hard) (hc : copy → hard) :
    ∃ δ > 0, ∀ s ∈ Metric.ball (scale m) δ, ∀ U : Set ℝ, IsOpen U → s ∈ U →
      ∃ (v : x.H.E) (g : Space3 → Sector (seedSize m hard)), v ≠ 0 ∧
        (∀ j, j ≠ seedSize m hard + 3 → x.F.wave j v =ᵐ[volume] 0) ∧
        x.F.wave (seedSize m hard + 3) v =ᵐ[volume] Body.sectionWave p x (scale m) copy hard U g := by
  let a := scale m
  let k := seedMomenta p c m hard
  let price := frozenFillingPrice p c a hard k
  let dilation (s : ℝ) := (s / a) ^ (8 / 3 : ℝ)
  let centre (s : ℝ) : Space3 × Shell (seedSize m hard) := (0, dilation s • k)
  have hstable := seed_stable_price p c ha hs hc
  have hprice0 : price k = a := hstable.self_of_nhds.2.symm.trans hs.price
  have hcentre0 : centre a = (0, k) := by
    have hne : a ≠ 0 := ha.ne'
    simp [centre, dilation, hne]
  have hcentre : Continuous centre := by
    have hd : Continuous dilation :=
      (continuous_id.div_const a).rpow_const (fun _ => Or.inr (by norm_num))
    exact continuous_const.prodMk (hd.smul continuous_const)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hstable
  have hmemb : centre a ∈ Metric.ball (0, k) ε := hcentre0 ▸ Metric.mem_ball_self hε
  have hnear : ∀ᶠ s in 𝓝 a, centre s ∈ Metric.ball (0, k) ε ∧ 0 < s := by
    filter_upwards [hcentre.continuousAt (Metric.isOpen_ball.mem_nhds hmemb),
      isOpen_Ioi.mem_nhds ha] with s h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨δ, hδ, hwindow⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨δ, hδ, fun s hsd U hU hsU => ?_⟩
  obtain ⟨hsnear, hspos⟩ := hwindow s hsd
  have hbase : 0 ≤ s / a := div_nonneg hspos.le ha.le
  have hprice : price (centre s).2 = s := by
    have ha' : 0 ≤ a := ha.le
    change frozenFillingPrice p c a hard k (dilation s • k) = s
    rw [frozenFillingPrice_smul p c ha' (Real.rpow_nonneg hbase _)]
    change dilation s ^ (3 / 8 : ℝ) * price k = s
    rw [hprice0]
    change ((s / a) ^ (8 / 3 : ℝ)) ^ (3 / 8 : ℝ) * a = s
    rw [← Real.rpow_mul hbase, show (8 / 3 * (3 / 8) : ℝ) = 1 by norm_num, Real.rpow_one]
    exact div_mul_cancel₀ s ha.ne'
  have hpre : (price ∘ Prod.snd) (centre s) ∈ U := by
    change price (centre s).2 ∈ U
    rwa [hprice]
  have hcuts : ∀ᶠ u in 𝓝 (centre s), price u.2 ∈ U :=
    ((frozenFillingPrice_continuous p c a hard k).comp continuous_snd).continuousAt (hU.mem_nhds hpre)
  have htests : ∀ᶠ u in 𝓝 (centre s),
      Body.row p c a copy hard u.1 u.2 (seedSpins m hard) ∧ Body.price p c a hard u.2 ∈ U := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hsnear, hcuts] with u hu hcut
    obtain ⟨hr, he⟩ := hball u hu
    exact ⟨hr, he ▸ hcut⟩
  obtain ⟨η, hη, hrow⟩ := Metric.eventually_nhds_iff_ball.mp htests
  exact packet_of_residual_ball p c x ha hη hrow

/-- The static false-copy row and both hard copies share an open interval
around each sufficiently large calibrated scale. Every open subset containing
a point of this interval has a nonzero ordinary single-sector Fock packet. -/
theorem eventually_priceWindow_packets (x : Realized c) :
    ∀ᶠ m : ℕ in atTop, 1024 ≤ m ∧ ∃ δ > 0,
      ∀ copy hard : Bool, (copy → hard) → ∀ s ∈ Metric.ball (scale m) δ,
        ∀ U : Set ℝ, IsOpen U → s ∈ U →
          ∃ (v : x.H.E) (g : Space3 → Sector (seedSize m hard)), v ≠ 0 ∧
            (∀ j, j ≠ seedSize m hard + 3 → x.F.wave j v =ᵐ[volume] 0) ∧
            x.F.wave (seedSize m hard + 3) v =ᵐ[volume] Body.sectionWave p x (scale m) copy hard U g := by
  filter_upwards [eventually_reads p c, eventually_ge_atTop (1024 : ℕ)] with m hs hm
  have hm0 : 0 < m := by omega
  have ha : 0 < scale m := pow_pos (by exact_mod_cast hm0) _
  obtain ⟨δs, hδs, hs'⟩ := packet_window p c x ha (hs false) (copy := false) (by simp)
  obtain ⟨δf, hδf, hf⟩ := packet_window p c x ha (hs true) (copy := false) (by simp)
  obtain ⟨δt, hδt, ht⟩ := packet_window p c x ha (hs true) (copy := true) (by simp)
  refine ⟨hm, min δs (min δf δt), lt_min hδs (lt_min hδf hδt), ?_⟩
  intro copy hard hc s hsd
  cases copy <;> cases hard
  · exact hs' s (Metric.ball_subset_ball (min_le_left _ _) hsd)
  · exact hf s (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hsd)
  · exact False.elim (by simpa using hc rfl)
  · exact ht s (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hsd)

private theorem rowSpan_price_mono (x : Realized c) {m : ℕ} (hm : 1024 ≤ m) (copy : Bool)
    {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) (hUV : U ⊆ V) :
    rowSpan x p m copy U ⊆ rowSpan x p m copy V := by
  let A := spectrum p x m
  let R := RowProjections.row x p m m copy
  rw [← cut_rowRange p x hm (le_refl m) copy hU, ← cut_rowRange p x hm (le_refl m) copy hV]
  rintro v ⟨w, rfl⟩
  refine ⟨A.P U w, ?_⟩
  change ((A.P V * R) * A.P U) w = (A.P U * R) w
  have hcomm : R * A.P U = A.P U * R := (cut_commutes_row p x hm (le_refl m) copy hU).eq
  rw [mul_assoc, hcomm, ← mul_assoc, ← A.inter V U hV hU, Set.inter_eq_right.mpr hUV]

private theorem rowSpan_disjoint_prices (x : Realized c) {m : ℕ} (hm : 1024 ≤ m) (copy : Bool)
    {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) (hd : Disjoint U V)
    {u v : x.H.E} (hu : u ∈ rowSpan x p m copy U) (hv : v ∈ rowSpan x p m copy V) :
    ⟪u, v⟫_ℂ = 0 := by
  let A := spectrum p x m
  let R := RowProjections.row x p m m copy
  rw [← cut_rowRange p x hm (le_refl m) copy hU] at hu
  rw [← cut_rowRange p x hm (le_refl m) copy hV] at hv
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨v, rfl⟩ := hv
  change ⟪A.P U (R u), A.P V (R v)⟫_ℂ = 0
  rw [← (A.P U).adjoint_inner_right, show (A.P U).adjoint = A.P U from (A.symm U hU).star_eq]
  change ⟪R u, (A.P U * A.P V) (R v)⟫_ℂ = 0
  rw [← A.inter U V hU hV, Set.disjoint_iff_inter_eq_empty.mp hd]
  have hz : A.P ∅ (R v) = 0 := by
    have h := A.mass (R v) ∅ MeasurableSet.empty
    simp at h
    exact norm_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp h.symm)
  rw [hz, inner_zero_right]

private theorem disjoint_open_bins {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) (N : ℕ) :
    ∃ V : Fin N → Set ℝ, (∀ i, IsOpen (V i) ∧ (V i).Nonempty ∧ V i ⊆ U) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hs)
  let d : ℝ := (u - l) / ((N + 1 : ℕ) : ℝ)
  have hN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hd : 0 < d := div_pos (sub_pos.mpr (hlu.1.trans hlu.2)) hN
  let e (j : ℕ) := l + d * (j : ℝ)
  have he : StrictMono e := by
    intro i j hij
    have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    exact add_lt_add_right (mul_lt_mul_of_pos_left hij' hd) l
  have he0 : e 0 = l := by simp [e]
  have heN : e (N + 1) = u := by
    change l + (u - l) / ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) = u
    rw [div_mul_cancel₀ _ hN.ne']
    ring
  refine ⟨fun i => Set.Ioo (e i.val) (e (i.val + 1)), ?_, ?_⟩
  · intro i
    refine ⟨isOpen_Ioo, Set.nonempty_Ioo.mpr (he (Nat.lt_succ_self i.val)), ?_⟩
    intro w hw
    refine hsub ⟨?_, ?_⟩
    · exact (he0 ▸ he.monotone (Nat.zero_le i.val)).trans_lt hw.1
    · exact hw.2.trans_le (heN ▸ he.monotone (show i.val + 1 ≤ N + 1 by omega))
  · intro i j hij
    rw [Set.disjoint_left]
    intro w hwi hwj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hwi.2.not_ge ((he.monotone (show i.val + 1 ≤ j.val from h)).trans hwj.1.le)
    · exact hwj.2.not_ge ((he.monotone (show j.val + 1 ≤ i.val from h)).trans hwi.1.le)

private theorem sectionWave_smul (x : Realized c) {n : ℕ} (a : ℝ) (copy hard : Bool)
    (U : Set ℝ) (b : ℂ) (g : Space3 → Sector n) :
    Body.sectionWave p x a copy hard U (fun q k σ => b * g q k σ) =
      b • Body.sectionWave p x a copy hard U g := by
  funext k σ
  change Body.sectionWave p x a copy hard U (fun q v τ => b * g q v τ) k σ =
    b * Body.sectionWave p x a copy hard U g k σ
  unfold Body.sectionWave
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  dsimp only
  split <;> simp_all [mul_left_comm]

/-- Every nonempty open subset of the common calibrated window has arbitrarily
large finite orthonormal families in its canonical row span. The family can be
placed in pairwise disjoint open price cuts contained in that subset. -/
theorem eventually_priceWindow_orthonormal (x : Realized c) :
    ∀ᶠ m : ℕ in atTop, ∃ δ > 0,
      ∀ copy hard : Bool, (copy → hard) →
        ∀ U : Set ℝ, IsOpen U → U.Nonempty → U ⊆ Metric.ball (scale m) δ →
          ∀ N : ℕ, ∃ (V : Fin N → Set ℝ) (v : Fin N → x.H.E)
            (g : Fin N → Space3 → Sector (seedSize m hard)),
            Pairwise (fun i j => Disjoint (V i) (V j)) ∧ Orthonormal ℂ v ∧
              ∀ i, IsOpen (V i) ∧ (V i).Nonempty ∧ V i ⊆ U ∧
                (∀ j, j ≠ seedSize m hard + 3 → x.F.wave j (v i) =ᵐ[volume] 0) ∧
                x.F.wave (seedSize m hard + 3) (v i) =ᵐ[volume]
                  Body.sectionWave p x (scale m) copy hard (V i) (g i) ∧
                v i ∈ rowSpan x p m copy (V i) ∧ v i ∈ rowSpan x p m copy U := by
  filter_upwards [eventually_priceWindow_packets p c x] with m hm
  obtain ⟨hm, δ, hδ, hpacket⟩ := hm
  refine ⟨δ, hδ, fun copy hard hc U hU hne hwindow N => ?_⟩
  obtain ⟨V, hV, hd⟩ := disjoint_open_bins hU hne N
  have hwitness (i : Fin N) :
      ∃ (w : x.H.E) (g : Space3 → Sector (seedSize m hard)), w ≠ 0 ∧
        (∀ j, j ≠ seedSize m hard + 3 → x.F.wave j w =ᵐ[volume] 0) ∧
        x.F.wave (seedSize m hard + 3) w =ᵐ[volume] Body.sectionWave p x (scale m) copy hard (V i) g := by
    obtain ⟨s, hs⟩ := (hV i).2.1
    exact hpacket copy hard hc s (hwindow ((hV i).2.2 hs)) (V i) (hV i).1 hs
  choose w g hn hz hw using hwitness
  let b (i : Fin N) : ℂ := (‖w i‖⁻¹ : ℝ)
  let v (i : Fin N) := b i • w i
  let f (i : Fin N) (q : Space3) (k : Shell (seedSize m hard)) (σ : Spins (seedSize m hard)) :=
    b i * g i q k σ
  have hzero (i : Fin N) (j : ℕ) (hj : j ≠ seedSize m hard + 3) :
      x.F.wave j (v i) =ᵐ[volume] 0 := by
    have he := (RowTableSpectrum.sectors x).wave_smul j (b i) (w i)
    filter_upwards [he, hz i j hj] with k hk hk0
    change x.F.wave j (v i) k = b i • x.F.wave j (w i) k at hk
    rw [hk, hk0, Pi.zero_apply, smul_zero]
  have hwave (i : Fin N) : x.F.wave (seedSize m hard + 3) (v i) =ᵐ[volume]
      Body.sectionWave p x (scale m) copy hard (V i) (f i) := by
    rw [show f i = (fun q k σ => b i * g i q k σ) from rfl,
      sectionWave_smul p c x (scale m) copy hard (V i) (b i) (g i)]
    have he := (RowTableSpectrum.sectors x).wave_smul (seedSize m hard + 3) (b i) (w i)
    filter_upwards [he, hw i] with k hk hkf
    change x.F.wave (seedSize m hard + 3) (v i) k = b i • x.F.wave (seedSize m hard + 3) (w i) k at hk
    rw [hk, hkf, Pi.smul_apply]
  have hv (i : Fin N) : v i ∈ rowSpan x p m copy (V i) :=
    subset_closure (Submodule.subset_span ⟨seedSize m hard, f i, hard, hzero i, hwave i⟩)
  refine ⟨V, v, f, hd, ?_, fun i => ⟨(hV i).1, (hV i).2.1, (hV i).2.2,
    hzero i, hwave i, hv i, ?_⟩⟩
  · constructor
    · intro i
      have hp : 0 < ‖w i‖ := norm_pos_iff.mpr (hn i)
      simp only [v, b, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
      exact inv_mul_cancel₀ hp.ne'
    · intro i j hij
      exact rowSpan_disjoint_prices p c x hm copy (hV i).1.measurableSet (hV j).1.measurableSet
        (hd hij) (hv i) (hv j)
  · exact rowSpan_price_mono p c x hm copy (hV i).1.measurableSet hU.measurableSet (hV i).2.2 (hv i)

end QG.Scalar.Binding.CalibratedRowMultiplicity
