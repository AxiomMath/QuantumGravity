import QG.Scalar.BlackHoles.Records.Outgoing.OutgoingBodyOrdinarySecondGraph
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSharp
import QG.Scalar.Scattering.Radial.OccupationRadialEnergyGraph

/-! On each actual admitted shell the ordinary kinetic energy pays the
square of the global table price at one uniform multiplier. -/

noncomputable section

open MeasureTheory Set QG.Spectral

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH Recognition Boson QG.Scalar.Binding
open QG.Canonical.BindingRanges (scale)
open private admitted from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableCarrier
open private freeEnergy_over_mass rowCharge_le_price from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSharp

variable {c : Constants} {b : Radius} (p : Body.Calibration b)

private theorem bodyPrice_nonneg {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (hard : Bool) (w : Shell n) :
    0 ≤ Body.price p c a hard w := by
  apply (le_trans ?_ (rowCharge_le_price p c a hard w))
  have hk : 0 ≤ Body.kappa p hard := by
    unfold Body.kappa
    split <;> positivity [p.price.1, p.volume.1.1]
  rw [rowCharge_eq, Body.charge]
  exact mul_nonneg hk (Real.rpow_nonneg (mul_nonneg ha (rowBudget_nonneg c a hard w)) _)

private theorem admittedTable_price_bound (x : Realized c) {j : ℕ}
    (E : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) j)
    {k n : ℕ} {copy : Bool} (hk₀ : max 1024 j ≤ k) {w : Shell n}
    (hcarrier : w ∈ RowTableCarrier.carrier p c k copy n) :
    |RowTablePrice.tablePrice p c k w| ≤
      (44 / (p.κ ^ (-8/3 : ℝ) * c.mass)) * (freeTotal c.hbar w).1 := by
  let C := p.κ ^ (-8/3 : ℝ)
  have hC : 0 < C := Real.rpow_pos_of_pos p.price.1 _
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have ha : 1 ≤ scale k := one_le_pow₀ hk
  have hpow : (scale k) ^ (3/4 : ℝ) ≤ scale k := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ha
      (by norm_num : (3/4 : ℝ) ≤ 1)
  have hpow' : scale k ≤ (scale k) ^ (5/3 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ha
      (by norm_num : (1 : ℝ) ≤ 5/3)
  match n with
  | 0 | 1 | 2 => simp [RowTableCarrier.carrier] at hcarrier
  | n + 3 =>
    obtain ⟨hard, hsection⟩ := RowTableCarrier.carrier_sectionWave_exists p c x hcarrier
    obtain ⟨τ, hmarker, hrow, _⟩ := MarkerRows.sectionWave_witness p hsection
    have henergy := (E k (by omega) copy hard n univ (fun _ _ _ => 1) w (fun _ => sc) hsection).1
    change C * (scale k) ^ (5/3 : ℝ) / 4 ≤ Body.energy c w at henergy
    let u := w ∘ (fun i : Fin n => τ (Fin.castAdd 3 i))
    rw [RowTablePrice.tablePrice_eq_residual p c (by omega) τ (fun i => (hmarker i).2) hrow,
      abs_of_nonneg (bodyPrice_nonneg p (zero_le_one.trans ha) hard u)]
    have hbudget : Body.price p c (scale k) hard u ≤ 11 * scale k := by
      have hwindow := (abs_le.mp hrow.2.2.2.1).2
      change Body.price p c (scale k) hard u -
        (if hard then Body.bandSum c u (Body.low (scale k)) else 0) - scale k ≤ _ at hwindow
      have hlow : (if hard then Body.bandSum c u (Body.low (scale k)) else 0) ≤ 2 * scale k := by
        cases hard <;> cases copy
        · simp [show 0 ≤ scale k by linarith]
        · simp [show 0 ≤ scale k by linarith]
        · have hr := hrow.2.2.2.2.2.2.2.1
          simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢
          linarith
        · exact hrow.2.2.2.2.2.2.2.1
      linarith only [hwindow, hpow, hlow]
    have hscale : C * scale k / 4 ≤ Body.energy c w :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow' hC.le) (by norm_num)).trans henergy
    rw [← freeEnergy_over_mass c] at hscale
    calc
      _ ≤ 11 * scale k := hbudget
      _ ≤ (44 / (C * c.mass)) * (freeTotal c.hbar w).1 := by
        have h := (le_div_iff₀ hm).mp hscale
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ (mul_pos hC hm)).mpr (by linarith only [h])

private theorem globalTable_value_bound (x : Realized c) {j : ℕ}
    (E : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) j)
    (n : ℕ) (w : Shell n) :
    |(RowTableCarrier.tableObservable p c x E).value n w| ≤
      (44 / (p.κ ^ (-8/3 : ℝ) * c.mass)) * (freeTotal c.hbar w).1 := by
  classical
  change |RowTableCarrier.value p c j n w| ≤ _
  unfold RowTableCarrier.value
  split
  · rename_i hi
    let i : ℕ × Bool := Classical.choose hi
    have h : w ∈ admitted p c j n i := Classical.choose_spec hi
    change w ∈ (if max 1024 j ≤ i.1 then RowTableCarrier.carrier p c i.1 i.2 n else ∅) at h
    have hk₀ : max 1024 j ≤ i.1 := by
      by_contra hh
      rw [ite_eq_right hh] at h
      exact h.elim
    rw [ite_eq_left hk₀] at h
    exact admittedTable_price_bound p x E hk₀ h
  · have he : 0 ≤ (freeTotal c.hbar w).1 := by
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun k _ => mul_nonneg c.quantum.le (norm_nonneg _)
    rw [abs_zero]
    exact mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg p.price.1.le _)
      (Real.sqrt_nonneg _))) he

private def ordinaryTableObservable (x : Realized c) {j : ℕ}
    (E : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) j) : ShellObservable (ℝ × ℝ) where
  value n k := ((RowTableCarrier.tableObservable p c x E).value n k, (freeTotal c.hbar k).1)
  measurable n := ((RowTableCarrier.tableObservable p c x E).measurable n).prodMk
    (measurable_fst.comp ((ShellObservable.charge c.hbar).measurable n))
  perm n τ k := Prod.ext ((RowTableCarrier.tableObservable p c x E).perm n τ k)
    (congrArg Prod.fst ((ShellObservable.charge c.hbar).perm n τ k))

/-- A single ordinary second power pays both successive global-table
applications. The multiplier is independent of the shell, scale and copy. -/
theorem globalTable_secondGraph_of_ordinary (x : Realized c) {j : ℕ}
    (E : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) j)
    {v z : x.H.E} (hz : Graph (x.F.energy.power 2) v z) :
    ∃ w y, Graph (GlobalTableSpectrum.spectrum p x E).operator v w ∧
      Graph (GlobalTableSpectrum.spectrum p x E).operator w y ∧
      ‖y‖ ≤ (44 / (p.κ ^ (-8/3 : ℝ) * c.mass)) ^ 2 * ‖z‖ := by
  let A := ordinaryTableObservable p x E
  let S := RowTableSpectrum.sectors x
  let T := RowTableCarrier.tableObservable p c x E
  let f := freq ^ 2
  have hf : Measurable f := freqMeas.pow_const 2
  have hg := powerMeas 2
  have hZ : Graph ((A.spectral S).mult (powerSymbol 2 ∘ Prod.snd)) v z :=
    (A.spectral_graph S (hg.comp measurable_snd) v z).mpr
      ((QG.Scalar.Scattering.fock_energy_graph_wave x.F hg v z).mp hz)
  let C : ℝ := 44 / (p.κ ^ (-8/3 : ℝ) * c.mass)
  have hC : 0 ≤ C := div_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg p.price.1.le _)
    (Real.sqrt_nonneg _))
  have hDom : ∀ᵐ m ∂(A.spectral S).law v, ‖f m.1‖ ≤ C ^ 2 * ‖powerSymbol 2 m.2‖ := by
    have hMeas : MeasurableSet {m : ℝ × ℝ | ‖f m.1‖ ≤ C ^ 2 * ‖powerSymbol 2 m.2‖} :=
      measurableSet_le (hf.comp measurable_fst).norm (measurable_const.mul (hg.comp measurable_snd).norm)
    rw [A.spectral_law, Measure.ae_sum_iff]
    intro i
    rw [ae_map_iff (A.label_measurable i).aemeasurable hMeas]
    refine ae_of_all _ fun k => ?_
    let e := (freeTotal c.hbar k).1
    have he : 0 ≤ e := by
      change 0 ≤ (freeTotal c.hbar k).1
      rw [freeTotal_time]
      exact Finset.sum_nonneg fun j _ => mul_nonneg c.quantum.le (norm_nonneg _)
    have hk := globalTable_value_bound p x E i.1 k
    change ‖f (T.value i.1 k)‖ ≤ C ^ 2 * ‖powerSymbol 2 e‖
    rw [show ‖f (T.value i.1 k)‖ = |T.value i.1 k| ^ 2 by
      simp only [f, Pi.pow_apply, norm_pow, freq, Complex.norm_real, Real.norm_eq_abs]]
    rw [powerSymbol, Complex.norm_real, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hk.trans (mul_le_mul_of_nonneg_left (by linarith) hC)) 2
  obtain ⟨y, hy, hnorm⟩ := graphOfDomination (hf.comp measurable_fst) (hg.comp measurable_snd)
    hZ (sq_nonneg C) hDom
  have hy' : Graph ((T.spectral S).mult f) v y :=
    (T.spectral_graph S hf v y).mpr ((A.spectral_graph S (hf.comp measurable_fst) v y).mp hy)
  obtain ⟨w, hw, y', hy'', he⟩ := (iteratedGraph_iff (T.spectral S) freqMeas 2 v y).mpr hy'
  subst y'
  exact ⟨w, y, hw, hy'', hnorm⟩

section RejectedColumn

open ScalarModel.Null ScalarModel.BH.Driven Witness QG.Canonical.BH.Driven

variable {p} {x : Realized c} {f : Factors x} {field : ScalarModel.Field x} {j : ℝ}
variable {F : Barrier} {B : QG.Canonical.BH.System field f j F}
variable {A : QG.Canonical.BH.Occupation B} {M : Body.Assignment f p}

/-- The ordinary graph on the full pre-receipt column is sufficient for
both second moments used to price its literal compressed-band rejection.
The source exponent and the two constants are common to every run, elapsed
date, offset and input. -/
theorem outgoingBody_rejectedGraph_of_globalTable_moment
    (hAssigned : Assigned x f) {first : ℕ}
    (E : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) first)
    (hTable : M.table = GlobalTableSpectrum.spectrum p x E) :
    ∃ a ≥ (2 : ℝ), ∃ K > (0 : ℝ), ∃ G > (0 : ℝ),
      ∀ {i : Bool} {R : ℝ} {h : R ≥ A.first} {d : Mesh} {ε C δ : ℝ}
        {Q : Plan M A i h d ε C δ} {r : Q.Settings}
        (V : Run Q r) (q ρ : ℝ) (u : Q.load.H.E) (y z : x.H.E)
        {N k L D : ℝ} (_hR : 0 < R) (_hL : 0 ≤ L) (_hD : 0 ≤ D),
      let v := x.J.symm (V.commands.row.leaving q ρ u)
      let P := M.compressed.P (Icc (R / 2) (2 * R))
      M.P false v = v → Graph M.table.operator v y →
      ‖v - P v‖ ≤ L * R ^ (-(2 * N + k)) * ‖u‖ →
      Graph (x.F.energy.power a) v z → ‖z‖ ≤ D * R ^ k * ‖u‖ →
      ∃ w, Graph (housingMassSpectrum x).operator (x.J (v - P v)) w ∧
        ‖w - x.J (y - P y)‖ ≤ (Real.sqrt (L * (K * D)) + Real.sqrt (L * (G * D))) *
          R ^ (-N) * ‖u‖ := by
  obtain ⟨a, _, K, hK, hBare⟩ := assigned_outgoingBody_price_rejected_secondGraph x hAssigned E M hTable
  let J : ℝ := (44 / (p.κ ^ (-8/3 : ℝ) * c.mass)) ^ 2
  have hJ : 0 < J := pow_pos (div_pos (by norm_num) (mul_pos
    (Real.rpow_pos_of_pos p.price.1 _) (Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)))) _
  refine ⟨max 2 a, le_max_left _ _, K, hK, 2 * J, by positivity, ?_⟩
  intro i R h d ε C δ Q r V q ρ u y z N k L D hR hL hD v P hv hy htail hz hnorm
  have hpos := (freeOrbit x.F c.quantum).positive
  obtain ⟨za, hza, hzaN⟩ := powerMono hpos (le_max_right 2 a) hz
  obtain ⟨z₂, hz₂, hz₂N⟩ := powerMono hpos (le_max_left 2 a) hz
  obtain ⟨w, v₂, hw, hw₂, hwN⟩ := hBare measurableSet_Icc hv hy hza
  obtain ⟨y', y₂, hy', hy₂, hyN⟩ := globalTable_secondGraph_of_ordinary p x E hz₂
  rw [← hTable] at hy' hy₂
  rw [graphUnique hy' hy] at hy₂
  have htable : ‖y₂ - P y₂‖ ≤ (2 * J * D) * R ^ k * ‖u‖ := by
    have hcut : ‖P y₂‖ ≤ ‖y₂‖ := (fromSpectral M.compressed).toEvents.contract measurableSet_Icc y₂
    calc
      _ ≤ ‖y₂‖ + ‖P y₂‖ := norm_sub_le _ _
      _ ≤ 2 * ‖y₂‖ := by linarith only [hcut]
      _ ≤ 2 * (J * ‖z₂‖) := mul_le_mul_of_nonneg_left hyN (by norm_num)
      _ ≤ 2 * (J * (D * R ^ k * ‖u‖)) := by gcongr; exact hz₂N.trans hnorm
      _ = _ := by ring
  have hbare : ‖v₂‖ ≤ (K * D) * R ^ k * ‖u‖ := by
    calc
      _ ≤ K * ‖za‖ := hwN
      _ ≤ K * (D * R ^ k * ‖u‖) := mul_le_mul_of_nonneg_left (hzaN.trans hnorm) hK.le
      _ = _ := by ring
  exact outgoingBody_rejectedGraph_of_secondGraphs V q ρ u y hR hL
    (mul_nonneg hK.le hD) (mul_nonneg (by positivity) hD)
    ⟨hv, hy, htail, ⟨y₂, hy₂, htable⟩, w, v₂, hw, hw₂, hbare⟩

/-- The retained fixed-price comparison and one ordinary-power estimate on
the full outgoing column give the true graph on that original column.
The compressed mask preserves the false row by its exact table identity. -/
theorem outgoingBody_trueGraph_of_globalTable_moment
    (hAssigned : Assigned x f) {first : ℕ}
    (E : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3 : ℝ)) first)
    (hTable : M.table = GlobalTableSpectrum.spectrum p x E) :
    ∃ a ≥ (2 : ℝ), ∃ K > (0 : ℝ), ∃ G > (0 : ℝ),
      ∀ {i : Bool} {R : ℝ} {h : R ≥ A.first} {d : Mesh} {ε C δ : ℝ}
        {Q : Plan M A i h d ε C δ} {r : Q.Settings}
        (V : Run Q r) (q ρ : ℝ) (u : Q.load.H.E) (y z : x.H.E)
        {N k L D Perr : ℝ} (_hR : 0 < R) (_hL : 0 ≤ L) (_hD : 0 ≤ D) (_hPerr : 0 ≤ Perr),
      (∀ v z : x.H.E, M.fixed v = v → M.compressed.P (Icc (R / 2) (2 * R)) v = v →
        Graph M.compressed.operator v z →
        ∃ w, Graph (housingMassSpectrum x).operator (x.J v) w ∧ ‖w - x.J z‖ ≤ Perr * ‖v‖) →
      let v := x.J.symm (V.commands.row.leaving q ρ u)
      let P := M.compressed.P (Icc (R / 2) (2 * R))
      M.P false v = v → Graph M.table.operator v y →
      ‖v - P v‖ ≤ L * R ^ (-(2 * N + k)) * ‖u‖ →
      Graph (x.F.energy.power a) v z → ‖z‖ ≤ D * R ^ k * ‖u‖ →
      ∃ e, ‖e‖ ≤ (Perr + (Real.sqrt (L * (K * D)) + Real.sqrt (L * (G * D))) * R ^ (-N)) * ‖u‖ ∧
        Graph (housingMassSpectrum x).operator (V.commands.row.leaving q ρ u) (x.J y + e) ∧
        Graph x.D.energy.operator (V.commands.row.leaving q ρ u) (c.mass • (x.J y + e)) := by
  obtain ⟨a, ha, K, hK, G, hG, hresidual⟩ :=
    outgoingBody_rejectedGraph_of_globalTable_moment (A := A) hAssigned E hTable
  refine ⟨a, ha, K, hK, G, hG, ?_⟩
  intro i R h d ε C δ Q r V q ρ u y z N k L D Perr hR hL hD hPerr hbase v P hv hy htail hz hnorm
  let U := Icc (R / 2) (2 * R)
  have hU : MeasurableSet U := measurableSet_Icc
  have hkeep : M.P false (P v) = P v := by
    change M.P false (M.compressed.P U v) = M.compressed.P U v
    rw [outgoingBody_compressedCut_eq_table_of_false_row M hv hy hU]
    have he := DFunLike.congr_fun (M.spectral U hU false).1.eq v
    change M.P false (M.table.P U v) = M.table.P U (M.P false v) at he
    rwa [hv] at he
  have hgKeep : Graph M.table.operator (P v) (M.table.P U y) := by
    change Graph M.table.operator (M.compressed.P U v) (M.table.P U y)
    rw [outgoingBody_compressedCut_eq_table_of_false_row M hv hy hU]
    exact projectionGraph hU freqMeas hy
  have hf := (outgoingBody_compressedGraph_of_false_row hkeep hgKeep).1
  have hr := hresidual V q ρ u y z hR hL hD hv hy htail hz hnorm
  obtain ⟨e, hn, hg, hg'⟩ := outgoingBody_trueGraph_of_principalPrice V q ρ u y hPerr hbase
    ⟨hv, hy, hf, hr⟩
  exact ⟨e, by rwa [add_mul], hg, hg'⟩

end RejectedColumn

end QG.Scalar.Records
