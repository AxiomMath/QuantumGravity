import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCarrier
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonInstalledGram
import QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningProfiles
import QG.Scalar.Scattering.Radial.OccupationRadialPhase

/-! Orthogonality of the occupied polygon columns to the original
clock-free footprint, with independent measurable charge cuts. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView
open QG.Boson QG.Recognition
open QG.Canonical.BH.IdleLaw (Opening PolygonRead Feed polygonMeasure)
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Microscopic.PhysicalOrderedOldSeparation

open PhysicalPolygonResidualSupport (ClockFree clockFreeCut clockFreeCut_wave clockFree_iff_fixed)
open PhysicalPolygonRead (IsOccupied Coefficients jointCut jointCut_wave occupied_jointCut)
open PhysicalPolygonRowClosure (rowMaskCLM rowMaskCLM_ae rowClosure rowClosure_minimal)
open private inner_eq_zero_of_wave_products from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonInstalledGram
open private sectors from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRead

variable {c : Constants} {x : Realized c} {s : QG.ScalarModel.BH.IdleLaw.Setting}

/-- The original polygon occupation includes at least one physical TT clock leg. -/
theorem occupied_clock_nonempty {μ : Measure Mat3} {shape : Shape41 → Order}
    {A : Chart s μ shape} {n : ℕ} {k : Shell n} {j : Spins n} (h : Occupied A c k j) :
    (clockParticles c (r s.1) k j).Nonempty := by
  obtain ⟨i, l, a, ha, hTT, hscalar, hclock⟩ := h
  refine ⟨i 0, ?_⟩
  change i 0 ∈ {l | l ∈ clockParticles c (r s.1) k j}
  rw [hclock]
  exact Or.inl (mem_range_self _)

/-- Occupied polygon vectors are annihilated by the zero-clock cut. -/
theorem cut_eq_zero_of_occupied {μ : Measure Mat3} {shape : Shape41 → Order}
    {A : Chart s μ shape} {v : x.H.E} (h : IsOccupied A v) :
    clockFreeCut x s v = 0 := by
  apply (sectors x).ext
  intro n
  filter_upwards [h n, clockFreeCut_wave (s := s) n v, QG.Scalar.Fields.wave_zero (sectors x) n]
    with k hk hcut hz
  funext j
  change x.F.wave n (clockFreeCut x s v) k j = x.F.wave n 0 k j
  rw [hcut, show x.F.wave n 0 k j = 0 from congrFun hz j]
  by_cases hv : x.F.wave n v k j = 0
  · simp [hv]
  · rw [ite_eq_right (occupied_clock_nonempty (hk j hv)).ne_empty]

/-- The zero-clock sector remains fixed after an arbitrary measurable
charge cut in the original Cartesian Fock measure. -/
theorem clockFree_jointCut {S : Set Four} (hS : MeasurableSet S) {v : x.H.E}
    (hv : ClockFree x s v) : ClockFree x s (jointCut (s := s) hS v) := by
  intro n
  filter_upwards [hv n, jointCut_wave (s := s) hS n v] with k hk hcut j hne
  exact hk j (fun hz => hne (by rw [hcut, hz]; split_ifs <;> rfl))

/-- The two spectral supports are orthogonal on the full Fock space. -/
theorem inner_eq_zero_of_cut {u v : x.H.E}
    (hu : clockFreeCut x s u = 0) (hv : ClockFree x s v) :
    ⟪u, v⟫_ℂ = 0 := by
  apply inner_eq_zero_of_wave_products
  intro n
  filter_upwards [clockFreeCut_wave (s := s) n u, hv n, QG.Scalar.Fields.wave_zero (sectors x) n]
    with k hcut hfree hz j
  rw [hu] at hcut
  by_cases h : clockParticles c (r s.1) k j = ∅
  · exact Or.inl ((ite_eq_left h).symm.trans ((hcut j).symm.trans (congrFun hz j)))
  · exact Or.inr (not_not.mp fun hne => h (hfree j hne))

/-- The occupied and old columns remain orthogonal under independent charge cuts. -/
theorem occupied_clockFree_inner_jointCuts {μ : Measure Mat3} {shape : Shape41 → Order}
    {A : Chart s μ shape} {u v : x.H.E} (hu : IsOccupied A u) (hv : ClockFree x s v)
    {S T : Set Four} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    ⟪jointCut (s := s) hS u, jointCut (s := s) hT v⟫_ℂ = 0 :=
  inner_eq_zero_of_cut (cut_eq_zero_of_occupied (occupied_jointCut A hS hu))
    (clockFree_jointCut hT hv)

section Rows

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {P : Opening B s}

private def rowClockCut : Coefficients P →L[ℂ] Coefficients P :=
  (clockFreeCut x s).compLpL 2 (polygonMeasure P.frame.μ)

private def clockFreeRows : Submodule ℂ (Coefficients P) :=
  (rowClockCut (P := P) - ContinuousLinearMap.id ℂ _).ker

private theorem mem_clockFreeRows (v : Coefficients P) :
    v ∈ clockFreeRows (P := P) ↔ ∀ᵐ q ∂polygonMeasure P.frame.μ, ClockFree x s (v q) := by
  change rowClockCut v - v = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro hv
    filter_upwards [(clockFreeCut x s).coeFn_compLpL v] with q hq
    exact (clockFree_iff_fixed _).2 (hq.symm.trans (congrArg (fun a : Coefficients P => a q) hv))
  · intro hv
    apply Lp.ext
    filter_upwards [(clockFreeCut x s).coeFn_compLpL v, hv] with q hq hfree
    exact hq.trans ((clockFree_iff_fixed _).1 hfree)

private theorem rowClockCut_mask {S : Set Four} (hS : MeasurableSet S) (v : Coefficients P) :
    rowClockCut (rowMaskCLM hS v) = rowMaskCLM hS (rowClockCut v) := by
  apply Lp.ext
  filter_upwards [(clockFreeCut x s).coeFn_compLpL (rowMaskCLM hS v),
    (clockFreeCut x s).coeFn_compLpL v, rowMaskCLM_ae hS v, rowMaskCLM_ae hS (rowClockCut v)]
    with q hc hv hm hm'
  change rowClockCut (rowMaskCLM hS v) q = _ at hc
  change rowClockCut v q = _ at hv
  rw [hc, hm, hm', PhysicalPolygonRead.rowMask, PhysicalPolygonRead.rowMask]
  change clockFreeCut x s (if PhysicalPolygonRead.baseCharge q ∈ S then v q else 0) =
    if PhysicalPolygonRead.baseCharge q ∈ S then rowClockCut v q else 0
  split_ifs <;> simp [hv]

/-- Closed span generated by applying all measurable physical charge
masks to the given polygon coefficient columns. -/
def maskedRowClosure (Y : Set (Coefficients P)) : Submodule ℂ (Coefficients P) :=
  (Submodule.span ℂ
    {v | ∃ (S : Set Four) (hS : MeasurableSet S) (u : Coefficients P), u ∈ Y ∧
      v = rowMaskCLM hS u}).topologicalClosure

/-- The closed span of the old coefficient columns inherits the pointwise
clock-free support on the original polygon measure. -/
theorem maskedRowClosure_clockFree {Y : Set (Coefficients P)}
    (hY : ∀ v ∈ Y, ∀ᵐ q ∂polygonMeasure P.frame.μ, ClockFree x s (v q))
    {v : Coefficients P} (hv : v ∈ maskedRowClosure Y) :
    ∀ᵐ q ∂polygonMeasure P.frame.μ, ClockFree x s (v q) := by
  apply (mem_clockFreeRows v).1
  apply Submodule.topologicalClosure_minimal _ _ (ContinuousLinearMap.isClosed_ker _)
    hv
  apply Submodule.span_le.mpr
  rintro _ ⟨S, hS, u, hu, rfl⟩
  have hfix : rowClockCut u = u := sub_eq_zero.mp ((mem_clockFreeRows u).2 (hY u hu))
  change rowClockCut (rowMaskCLM hS u) - rowMaskCLM hS u = 0
  rw [rowClockCut_mask, hfix, sub_self]

/-- An occupied-valued family has zero pairing with the closed old row
space after all independent measurable masks on both sides. -/
theorem maskedRowClosure_inner_eq_zero {U V : Set (Coefficients P)}
    {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}
    (hU : ∀ u ∈ U, ∀ᵐ q ∂polygonMeasure P.frame.μ, IsOccupied A (u q))
    (hV : ∀ v ∈ V, ∀ᵐ q ∂polygonMeasure P.frame.μ, ClockFree x s (v q))
    {u v : Coefficients P} (hu : u ∈ maskedRowClosure U) (hv : v ∈ maskedRowClosure V) :
    ⟪u, v⟫_ℂ = 0 := by
  have hKer : u ∈ (rowClockCut (P := P)).ker := by
    apply Submodule.topologicalClosure_minimal _ _ (ContinuousLinearMap.isClosed_ker _) hu
    apply Submodule.span_le.mpr
    rintro _ ⟨S, hS, a, ha, rfl⟩
    change rowClockCut (rowMaskCLM hS a) = 0
    rw [rowClockCut_mask, ← map_zero (rowMaskCLM hS)]
    congr 1
    apply Lp.ext
    filter_upwards [(clockFreeCut x s).coeFn_compLpL a, hU a ha,
      Lp.coeFn_zero (E := x.H.E) (p := 2) (μ := polygonMeasure P.frame.μ)]
      with q hq ho hz
    exact hq.trans ((cut_eq_zero_of_occupied ho).trans hz.symm)
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [(clockFreeCut x s).coeFn_compLpL u, maskedRowClosure_clockFree hV hv,
    Lp.coeFn_zero (E := x.H.E) (p := 2) (μ := polygonMeasure P.frame.μ)] with q hq hvq hz
  have hu0 : rowClockCut u = 0 := hKer
  exact inner_eq_zero_of_cut (hq.symm.trans
    ((congrArg (fun a : Coefficients P => a q) hu0).trans hz)) hvq

end Rows

section Old

open QG.Canonical QG.ScalarModel.Null
open PhysicalPolygonRowClosure (mask mask_ae)
open private below_scalar_clock no_clock_iff from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonResidualSupport

/-- The old working frequency plateau lies below the first clock
frequency, uniformly over settings of sufficiently large dyads. -/
theorem eventually_oldFrequency_below_clock :
    ∀ᶠ j in atTop, ∀ s : QG.ScalarModel.BH.IdleLaw.Setting, s.1 = j →
      ∀ h ∈ Precut.oldFrequency s, h < r s.1 ^ (54 / 100 : ℝ) := by
  filter_upwards [openingFrequency_support_eventually (show (0 : ℝ) < 1 by norm_num),
    eventually_ge_atTop (1 : ℕ)] with j hband hj s hs h hh
  have hsupport : h ∈ tsupport (openingFrequency s) :=
    subset_tsupport _ (by simp [Function.mem_support, openingFrequency_working s hh])
  have hle := (hband s hs hsupport).2
  rw [hs] at *
  have hr : 1 < r j := by
    unfold r
    exact one_lt_pow₀ (by norm_num) (by omega)
  norm_num at hle
  exact hle.trans_lt (by simpa using Real.one_lt_rpow hr (show (0 : ℝ) < 54 / 100 by norm_num))

private theorem oldFrequency_measurable : MeasurableSet (Precut.oldFrequency s) :=
  measurableSet_Icc.preimage (measurable_const.mul measurable_id)

private def oldAmplitudeCut : RealFrameAmbient →L[ℂ] RealFrameAmbient :=
  mask ((oldFrequency_measurable (s := s)).preimage
    (measurable_const.mul continuous_norm.measurable :
      Measurable (frequency c)))

private theorem oldAmplitudeCut_iff {a : Amp} (ha : Amplitude a) :
    oldAmplitudeCut (c := c) (s := s) (ampLp a) = ampLp a ↔
    ∀ᵐ k ∂volume, frequency c k ∉ Precut.oldFrequency s → ∀ i, a k i = 0 := by
  let E := frequency c ⁻¹' Precut.oldFrequency s
  have hE : MeasurableSet E := oldFrequency_measurable.preimage
    (measurable_const.mul continuous_norm.measurable)
  have hm := mask_ae hE (ampLp a)
  have hz := frameRep_ampLp ha
  constructor
  · intro h
    filter_upwards [hm, hz] with k hmk hzk hk i
    change k ∉ E at hk
    change mask hE (ampLp a) = ampLp a at h
    rw [h, indicator_of_notMem hk] at hmk
    exact (congrFun hzk i).symm.trans (congrArg (fun z : RealFrameFibre => z i) hmk)
  · intro h
    apply Lp.ext
    filter_upwards [hm, hz, h] with k hmk hzk hk
    change mask hE (ampLp a) k = ampLp a k
    rw [hmk]
    by_cases hb : k ∈ E
    · rw [indicator_of_mem hb]
    · rw [indicator_of_notMem hb]
      apply PiLp.ext
      intro i
      exact ((congrFun hzk i).trans (hk hb i)).symm

private theorem finite_oldModes_supported {H : Harmonics} {L : Finset Multiplet}
    {n : ℕ} (m : Fin n → QG.ScalarModel.Null.ModeIndex) (g : Fin n → Wave)
    (h : ∀ i, Precut.oldTest s L (m i) (g i)) (k : Space3)
    (hk : frequency c k ∉ Precut.oldFrequency s) (i : Component) :
    (∑ j, Precut.oldMode c H (m j) (g j)) k i = 0 := by
  rw [Finset.sum_apply, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  have hg : g j ‖c.length • k‖ = 0 := by
    by_contra hn
    have hb := (h j).2.2 (subset_tsupport _ hn)
    have hlen : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
    exact hk (by simpa only [frequency, norm_smul, Real.norm_of_nonneg hlen.le] using hb)
  simp [Precut.oldMode, QG.ScalarModel.dilate, QG.ScalarModel.BH.mode, hg]

/-- Norm closure of the original old multiplets preserves the literal
one-particle frequency support in the laboratory measure. -/
theorem oldAmplitude_supported {H : Harmonics} {L : Finset Multiplet}
    {a : Amp} (ha : Amplitude a) (h : Precut.oldAmplitude c H s L a) :
    ∀ᵐ k ∂volume, frequency c k ∉ Precut.oldFrequency s → ∀ i, a k i = 0 := by
  apply (oldAmplitudeCut_iff ha).1
  let C := oldAmplitudeCut (c := c) (s := s)
  let K : Set RealFrameAmbient := {u | C u = u}
  have hclosed : IsClosed K := isClosed_eq C.continuous continuous_id
  apply hclosed.closure_subset
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨n, m, g, hg, herr⟩ := h (ε / 2) (by positivity)
  let b : Amp := ∑ i, Precut.oldMode c H (m i) (g i)
  have hb : Amplitude b := by
    change Amplitude (∑ i ∈ (Finset.univ : Finset (Fin n)), Precut.oldMode c H (m i) (g i))
    apply Finset.sum_induction _ Amplitude
    · exact fun _ _ => amplitude_add
    · exact zero_amplitude
    · exact fun i _ => (hg i).2
  refine ⟨ampLp b, (oldAmplitudeCut_iff hb).2
    (ae_of_all _ fun k hk i => finite_oldModes_supported m g (fun j => (hg j).1) k hk i), ?_⟩
  rw [dist_eq_norm, ← ampLp_sub ha hb, ampLp_norm (amplitude_sub ha hb)]
  exact herr.trans_lt (by linarith)

private theorem old_exponential_clockFree {H : Harmonics} {L : Finset Multiplet}
    {a : Amp} (ha : Amplitude a) (h : Precut.oldAmplitude c H s L a)
    (hband : ∀ t ∈ Precut.oldFrequency s, t < r s.1 ^ (54 / 100 : ℝ)) :
    ClockFree x s (x.F.expVec a) := by
  intro n
  have hf (i : Fin n) := Measure.quasiMeasurePreserving_eval
    (fun _ : Fin n => (volume : Measure Space3)) i
  have hs : ∀ᵐ k : Shell n ∂volume, ∀ i,
      frequency c (k i) ∉ Precut.oldFrequency s → ∀ l, a (k i) l = 0 :=
    ae_all_iff.2 fun i => (hf i).ae (oldAmplitude_supported ha h)
  filter_upwards [x.F.exponential a ha n, hs] with k hk hsk j hn
  apply (no_clock_iff (s := s)).2
  intro i hi
  have hout : frequency c (k i) ∉ Precut.oldFrequency s :=
    fun hm => below_scalar_clock (s := s) (hband _ hm) (j i) hi
  apply hn
  rw [hk, exponentialSector, Finset.prod_eq_zero (Finset.mem_univ i) (hsk i hout (j i)), zero_div]

/-- The existing old band projection has clock-free range once its
original working plateau is below the occupied clock band. -/
theorem oldBand_clockFree {H : Harmonics} {L : Finset Multiplet}
    {radial : ℝ → ℝ} {price : ℝ} (D : Precut.Data x H s radial price L)
    (hband : ∀ t ∈ Precut.oldFrequency s, t < r s.1 ^ (54 / 100 : ℝ)) (v : x.H.E) :
    ClockFree x s (D.oldBand v) := by
  apply (clockFree_iff_fixed _).2
  have hop : clockFreeCut x s * D.oldBand = D.oldBand := by
    apply ContinuousLinearMap.ext_on x.F.total
    rintro _ ⟨a, ha, rfl⟩
    change clockFreeCut x s (D.oldBand (x.F.expVec a)) = D.oldBand (x.F.expVec a)
    rw [D.expBand a ha]
    exact (clockFree_iff_fixed _).1 (old_exponential_clockFree (D.keepRange a ha).1
      (D.keepRange a ha).2 hband)
  exact congrArg (fun A : Op x.H => A v) hop

private theorem numberCut_clockFree {v : x.H.E} (h : ClockFree x s v) :
    ClockFree x s (Precut.numberCut x s v) := by
  intro n
  filter_upwards [h n, x.F.count (Icc 0 (r s.1 ^ (17 / 8 : ℝ))) measurableSet_Icc n v]
    with k hk hw j hne
  exact hk j (fun hz => hne (by
    unfold Precut.numberCut
    rw [hw]
    split_ifs <;> simp [hz]))

private theorem energyBand_clockFree {S : Set ℝ} (hS : MeasurableSet S) {v : x.H.E}
    (h : ClockFree x s v) : ClockFree x s (x.F.energy.P S v) := by
  intro n
  rw [x.F.totalEnergy S hS]
  filter_upwards [h n, x.F.particles (Prod.fst ⁻¹' S) (measurable_fst hS) n v]
    with k hk hw j hne
  exact hk j (fun hz => hne (by rw [hw]; split_ifs <;> simp [hz]))

/-- The literal pre-cut of the old travelling coefficients has zero
clock occupation. No support assumption on the uncut input is needed. -/
theorem precut_clockFree {H : Harmonics} {L : Finset Multiplet}
    {radial : ℝ → ℝ} {price : ℝ} (D : Precut.Data x H s radial price L)
    (hband : ∀ t ∈ Precut.oldFrequency s, t < r s.1 ^ (54 / 100 : ℝ))
    (v : Precut.Space x.H) : ∀ᵐ q ∂volume, ClockFree x s (D.apply v q) := by
  filter_upwards [D.apply_ae v] with q hq
  rw [hq]
  change ClockFree x s (Precut.energyCut x s price (Precut.numberCut x s
    (D.oldBand (D.fourier.symm (Precut.retainFourier s (D.fourier (D.guarded v))) q))))
  exact energyBand_clockFree (measurableSet_le
    ((continuous_id.div_const _).sub continuous_const).abs.measurable measurable_const)
      (numberCut_clockFree (oldBand_clockFree D hband _))

/-- The old free phase keeps all clock-free coefficient fibres. -/
theorem fly_clockFree (t : ℝ) {v : x.H.E} (hv : ClockFree x s v) :
    ClockFree x s (QG.Canonical.BH.OldSource.fly x t v) := by
  intro n
  filter_upwards [hv n,
    QG.Scalar.Scattering.fock_energy_bounded_wave x.F (forwardBB c.hbar (c.length * t)) n v]
    with k hk hphase j hne
  exact hk j (fun hz => hne (by
    change x.F.wave n (x.F.energy.bounded (forward c.hbar (c.length * t)) v) k j = 0
    rw [hphase]
    simp [hz]))

end Old

section Application

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {P : Opening B s}
  {b : Radius} {p : Body.Calibration b}

/-- On the actual polygon read, the focus annihilates the zero-clock
old footprint and each of its measurable charge restrictions. -/
theorem focus_jointCut_eq_zero (K : PolygonRead P) {v : x.H.E} (hv : ClockFree x s v)
    {S : Set Four} (hS : MeasurableSet S) : K.focus (jointCut (s := s) hS v) = 0 := by
  apply ext_inner_left ℂ
  intro u
  rw [inner_zero_right]
  calc
    ⟪u, K.focus (jointCut (s := s) hS v)⟫_ℂ =
        ⟪K.focus u, jointCut (s := s) hS v⟫_ℂ :=
      (K.projection.1.isSymmetric u (jointCut (s := s) hS v)).symm
    _ = 0 := inner_eq_zero_of_cut (cut_eq_zero_of_occupied (K.physical.occupied u))
      (clockFree_jointCut hS hv)

/-- The precise old travelling coefficient used in the original feed
remains clock-free at the original time and recoil coordinates. -/
theorem oldFeed_clockFree (G : Feed p P)
    (hband : ∀ t ∈ QG.Canonical.Precut.oldFrequency s, t < r s.1 ^ (54 / 100 : ℝ))
    (j : Fin P.orient) (v : x.H.E) :
    ∀ᵐ q : Four ∂volume, ClockFree x s
      (QG.Canonical.BH.OldSource.fly x q.1 (G.precut.apply (G.old j v) q)) :=
  (precut_clockFree G.precut hband (G.old j v)).mono fun _ hq => fly_clockFree _ hq

open private lifted_action forward_continuous restore_continuous free_le restore_le
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2

/-- The old travelling column transported by its literal free phase and
the common spatial translation is square integrable in the original coordinates. -/
theorem oldFeedRestored_memLp (G : Feed p P) (j : Fin P.orient) (v : x.H.E) :
    MemLp (fun q : Four => restore x 0 q.2
      (QG.Canonical.BH.OldSource.fly x q.1 (G.precut.apply (G.old j v) q))) 2 volume := by
  let u := G.precut.apply (G.old j v)
  have hFly : AEStronglyMeasurable
      (fun q : Four => QG.Canonical.BH.OldSource.fly x q.1 (u q)) volume :=
    lifted_action (T := fun v t => x.F.free (c.length * t) v)
      (fun _ => ContinuousLinearMap.continuous _)
      (fun v => ((forward_continuous x.F.energy c.hbar v).comp
        (continuous_const.mul continuous_id)).stronglyMeasurable)
      measurable_fst (Lp.aestronglyMeasurable u)
  refine (Lp.memLp u).mono
    (lifted_action (T := fun v X => restore x 0 X v)
      (fun _ => ContinuousLinearMap.continuous _)
      (fun v => (restore_continuous v).stronglyMeasurable) measurable_snd hFly) ?_
  exact ae_of_all _ fun q => (restore_le _ _).trans (free_le _ _)

/-- The same clock-free support holds in recoil Fourier coordinates for
the old travelling column with the common translation. -/
theorem oldFeedRecoil_clockFree (G : Feed p P)
    (hband : ∀ t ∈ QG.Canonical.Precut.oldFrequency s, t < r s.1 ^ (54 / 100 : ℝ))
    (j : Fin P.orient) (v : x.H.E) :
    let u := (oldFeedRestored_memLp G j v).toLp _
    ∀ᵐ q ∂volume, ClockFree x s (G.recoil.fourier u q) := by
  dsimp only
  apply PhysicalPolygonResidualSupport.recoil_clockFree
  filter_upwards [(oldFeedRestored_memLp G j v).coeFn_toLp, oldFeed_clockFree G hband j v]
    with q hq hv
  rw [hq]
  exact PhysicalPolygonResidualSupport.restore_clockFree 0 q.2 hv

/-- The actual installed clock read annihilates each cut of the original
old travelling coefficient, for every incident vector and orientation. -/
theorem focus_oldFeed_eq_zero (G : Feed p P) (K : PolygonRead P)
    (hband : ∀ t ∈ QG.Canonical.Precut.oldFrequency s, t < r s.1 ^ (54 / 100 : ℝ))
    (j : Fin P.orient) (v : x.H.E) {S : Set Four} (hS : MeasurableSet S) :
    ∀ᵐ q : Four ∂volume, K.focus (jointCut (s := s) hS
      (QG.Canonical.BH.OldSource.fly x q.1 (G.precut.apply (G.old j v) q))) = 0 :=
  (oldFeed_clockFree G hband j v).mono fun _ hq => focus_jointCut_eq_zero K hq hS

/-- On the recoil representation the occupied focus and the original old
travelling coefficient have zero Gram after independent charge cuts. -/
theorem focus_oldFeedRecoil_inner_jointCuts (G : Feed p P) (K : PolygonRead P)
    (hband : ∀ t ∈ QG.Canonical.Precut.oldFrequency s, t < r s.1 ^ (54 / 100 : ℝ))
    (j : Fin P.orient) (v u : x.H.E) {S T : Set Four}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    let old := G.recoil.fourier ((oldFeedRestored_memLp G j v).toLp _)
    ∀ᵐ q ∂volume, ⟪jointCut (s := s) hS (K.focus u), jointCut (s := s) hT (old q)⟫_ℂ = 0 :=
  (oldFeedRecoil_clockFree G hband j v).mono fun _ hq =>
    occupied_clockFree_inner_jointCuts (K.physical.occupied u) hq hS hT

end Application

section Opening

open PhysicalOrderedCoefficientMap (orderedCoefficientMap orderedCoefficientMap_clockFree)

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {b : Radius} {p : Body.Calibration b}
  {copies : ℕ} (D : PhysicalShapeDyads.Family B copies) (q : Fin copies) (l : D.Late)
  (E : PhysicalStationaryOpening.Inputs B l.val.val)

local notation "O" => (PhysicalStationaryOpening.opening D q l E)

/-- The closed masked row space of the original synthesized residual
coefficients has the same clock-free support at every slot. -/
theorem orderedCoefficient_rowClosure_clockFree (G : Feed p O) (z : QG.ScalarModel.BH.IdleLaw.Slot)
    (hw : PhysicalPolygonResidualSupport.Windows l.val.val G.bodies.C)
    {v : Coefficients O}
    (hv : v ∈ maskedRowClosure (range (orderedCoefficientMap D q l E G z))) :
    ∀ᵐ a ∂polygonMeasure (O).frame.μ, ClockFree x l.val.val (v a) := by
  apply maskedRowClosure_clockFree _ hv
  rintro _ ⟨u, rfl⟩
  exact orderedCoefficientMap_clockFree D q l E G z u hw

/-- If the installed packed read is the synthesized coefficient on its
original columns, its own closed row space has the same residual support. -/
theorem packed_rowClosure_clockFree (G : Feed p O) (z : QG.ScalarModel.BH.IdleLaw.Slot)
    (hw : PhysicalPolygonResidualSupport.Windows l.val.val G.bodies.C)
    (I : PhysicalPolygonRead.Insertion O) (V : (I.space z).E → x.H.E)
    (hRead : ∀ u, I.read z u = orderedCoefficientMap D q l E G z (V u))
    {v : Coefficients O} (hv : v ∈ rowClosure I z) :
    ∀ᵐ a ∂polygonMeasure (O).frame.μ, ClockFree x l.val.val (v a) := by
  apply (mem_clockFreeRows v).1
  apply rowClosure_minimal I z (clockFreeRows (P := O))
    (ContinuousLinearMap.isClosed_ker _) _ _ hv
  · intro u
    rw [hRead]
    exact (mem_clockFreeRows _).2 (orderedCoefficientMap_clockFree D q l E G z (V u) hw)
  · intro S hS u hu
    have hfix : rowClockCut (P := O) u = u := sub_eq_zero.mp hu
    change rowClockCut (P := O) (rowMaskCLM hS u) - rowMaskCLM hS u = 0
    rw [rowClockCut_mask, hfix, sub_self]

end Opening

end QG.Scalar.Microscopic.PhysicalOrderedOldSeparation
