import QG.Scalar.BlackHoles.Microscopic.Emission.MainProjectedThird
import QG.Scalar.BlackHoles.Microscopic.Emission.MainPrefixFlight

/-! Original-path bounds for the remaining off-main conditional third
absolute moments in the Volume V score transport. -/

noncomputable section

open Set Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal Topology

namespace QG.Scalar.Microscopic.OffMainThird

open QG.Scalar.Evaporation
open AutonomousMomentTransport AutonomousMomentBudget TerminalWalkScore
open MainProjectedThird MainPrefix MainMassReference MainMassFlight
open AutonomousScoreLimit (Cut)
open private words mem_words sourceLevel paths mem_paths levelAt_stationary sum_words_one
  from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentTransport
open private occupationBox from QG.Scalar.BlackHoles.Microscopic.Residence.CavityCapacity
open private index_ge_of_mem mass_mono from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached
open private centeredThird_le_rawThird scale_third from QG.Scalar.BlackHoles.Microscopic.Emission.MainProjectedThird

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

private theorem terminal_mode {m : ℕ} {w : IdleLaw.Word} (hw : terminal d m w)
    {i : Bin} (hi : i ∈ w.support) : i.1 = monopole := by
  obtain ⟨_, a, b, _, hwords⟩ := hw
  by_contra hmode
  have hne (k : ℕ) : (monopole, k) ≠ i := fun h => hmode (congrArg Prod.fst h).symm
  have hz : w i = 0 := by
    rw [hwords]
    simp [Finset.sum_apply, hne]
  exact (Finsupp.mem_support_iff.mp hi) hz

private theorem positiveWord_mode (g : Gates F d) {m : ℕ} {w : IdleLaw.Word}
    (hm : m ∈ stationaryUsed d) (hw : 0 < transition g m w)
    {i : Bin} (hi : i ∈ w.support) : i.1 ∈ insert monopole d.list := by
  rcases hm with hzero | hmain | hlow | hboundary
  · have hstrict := stationaryTransition_strict hw (fun h => by simp [h] at hi)
    change m = 0 at hzero
    omega
  · have h := (g.slots.bands m i).mp ((stationaryTransition_ordinary (Or.inl hmain) hw).2 hi)
    simp [listed, hmain] at h
    exact Finset.mem_insert_of_mem h.2.1
  · have h := (g.slots.bands m i).mp ((stationaryTransition_ordinary (Or.inr hlow) hw).2 hi)
    by_cases hm : main d m
    · simp [listed, hm] at h
      exact Finset.mem_insert_of_mem h.2.1
    · simp [listed, hm, hlow] at h
      exact Finset.mem_insert.mpr (Or.inl h.2.1)
  · have hterm := stationaryTransition_terminal hboundary hw (fun h => by simp [h] at hi)
    exact Finset.mem_insert.mpr (Or.inl (terminal_mode hterm hi))

/-- All positive original words fit in one occupation box at each
prescribed stationary level. The box includes the empty word and the
terminal fitted words on the monopole. -/
theorem wordSupportCard_le_chargeBox (g : Gates F d) {m : ℕ} (hm : m ∈ stationaryUsed d) :
    wordSupportCard g m ≤ (m + 1) ^ ((d.list.card + 1) * m) := by
  let I : Finset Bin := (insert monopole d.list).product (Finset.Icc 1 m)
  have hI : ∀ i ∈ I, 0 < i.2 := fun i hi =>
    (Finset.mem_Icc.mp (Finset.mem_product.mp hi).2).1
  let e : ↥(words g m) ↪ CavityWords I m :=
    ⟨fun w =>
      let hw := (mem_words g hm w.val).mp w.property
      let hcharge := stationaryTransition_charge hw
      ⟨w.val, (fun i hi => Finset.mem_product.mpr ⟨positiveWord_mode g hm hw hi,
        Finset.mem_Icc.mpr ⟨hcharge.2 _ hi, (index_ge_of_mem hi).trans hcharge.1⟩⟩), hcharge.1⟩,
      fun w v h => Subtype.ext (congrArg (fun u : CavityWords I m => u.val) h)⟩
  have hbox := Fintype.card_le_of_injective ((occupationBox hI) ∘ e)
    ((occupationBox hI).injective.comp e.injective)
  have hcap : I.card ≤ (d.list.card + 1) * m := by
    change ((insert monopole d.list) ×ˢ Finset.Icc 1 m).card ≤ _
    rw [Finset.card_product, Nat.card_Icc]
    simp only [Nat.add_sub_cancel]
    exact Nat.mul_le_mul_right _ (Finset.card_insert_le _ _)
  have hsupport : wordSupportCard g m ≤ (m + 1) ^ I.card := by
    simpa [wordSupportCard] using hbox
  exact hsupport.trans (Nat.pow_le_pow_right (by omega) hcap)

private theorem support_le_exp (g : Gates F d) {m : ℕ} (hm : m ∈ stationaryUsed d)
    {K : ℝ} (hK : (d.list.card : ℝ) ≤ K) :
    (wordSupportCard g m : ℝ) ≤ Real.exp ((K + 1) * ((m : ℝ) + 1) ^ 2) := by
  have hK₀ : 0 ≤ K := (Nat.cast_nonneg _).trans hK
  let u := (m : ℝ) + 1
  have hu : 1 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < u by linarith)
  have hlog₀ := Real.log_nonneg hu
  have hbox : (wordSupportCard g m : ℝ) ≤ u ^ ((d.list.card + 1) * m) := by
    dsimp [u]
    exact_mod_cast wordSupportCard_le_chargeBox g hm
  refine hbox.trans ((Real.log_le_iff_le_exp (pow_pos (by linarith) _)).mp ?_)
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ((K + 1) * u) * u := mul_le_mul
      (mul_le_mul (by linarith only [hK]) (by simp [u]) (Nat.cast_nonneg _) (by positivity))
      (by linarith only [hlog]) hlog₀ (by positivity)
    _ = _ := by ring

/-- A polynomial in the largest reached level bounds the actual third
absolute moment of a bounded row uniformly over prescribed stationary
levels. This bound allows arbitrarily small positive word probabilities. -/
theorem rawAndCenteredThird_le (g : Gates F d) {m : ℕ} (hm : m ∈ stationaryUsed d)
    (hs : 0 ≤ spacing s) {K D P : ℝ} (hK : (d.list.card : ℝ) ≤ K) (hD : 0 ≤ D)
    (hmass : IdleLaw.mass s m ≤ P) (row : Fin 2 → ℝ) (hrow : ∀ i, |row i| ≤ D) :
    let U := P + 2 * (K + 1) * ((m : ℝ) + 1) ^ 2
    let B := (D * U) ^ 3 + 216 * (D * (P + 1)) ^ 3
    transitionMean g m (fun w => |rawProjection s row (transition g m) w| ^ 3) ≤ B ∧
      transitionMean g m (fun w => |projectedInnovation g row m w| ^ 3) ≤ 8 * B := by
  let v := 2 * (K + 1) * ((m : ℝ) + 1) ^ 2
  have hP : 0 ≤ P := (mul_nonneg (Nat.cast_nonneg _) hs).trans hmass
  have hK₀ : 0 ≤ K := (Nat.cast_nonneg _).trans hK
  have hv : 1 ≤ v := by
    have hbase : 1 ≤ ((m : ℝ) + 1) ^ 2 :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    calc
      _ ≤ 2 * (K + 1) * 1 := by linarith
      _ ≤ v := mul_le_mul_of_nonneg_left hbase (by positivity)
  have hmassOne : transitionMean g m (fun w => if w ∉ (∅ : Finset IdleLaw.Word) then (1 : ℝ) else 0) ≤ 1 := by
    simp [transitionMean, smul_eq_mul, sum_words_one g hm]
  have hthird := rawProjection_bad_moment_le g hs hm row ∅ (k := 3) (by decide) hv hmassOne
  simp only [Finset.notMem_empty] at hthird
  have hdebit₀ : 0 ≤ debitBound s m row :=
    mul_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hs)
  have hdebit : debitBound s m row ≤ D * P :=
    mul_le_mul (hrow 0) hmass (mul_nonneg (Nat.cast_nonneg _) hs) hD
  have hlow : (debitBound s m row + |row 1| * v) ^ 3 ≤ (D * (P + v)) ^ 3 := by
    apply pow_le_pow_left₀ (add_nonneg hdebit₀ (mul_nonneg (abs_nonneg _) (by linarith))) _ 3
    rw [mul_add]
    exact add_le_add hdebit (mul_le_mul_of_nonneg_right (hrow 1) (by linarith))
  have hhigh : (debitBound s m row + |row 1|) ^ 3 ≤ (D * (P + 1)) ^ 3 := by
    apply pow_le_pow_left₀ (add_nonneg hdebit₀ (abs_nonneg _)) _ 3
    rw [mul_add, mul_one]
    exact add_le_add hdebit (hrow 1)
  have hcard := support_le_exp g hm hK
  have hsurp : (wordSupportCard g m : ℝ) * (216 * Real.exp (-v / 2)) ≤ 216 := calc
    _ ≤ Real.exp ((K + 1) * ((m : ℝ) + 1) ^ 2) * (216 * Real.exp (-v / 2)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add, show (K + 1) * ((m : ℝ) + 1) ^ 2 + -v / 2 = 0 by
        unfold v; ring, Real.exp_zero, mul_one]
  have hbound : projectionTailBudget g m row 3 v 1 ≤
      (D * (P + v)) ^ 3 + 216 * (D * (P + 1)) ^ 3 := by
    unfold projectionTailBudget
    norm_num only [mul_one, show (2 * (3 : ℝ)) ^ 3 = 216 by norm_num]
    exact add_le_add hlow ((mul_le_mul hhigh hsurp (by positivity) (by positivity)).trans_eq (mul_comm _ _))
  exact ⟨hthird.trans hbound, (centeredThird_le_rawThird g hm row).trans
    (mul_le_mul_of_nonneg_left (hthird.trans hbound) (by norm_num))⟩

/-- A uniform per-contact polynomial under a physical mass bound, with
the row bound on its two coefficients. -/
def momentConstant (K D : ℝ) : ℝ :=
  8 * ((D * (2 + 8 * (K + 1))) ^ 3 + 216 * (3 * D) ^ 3)

theorem stationaryThird_le_massPower (g : Gates F d) {m : ℕ} (hm : m ∈ stationaryUsed d)
    {K D : ℝ} (hK : (d.list.card : ℝ) ≤ K) (hD : 0 ≤ D)
    (hM : 1 ≤ s.2.1) (hL : 1 ≤ length₂ s) (hLM : length₂ s ≤ s.2.1)
    (hmass : IdleLaw.mass s m ≤ 2 * s.2.1) (row : Fin 2 → ℝ) (hrow : ∀ i, |row i| ≤ D) :
    transitionMean g m (fun w => |projectedInnovation g row m w| ^ 3) ≤
      momentConstant K D * s.2.1 ^ 18 := by
  let M := s.2.1
  let L := length₂ s
  have hMp : 0 < M := by linarith
  have hLp : 0 < L := by linarith
  have hK₀ : 0 ≤ K := (Nat.cast_nonneg _).trans hK
  have hs : 0 ≤ spacing s := div_nonneg (by positivity) (mul_nonneg hMp.le hLp.le)
  have hidx : (m : ℝ) ≤ M ^ 3 := by
    have hx : (m : ℝ) * (2 * Real.pi / (M * L)) ≤ 2 * M := hmass
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos hMp hLp)] at hx
    have hπ : 1 ≤ Real.pi := by linarith only [Real.pi_gt_three]
    have hmπ := mul_le_mul_of_nonneg_left hπ (show 0 ≤ (m : ℝ) from Nat.cast_nonneg _)
    have hlift : (m : ℝ) ≤ M ^ 2 * L := by nlinarith only [hx, hmπ]
    calc
      _ ≤ M ^ 2 * L := hlift
      _ ≤ M ^ 3 := by rw [pow_succ M 2]; gcongr
  have hbase : (m : ℝ) + 1 ≤ 2 * M ^ 3 := by linarith only [hidx, one_le_pow₀ hM (n := 3)]
  have hpow : M ≤ M ^ 6 := le_self_pow₀ hM (by decide)
  have hpow₁ : 1 ≤ M ^ 6 := one_le_pow₀ hM
  have hlow : 2 * M + 2 * (K + 1) * ((m : ℝ) + 1) ^ 2 ≤
      (2 + 8 * (K + 1)) * M ^ 6 := calc
    _ ≤ 2 * M ^ 6 + 2 * (K + 1) * (2 * M ^ 3) ^ 2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hpow (by norm_num))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase 2) (by positivity))
    _ = _ := by ring
  have hhigh : 2 * M + 1 ≤ 3 * M ^ 6 := by linarith only [hpow, hpow₁]
  have hthird := (rawAndCenteredThird_le g hm hs hK hD hmass row hrow).2
  refine hthird.trans ?_
  unfold momentConstant
  have hlow₀ : 0 ≤ D * (2 * M + 2 * (K + 1) * ((m : ℝ) + 1) ^ 2) := by positivity
  have hhigh₀ : 0 ≤ D * (2 * M + 1) := by positivity
  calc
    _ ≤ 8 * ((D * ((2 + 8 * (K + 1)) * M ^ 6)) ^ 3 + 216 * (D * (3 * M ^ 6)) ^ 3) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (pow_le_pow_left₀ hlow₀ (mul_le_mul_of_nonneg_left hlow hD) 3)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hhigh₀ (mul_le_mul_of_nonneg_left hhigh hD) 3)
            (by norm_num))) (by norm_num)
    _ = _ := by ring

private theorem eventExpectation_le (W : Cut F) (event : WordPath W.steps → Prop)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hevent : eventMass W.gates W.steps W.initial event ≤ ENNReal.ofReal ε) :
    expectation W.domain W.gates W.steps W.initial
      (fun w => if event w then (1 : ℝ) else 0) ≤ ε := by
  apply (ENNReal.ofReal_le_ofReal_iff hε).mp
  unfold expectation
  rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => by
    simp only [smul_eq_mul]
    split_ifs <;> simp [pathWeight_nonneg])]
  refine (Finset.sum_le_sum (g := fun w =>
    if event w then ENNReal.ofReal (pathWeight W.gates W.steps W.initial w) else 0)
    fun w _ => ?_).trans ((ENNReal.sum_le_tsum _).trans hevent)
  simp only [smul_eq_mul]
  split_ifs <;> simp

/-- Bound the exact off-main expectation by the original-path mass of
any event covering all visits sourced outside the main band. -/
theorem offMainThird_le_of_event (W : Cut F) (event : WordPath W.steps → Prop)
    {ε cap : ℝ} (hε : 0 ≤ ε) (hcap : 0 ≤ cap)
    (hevent : eventMass W.gates W.steps W.initial event ≤ ENNReal.ofReal ε)
    (hcover : ∀ j < W.steps, ∀ w, 0 < pathWeight W.gates W.steps W.initial w →
      ¬ main W.mesh (sourceLevel W.initial j w) → event w)
    (hthird : ∀ j < W.steps, ∀ l ≤ W.initial, l ∈ stationaryUsed W.mesh → ¬ main W.mesh l →
      transitionMean W.gates l (fun a => |projectedInnovation W.gates (W.row j) l a| ^ 3) ≤ cap) :
    offMainThird W ≤ (W.steps : ℝ) * (cap * ε) := by
  have hev := eventExpectation_le W event hε hevent
  have hlocal (j : ℕ) (hj : j < W.steps) :
      expectation W.domain W.gates W.steps W.initial (fun w =>
        let l := sourceLevel W.initial j w
        if main W.mesh l then 0 else
          transitionMean W.gates l (fun a => |projectedInnovation W.gates (W.row j) l a| ^ 3)) ≤
        cap * expectation W.domain W.gates W.steps W.initial (fun w => if event w then (1 : ℝ) else 0) := by
    simp only [expectation, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    obtain ⟨hstat, hle⟩ := levelAt_stationary W.domain W.gates W.initial_mem hj.le
      ((mem_paths W.domain W.gates W.initial_mem w).mp hw)
    have hp := (mem_paths W.domain W.gates W.initial_mem w).mp hw
    rw [mul_left_comm cap]
    apply mul_le_mul_of_nonneg_left _ hp.le
    by_cases hm : main W.mesh (sourceLevel W.initial j w)
    · simp only [hm, ite_true]
      split_ifs <;> simp [hcap]
    · simp only [hm, ite_false, hcover j hj w hp hm, ite_true, mul_one]
      have hs : sourceLevel W.initial j w = levelAt W.initial hj.le w := by
        rw [sourceLevel, dite_eq_left hj]
      exact hthird j hj _ (hs ▸ hle) (hs ▸ hstat) hm
  unfold offMainThird
  calc
    _ ≤ ∑ j ∈ Finset.range W.steps, cap * ε := Finset.sum_le_sum fun j hj =>
      (hlocal j (Finset.mem_range.mp hj)).trans (mul_le_mul_of_nonneg_left hev hcap)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- On a fitted compact-interior physical flight, the exact off-main
third moment has arbitrary power decay after multiplying by the cube
of the Cut radius. The fitted mass reference and the scaled row are
those of the original Cut. -/
theorem offMainThird_eventually_le_rpow (F : Barrier) (modes : Finset ModeIndex)
    (ρ a xlo H K D Y E margin p : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hxlo : 0 < xlo)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hD : 0 ≤ D) (hY : 0 < Y) (hE : 0 ≤ E)
    (hmargin : 0 < margin) :
    ∃ M₀ : ℝ, ∀ W : Cut F, M₀ ≤ W.setting.2.1 →
      ρ ≤ W.mesh.rate → a ≤ W.mesh.low → xlo ≤ W.mesh.x₀ → W.mesh.high ≤ H →
      (W.mesh.list.card : ℝ) ≤ K → W.mesh.list ⊆ modes →
      IdleLaw.mass W.setting W.initial ≤ 2 * W.setting.2.1 →
      W.contactLength = length₂ W.setting →
      (∀ j < W.steps, ∀ i, |W.radius * W.row j i| ≤ D) →
      ∀ {lo : ℝ} (flight : RateBand (mainMassRate W.mesh F) lo
        (IdleLaw.mass W.setting W.initial / W.setting.2.1)),
      flight.eulerConstant ≤ E → W.mesh.x₀ + margin ≤ lo →
      (W.steps : ℝ) * (W.contactLength / W.setting.2.1 ^ 2) ≤ Y →
      (W.steps : ℝ) * (W.contactLength / W.setting.2.1 ^ 2) ≤ flight.duration →
      (∀ j ≤ W.steps, W.reference j 0 = physicalSample flight j) →
      offMainThird W ≤ W.setting.2.1 ^ (-p) / W.radius ^ 3 := by
  let q := p + 21
  let C := momentConstant K D
  have hC : 0 ≤ C := by unfold C momentConstant; positivity
  obtain ⟨Mflight, hflight⟩ := eventually_deviationMass_le_rpow F modes
    ρ a xlo H K Y E margin q hρ ha hxlo hH hK hY hE hmargin
  have hgrowth := Real.tendsto_log_atTop.eventually
    ((Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop (1 : ℝ))
  obtain ⟨Mlarge, hlarge⟩ := eventually_atTop.1
    (hgrowth.and ((Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)).and
      (eventually_ge_atTop (max 1 (Y * C)))))
  refine ⟨max Mflight Mlarge, ?_⟩
  intro W hMs hr hlo hx hhi hcard hmodes hentry hlength hrow lo flight hEflight hmarginflight
    htime₀ hduration₀ hfit
  let M := W.setting.2.1
  let L := length₂ W.setting
  have ⟨hgrow, hlog, hsize⟩ := hlarge M ((le_max_right _ _).trans hMs)
  have hM : 1 ≤ M := (le_max_left _ _).trans hsize
  have hMp : 0 < M := by linarith
  have hL : 1 ≤ L := one_le_pow₀ hlog
  have hLM : L ≤ M := by
    rw [Real.exp_log hMp, le_div_iff₀ (sq_pos_of_pos (show 0 < Real.log M by linarith)), one_mul] at hgrow
    exact hgrow
  have htime : (W.steps : ℝ) * physicalStep W.setting ≤ Y := by
    simpa only [physicalStep, hlength] using htime₀
  have hduration : (W.steps : ℝ) * physicalStep W.setting ≤ flight.duration := by
    simpa only [physicalStep, hlength] using hduration₀
  have hn : (W.steps : ℝ) ≤ Y * M ^ 2 := calc
    _ ≤ (W.steps : ℝ) * L := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
    _ ≤ _ := by
      change (W.steps : ℝ) * (L / M ^ 2) ≤ Y at htime
      rwa [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hMp)] at htime
  let e := deviationEvent W.setting W.steps W.initial (fun j => W.reference j 0) margin
  have hdev := hflight ((le_max_left _ _).trans hMs) W.mesh hr hlo hx hhi hcard hmodes
    W.gates W.steps W.initial hentry flight hEflight hmarginflight htime hduration
  have hevent : eventMass W.gates W.steps W.initial e ≤ ENNReal.ofReal (M ^ (-q)) := by
    refine (eventMass_le W.gates W.steps W.initial (a := e) (fun w _ hw => ?_)).trans hdev
    obtain ⟨j, hj, hdiff⟩ := hw
    exact ⟨j, hj, by simpa only [hfit j hj] using hdiff⟩
  have hcover (j : ℕ) (hj : j < W.steps) (w : WordPath W.steps)
      (hw : 0 < pathWeight W.gates W.steps W.initial w)
      (hnot : ¬ main W.mesh (sourceLevel W.initial j w)) : e w := by
    rw [sourceLevel, dite_eq_left hj] at hnot
    have hreach := levelAt_stationary W.domain W.gates W.initial_mem hj.le hw
    have hupper : IdleLaw.mass W.setting (levelAt W.initial hj.le w) ≤ 2 * M :=
      (mass_mono W.domain.spacing_pos.le hreach.2).trans hentry
    have hlower : IdleLaw.mass W.setting (levelAt W.initial hj.le w) / M < W.mesh.x₀ :=
      (div_lt_iff₀ hMp).mpr (lt_of_not_ge (fun h => hnot ⟨h, hupper⟩))
    have href : W.mesh.x₀ + margin ≤ W.reference j 0 := by
      rw [hfit j hj.le]
      exact hmarginflight.trans (flight.position_mem ((j : ℝ) * physicalStep W.setting)).1
    refine ⟨j, hj.le, ?_⟩
    rw [abs_sub_comm]
    exact (show margin < W.reference j 0 - IdleLaw.mass W.setting (levelAt W.initial hj.le w) / M by
      linarith only [hlower, href]).trans_le (le_abs_self _)
  let cap := C * M ^ 18 / W.radius ^ 3
  have hcap : 0 ≤ cap := div_nonneg (mul_nonneg hC (pow_nonneg hMp.le 18)) (pow_nonneg W.radius_pos.le 3)
  have hlocal (j : ℕ) (hj : j < W.steps) (l : ℕ) (hl : l ≤ W.initial)
      (hstat : l ∈ stationaryUsed W.mesh) :
      transitionMean W.gates l (fun w => |projectedInnovation W.gates (W.row j) l w| ^ 3) ≤ cap := by
    have hmass := (mass_mono W.domain.spacing_pos.le hl).trans hentry
    have hthird := stationaryThird_le_massPower W.gates hstat hcard hD hM hL hLM hmass
      (fun i => W.radius * W.row j i) (hrow j hj)
    rw [scale_third, abs_of_pos W.radius_pos] at hthird
    exact (le_div_iff₀ (pow_pos W.radius_pos 3)).mpr (by simpa only [mul_comm] using hthird)
  have he₀ : 0 ≤ M ^ (-q) := Real.rpow_nonneg hMp.le _
  have hpay := offMainThird_le_of_event W e he₀ hcap hevent hcover
    (fun j hj l hl hstat _ => hlocal j hj l hl hstat)
  calc
    _ ≤ (W.steps : ℝ) * (cap * M ^ (-q)) := hpay
    _ ≤ (Y * M ^ 2) * (cap * M ^ (-q)) := mul_le_mul_of_nonneg_right hn (mul_nonneg hcap he₀)
    _ = (Y * C) * (M ^ 20 * M ^ (-q)) / W.radius ^ 3 := by unfold cap; ring
    _ = (Y * C) * M ^ (-p - 1) / W.radius ^ 3 := by
      have heq : M ^ (20 : ℕ) * M ^ (-q) = M ^ (-p - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hMp]
        congr 1
        dsimp [q]
        norm_num
        ring
      rw [heq]
    _ ≤ M * M ^ (-p - 1) / W.radius ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hsize)
        (Real.rpow_nonneg hMp.le _)) (pow_nonneg W.radius_pos.le 3)
    _ = _ := by
      have heq : M * M ^ (-p - 1) = M ^ (-p) := calc
        _ = M ^ (1 : ℝ) * M ^ (-p - 1) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hMp]; congr 1; ring
      rw [heq]

end QG.Scalar.Microscopic.OffMainThird
