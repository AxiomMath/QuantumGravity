import QG.Scalar.Dynamics.Einstein.MovingFrames.ActualDifferentiable
import QG.Oscillator.Powers

/-! Twice differentiating the literal response at a fixed physical scale. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private responseActualMarkLetters responseWordUnitary_append
  from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private mid_letter_cases mid_letter_price
  from QG.Scalar.Dynamics.Einstein.Rotations.MiddleInsertion
open private response_actual_entry_smooth from QG.Scalar.Dynamics.Einstein.MovingFrames.ActualDifferentiable
open private response_stone_group response_stone_continuous response_moving_clock_deriv
  from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

variable {c : Constants} {x : Realized c}

private abbrev CutBound (x : Realized c) (m : ℕ) (u : x.H.E) (C : ℝ) : Prop :=
  x.F.energy.graphBound m (x.J.symm u) C

private def CutSmooth (x : Realized c) (u : x.H.E) : Prop :=
  ∀ m : ℕ, ∃ y, Graph (x.F.energy.power m) (x.J.symm u) y

private def CutPrice (x : Realized c) (U : x.H.E → x.H.E) : Prop :=
  ∀ m : ℕ, ∃ k : ℕ, ∃ C ≥ (0 : ℝ), ∀ {u y : x.H.E},
    Graph (x.F.energy.power k) (x.J.symm u) y → CutBound x m (U u) (C * ‖y‖)

private structure CutJet (x : Realized c) (z d : ℝ → x.H.E) : Prop where
  value : ∀ t, CutSmooth x (z t)
  slope : ∀ t, CutSmooth x (d t)
  remainder : ∀ (b : ℝ) (m : ℕ), ∃ C ≥ (0 : ℝ),
    ∀ᶠ h in 𝓝 (0 : ℝ), CutBound x m (z (b+h) - z b - h • d b) (C*h^2)
  slopeDiff : ∀ b, DifferentiableAt ℝ d b

private theorem cutBound_zero (m : ℕ) : CutBound x m 0 0 := by
  change x.F.energy.graphBound m (x.J.symm 0) 0
  rw [map_zero]
  exact ⟨0, graphMem.mpr (Submodule.zero_mem _), norm_zero.le⟩

private theorem cutBound_norm {v : x.H.E} {C : ℝ} (h : CutBound x 0 v C) : ‖v‖ ≤ C := by
  obtain ⟨y, hy, hN⟩ := h
  rw [Nat.cast_zero, powerZero] at hy
  rw [← x.J.symm.norm_map v, hy]
  exact hN

private theorem cutBound_add {m : ℕ} {u v : x.H.E} {C D : ℝ}
    (hu : CutBound x m u C) (hv : CutBound x m v D) : CutBound x m (u+v) (C+D) := by
  obtain ⟨p, hp, hpN⟩ := hu
  obtain ⟨q, hq, hqN⟩ := hv
  refine ⟨p+q, ?_, (norm_add_le _ _).trans (add_le_add hpN hqN)⟩
  rw [map_add]
  exact graphMem.mpr ((x.F.energy.power m).graph.add_mem (graphMem.mp hp) (graphMem.mp hq))

private theorem cutBound_smul {m : ℕ} {u : x.H.E} {C : ℝ}
    (h : CutBound x m u C) (a : ℝ) : CutBound x m (a • u) (|a| * C) := by
  obtain ⟨p, hp, hpN⟩ := h
  refine ⟨a • p, ?_, ?_⟩
  · rw [map_real_smul x.J.symm x.J.symm.continuous]
    exact Cutoffs.scaleGraph hp a
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hpN (abs_nonneg a)

private theorem cutBound_apply {k m : ℕ} {U : x.H.E → x.H.E} {C A : ℝ}
    (hC : 0 ≤ C) (hU : ∀ {v y : x.H.E}, Graph (x.F.energy.power k) (x.J.symm v) y →
      CutBound x m (U v) (C * ‖y‖)) {v : x.H.E} (hv : CutBound x k v A) :
    CutBound x m (U v) (C * A) := by
  obtain ⟨y, hy, hN⟩ := hv
  obtain ⟨z, hz, hzN⟩ := hU hy
  exact ⟨z, hz, hzN.trans (mul_le_mul_of_nonneg_left hN hC)⟩

private theorem CutPrice.smooth {U : x.H.E → x.H.E} (hU : CutPrice x U)
    {v : x.H.E} (hv : CutSmooth x v) : CutSmooth x (U v) := by
  intro m
  obtain ⟨k, C, _, h⟩ := hU m
  obtain ⟨y, hy⟩ := hv k
  obtain ⟨z, hz, _⟩ := h hy
  exact ⟨z, hz⟩

private theorem CutPrice.comp {U V : x.H.E → x.H.E} (hU : CutPrice x U)
    (hV : CutPrice x V) : CutPrice x (fun v => U (V v)) := by
  intro m
  obtain ⟨j, A, hA, hOne⟩ := hU m
  obtain ⟨k, B, hB, hTwo⟩ := hV j
  refine ⟨k, A*B, mul_nonneg hA hB, fun hy => ?_⟩
  rw [mul_assoc]
  exact cutBound_apply hA hOne (hTwo hy)

private theorem actual_near_small {L : ℝ} (hL : 0 < L) :
    ∀ᶠ h in 𝓝 (0 : ℝ), |h| * L ≤ 1 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (one_div_pos.mpr hL)] with r hr
  have H : |r| < 1 / L := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hr
  exact (le_div_iff₀ hL).mp H.le

private theorem actual_group_price {A : Spectrum x.H} {U : ℝ → Unitary x.H x.H}
    (hU : Stone A U) {L : ℝ} (hL : 0 < L)
    (hSmall : ∀ b : ℝ, |b| * L ≤ 1 → CutPrice x (U b)) (b : ℝ) : CutPrice x (U b) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|b| * L)
  have hNpos : 0 < (N : ℝ) := (mul_nonneg (abs_nonneg b) hL.le).trans_lt hN
  let t := b / N
  have ht : |t| * L ≤ 1 := by
    dsimp only [t]
    rw [abs_div, abs_of_pos hNpos, div_mul_eq_mul_div, div_le_one hNpos]
    exact hN.le
  have hRepeat (n : ℕ) : CutPrice x (U (n*t)) := by
    induction n with
    | zero =>
      simpa only [Nat.cast_zero, zero_mul] using hSmall 0 (by simp)
    | succ n ih =>
      have hC := (hSmall t ht).comp ih
      have he (v : x.H.E) : U t (U (n*t) v) = U ((n+1 : ℕ)*t) v := by
        rw [response_stone_group hU, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm t]
      simpa only [he] using hC
  have hNt : (N : ℝ) * t = b := by dsimp only [t]; field_simp
  exact hNt ▸ hRepeat N

private theorem actual_deriv_of_remainder {z : ℝ → x.H.E} {b : ℝ} {d : x.H.E}
    (h : ∃ C ≥ (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ),
      CutBound x 0 (z (b+t) - z b - t • d) (C*t^2)) : HasDerivAt z d b := by
  obtain ⟨C, _, h⟩ := h
  have hBig : (fun t : ℝ => z (b+t) - z b - t • d) =O[𝓝 (0 : ℝ)] (fun t => t^2) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [h] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg t)]
    exact cutBound_norm ht
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  exact hBig.trans_isLittleO (by simpa only [pow_one] using
    (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by decide : 1 < 2)))

private theorem actual_constant_jet (v : x.H.E) (hv : CutSmooth x v) :
    CutJet x (fun _ => v) (fun _ => 0) := by
  refine ⟨fun _ => hv, fun _ m => ?_, fun b m => ?_, fun _ => differentiableAt_const _⟩
  · obtain ⟨z, hz, _⟩ := cutBound_zero (x := x) m
    exact ⟨z, hz⟩
  · refine ⟨0, le_rfl, Eventually.of_forall fun t => ?_⟩
    simpa only [sub_self, smul_zero, sub_zero, zero_mul] using cutBound_zero (x := x) m

private theorem actual_fixed_jet {z d : ℝ → x.H.E} (h : CutJet x z d)
    (U : Unitary x.H x.H) (hU : CutPrice x U) :
    CutJet x (fun t => U (z t)) (fun t => U (d t)) := by
  refine ⟨fun t => hU.smooth (h.value t), fun t => hU.smooth (h.slope t), ?_, ?_⟩
  · intro b m
    obtain ⟨k, A, hA, hPrice⟩ := hU m
    obtain ⟨C, hC, hRem⟩ := h.remainder b k
    refine ⟨A*C, mul_nonneg hA hC, ?_⟩
    filter_upwards [hRem] with t ht
    rw [← map_real_smul U U.continuous, ← map_sub, ← map_sub, mul_assoc]
    exact cutBound_apply hA hPrice ht
  · intro b
    let T := U.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
    exact (T.hasFDerivAt.comp_hasDerivAt b (h.slopeDiff b).hasDerivAt).differentiableAt

private theorem actual_generator_jet {A : Spectrum x.H} {z d g : ℝ → x.H.E}
    (h : CutJet x z d) (hg : ∀ b, Graph A.operator (z b) (g b))
    (hGen : ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ {u y : x.H.E},
      Graph (x.F.energy.power ((m+1 : ℕ) : ℝ)) (x.J.symm u) y →
      ∃ e, Graph A.operator u e ∧ CutBound x m e (C * ‖y‖)) :
    (∀ b, CutSmooth x (g b)) ∧ (∀ b, DifferentiableAt ℝ g b) := by
  constructor
  · intro b m
    obtain ⟨C, _, H⟩ := hGen m
    obtain ⟨y, hy⟩ := h.value b (m+1)
    obtain ⟨e, he, v, hv, _⟩ := H hy
    exact ⟨v, graphUnique he (hg b) ▸ hv⟩
  · intro b
    obtain ⟨A₀, hA₀, H⟩ := hGen 0
    obtain ⟨y, hy⟩ := h.slope b 1
    obtain ⟨e, he, _⟩ := H hy
    apply (actual_deriv_of_remainder (d := e) ?_).differentiableAt
    obtain ⟨C, hC, hRem⟩ := h.remainder b 1
    refine ⟨A₀*C, mul_nonneg hA₀ hC, ?_⟩
    filter_upwards [hRem] with t ht
    obtain ⟨q, hq, hqN⟩ := ht
    obtain ⟨r, hr, w, hw, hwN⟩ := H hq
    have hr' := graphSub (graphSub (hg (b+t)) (hg b)) (Cutoffs.scaleGraph he t)
    exact ⟨w, graphUnique hr hr' ▸ hw,
      hwN.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hqN hA₀)⟩


private theorem actual_stone_jet {A : Spectrum x.H} {U : ℝ → Unitary x.H x.H}
    (hU : Stone A U) {L : ℝ} (hL : 0 < L)
    (hSmall : ∀ m : ℕ, ∃ k : ℕ, ∃ C ≥ (0 : ℝ), ∀ t : ℝ, |t| * L ≤ 1 →
      ∀ {u y : x.H.E}, Graph (x.F.energy.power k) (x.J.symm u) y →
      CutBound x m (U t u) (C * ‖y‖))
    (hGen : ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ {u y : x.H.E},
      Graph (x.F.energy.power ((m+1 : ℕ) : ℝ)) (x.J.symm u) y →
      ∃ e, Graph A.operator u e ∧ CutBound x m e (C * ‖y‖))
    (hTaylor : ∀ {u e : x.H.E}, CutSmooth x u → Graph A.operator u e → ∀ m : ℕ,
      ∃ C ≥ (0 : ℝ), ∃ D ≥ (0 : ℝ),
        ∀ t : ℝ, |t| * L ≤ 1 →
          CutBound x m (U t u - u) (C * |t|) ∧
          CutBound x m (U t u - u - t • (Complex.I • e)) (D*t^2))
    {z d : ℝ → x.H.E} (h : CutJet x z d) :
    ∃ dOut, CutJet x (fun t => U t (z t)) dOut := by
  have hPrice (t : ℝ) : CutPrice x (U t) :=
    actual_group_price hU hL (fun s hs m => by
      obtain ⟨k, C, hC, hP⟩ := hSmall m
      exact ⟨k, C, hC, hP s hs⟩) t
  obtain ⟨_, _, hGen₀⟩ := hGen 0
  have hDom {v : x.H.E} (hv : CutSmooth x v) : ∃ e, Graph A.operator v e := by
    obtain ⟨q, hq⟩ := hv 1
    obtain ⟨e, he, _⟩ := hGen₀ hq
    exact ⟨e, he⟩
  choose g hg using fun t : ℝ => hDom (h.value t)
  obtain ⟨hgSmooth, hgDiff⟩ := actual_generator_jet h hg hGen
  let d₀ (t : ℝ) := Complex.I • g t + d t
  have hd₀ (t : ℝ) : CutSmooth x (d₀ t) := by
    intro m
    obtain ⟨p, hp⟩ := hgSmooth t m
    obtain ⟨q, hq⟩ := h.slope t m
    refine ⟨Complex.I • p + q, ?_⟩
    dsimp only [d₀]
    rw [map_add, map_smul]
    exact graphMem.mpr ((x.F.energy.power m).graph.add_mem
      ((x.F.energy.power m).graph.smul_mem Complex.I (graphMem.mp hp)) (graphMem.mp hq))
  refine ⟨fun t => U t (d₀ t), fun t => (hPrice t).smooth (h.value t),
    fun t => (hPrice t).smooth (hd₀ t), ?_, ?_⟩
  · intro b m
    obtain ⟨j, A₁, hA₁, hOuter⟩ := hPrice b m
    obtain ⟨k, B, hB, hProp⟩ := hSmall j
    obtain ⟨C, hC, hRem⟩ := h.remainder b k
    obtain ⟨_, _, D, hD, hZ⟩ := hTaylor (h.value b) (hg b) j
    obtain ⟨e, he⟩ := hDom (h.slope b)
    obtain ⟨E, hE, _, _, hD'⟩ := hTaylor (h.slope b) he j
    refine ⟨A₁ * (B*C+D+E), by positivity, ?_⟩
    filter_upwards [actual_near_small hL, hRem] with t ht hr
    let residual := z (b+t) - z b - t • d b
    have hFirst : CutBound x j (U t residual) (B*(C*t^2)) :=
      cutBound_apply hB (hProp t ht) hr
    have hSecond := (hZ t ht).2
    have hThird : CutBound x j (t • (U t (d b) - d b)) (E*t^2) := by
      have h₀ := cutBound_smul (hD' t ht).1 t
      rw [mul_left_comm, ← pow_two, sq_abs] at h₀
      exact h₀
    have hSum := cutBound_add (cutBound_add hFirst hSecond) hThird
    have hAll := cutBound_apply hA₁ hOuter hSum
    have hEq :
        U (b+t) (z (b+t)) - U b (z b) - t • U b (d₀ b) =
        U b (U t residual + (U t (z b) - z b - t • (Complex.I • g b)) +
          t • (U t (d b) - d b)) := by
      rw [← response_stone_group hU b t]
      simp only [residual, d₀, map_add, map_sub,
        map_real_smul (U b) (U b).continuous, map_real_smul (U t) (U t).continuous, smul_add, smul_sub]
      abel
    rw [hEq]
    convert hAll using 1; ring
  · intro b
    have hDiff : DifferentiableAt ℝ d₀ b :=
      (((hgDiff b).hasDerivAt.const_smul Complex.I).add (h.slopeDiff b).hasDerivAt).differentiableAt
    obtain ⟨e, he⟩ := hDom (hd₀ b)
    exact (response_moving_clock_deriv U (fun v => (response_stone_continuous hU v).continuousAt)
      hDiff.hasDerivAt (stoneAlong hU he b).2).differentiableAt


private theorem actual_letter_jet (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    {f : Factors x} (h : Assigned x f) (s : TestsAtMarks) {L : ℝ} (hL : 1 ≤ L)
    (i : ResponseLetter x) (hi : i ∈ s.flatMap (responseActualMarkLetters w L))
    {z d : ℝ → x.H.E} (hd : CutJet x z d) :
    ∃ dOut, CutJet x (fun t => responseLetterUnitary w t i (z t)) dOut := by
  cases i with
  | inl U =>
    have hPrice : CutPrice x U := by
      intro m
      obtain ⟨k, _, C, hC, hOne⟩ := mid_letter_price w a S B hx hF h s m
      exact ⟨k, C, zero_le_one.trans hC, hOne hL (.inl U) hi⟩
    exact ⟨fun t => U (d t), actual_fixed_jet hd U hPrice⟩
  | inr g₀ =>
    rcases mid_letter_cases w L s (.inr g₀) hi with ⟨_, he⟩ | ⟨_, _, he⟩ |
      ⟨label, _, t, ht, he⟩
    · cases he
    · cases he
    have hLp := zero_lt_one.trans_le hL
    have htL : |t| = L := ht.trans (abs_of_pos hLp)
    cases he
    let g := t • dilate L (amplitude c.hbar label)
    let U (r : ℝ) := w.W (r • g)
    have hValid : Amplitude g :=
      line_valid (dilate_valid hLp (amplitude_valid c.quantum label)) t
    apply actual_stone_jet (U := U) (w.physical g hValid) hLp _ _ _ hd
    · intro m
      obtain ⟨k, _, C, hC, hTaylor⟩ := mid_letter_taylor w a S B hx hF h s m zero_lt_one
      refine ⟨k, C * L ^ (1 : ℝ), by positivity, ?_⟩
      intro r hr u y hy
      obtain ⟨_, _, _, hValue⟩ := hTaylor hL (.inr g) hi hy
      exact (hValue r hr).1
    · intro m
      obtain ⟨C, hC, hGraph⟩ := mid_kick_generator w a S B hx hF label m
      exact ⟨C * L ^ (3/2 : ℝ), by positivity, hGraph hL t htL⟩
    · intro u e hu he m
      obtain ⟨C, hC, hRemainder⟩ := mid_kick_taylor w a S B hx hF label m zero_lt_one
      obtain ⟨y, hy⟩ := hu (m+2)
      obtain ⟨v, hv, hTaylor⟩ := hRemainder hL t htL hy
      have hve : v = e := graphUnique hv he
      refine ⟨C * L ^ (3/2+1 : ℝ) * ‖y‖, by positivity,
        C * L ^ (3+1 : ℝ) * ‖y‖, by positivity, ?_⟩
      intro r hr
      obtain ⟨hInc, hRem⟩ := hTaylor r hr
      constructor
      · convert hInc using 1; ring
      · rw [← hve]
        convert hRem using 1; ring

/-- At any fixed strength, every scalar matrix element of the true marked
response has a first and a second real derivative on bounded incident
energy support. -/
theorem response_actual_twice (w : Field x) (s : TestsAtMarks) (_hs : FixedList s)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    {f : Factors x} (h : Assigned x f) (hFactors : QG.Canonical.FactorBounds f)
    {L R b : ℝ} (hL : 1 ≤ L)
    {v : x.H.E} (hv : ∀ᵐ r ∂x.F.energy.law v, r ≤ R) (q : x.H.E) :
    let F (t : ℝ) := ⟪q, quantumResponse w s L t v⟫_ℂ
    DifferentiableAt ℝ F b ∧ DifferentiableAt ℝ (deriv F) b := by
  intro F
  have hLp := zero_lt_one.trans_le hL
  let letters := s.flatMap (responseActualMarkLetters w L)
  let u := x.F.scaling L v
  have hEntry : CutSmooth x u := response_actual_entry_smooth S hF h hFactors hLp hv
  have hWordJet : ∀ (word : List (ResponseLetter x)),
      (∀ i ∈ word, i ∈ letters) →
      ∃ d, CutJet x (fun r => responseWordUnitary w r word u) d := by
    intro word
    induction word with
    | nil =>
      intro _
      exact ⟨fun _ => 0, actual_constant_jet u hEntry⟩
    | cons i rest ih =>
      intro hSub
      obtain ⟨d, hTail⟩ := ih (fun j hj => hSub j (List.mem_cons_of_mem _ hj))
      exact actual_letter_jet w a S B hx hF h s hL i (hSub i List.mem_cons_self) hTail
  obtain ⟨d, hJet⟩ := hWordJet letters (fun _ hi => hi)
  let D := (x.F.scaling L).symm
  let read := ((innerSL ℂ q).comp D.toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
  have hWord (r : ℝ) : quantumResponse w s L r v = D (responseWordUnitary w r letters u) := by
    simpa only [responseExperimentLetters, responseWordUnitary, LinearIsometryEquiv.trans_apply,
      responseWordUnitary_append, responseLetterUnitary, LinearIsometryEquiv.coe_refl, id_eq,
      D, letters, u] using (responseExperimentLetters_apply w hLp r s v).symm
  have hFirst (t : ℝ) : HasDerivAt F (read (d t)) t := by
    dsimp only [F]
    simp only [hWord]
    exact read.hasFDerivAt.comp_hasDerivAt t (actual_deriv_of_remainder (hJet.remainder t 0))
  refine ⟨(hFirst b).differentiableAt, ?_⟩
  have hDeriv : deriv F = fun t => read (d t) := funext (fun t => (hFirst t).deriv)
  rw [hDeriv]
  exact (read.hasFDerivAt.comp_hasDerivAt b (hJet.slopeDiff b).hasDerivAt).differentiableAt

end QG.Scalar.Fields
