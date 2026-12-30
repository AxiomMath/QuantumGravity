import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingWord
import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingEntrance
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkTaylor

/-! Cancellation at each marked probe before taking the first and
second response prices. Work with the literal installed word, keeping
the constant term to estimate the broad comparison at zero strength. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Canonical
open private responseActualMarkLetters responseHistoryLetters_length
  responseInverseLetter responseWordUnitary_append from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private mid_mark_remainder from QG.Scalar.Dynamics.Einstein.MarkedWords.MarkTaylor

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c}

private theorem ComovingJet.constant {L R M : ℝ} {m : ℕ} {u : x.H.E}
    (hR : 1 ≤ R) (hRL : R ≤ L) (h : ComovingGraph x L R m M u) :
    ComovingJet x L R m M (fun _ => u) := by
  have hL := zero_le_one.trans (hR.trans hRL)
  have hM := h.1
  refine ⟨h, 0, ComovingGraph.zero hR (by positivity), fun b _ => ?_⟩
  rw [sub_self, smul_zero, sub_zero]
  exact ComovingGraph.zero hR (by positivity)

private theorem ComovingJet.add {L R M N : ℝ} {m : ℕ} {u v : ℝ → x.H.E}
    (hu : ComovingJet x L R m M u) (hv : ComovingJet x L R m N v) :
    ComovingJet x L R m (M+N) (fun b => u b + v b) := by
  obtain ⟨hu₀, d, hd, hU⟩ := hu
  obtain ⟨hv₀, e, he, hV⟩ := hv
  refine ⟨hu₀.add hv₀, d+e, by rw [add_mul]; exact hd.add he, fun b hb => ?_⟩
  rw [show u b + v b - (u 0 + v 0) - b • (d+e) =
    (u b - u 0 - b • d) + (v b - v 0 - b • e) by rw [smul_add]; abel,
    add_mul, add_mul]
  exact (hU b hb).add (hV b hb)

private theorem ComovingGraph.norm {L R M : ℝ} {m : ℕ} {u : x.H.E}
    (h : ComovingGraph x L R m M u) : ‖u‖ ≤ M := by
  obtain ⟨z, hz, hN⟩ := h.2 0 (Nat.zero_le _)
  rw [Nat.cast_zero] at hz
  rw [← (powerZero x.F.energy _ _).mp hz, LinearIsometryEquiv.norm_map, pow_zero, one_mul] at hN
  exact hN

variable (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (hw : ComovingWaits x)

include hx hF hw in
private theorem comoving_cons_difference (q : History × Label) (s : TestsAtMarks) :
    ∃ k : ℕ, ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {R M : ℝ}, 1 ≤ R → R ≤ L →
      ∀ {u : x.H.E}, ComovingGraph x L R k M u →
      let T := fun r b => responseWordUnitary w b (r.flatMap (responseActualMarkLetters w L)) u
      ComovingJet x L R 0 (K * (Real.sqrt R / L) * M) (fun b => T (q :: s) b - T s b) := by
  let n := (s.map fun p => 4 * p.1.length + 1).sum
  let m := 2 * q.1.length
  obtain ⟨j, _, D, hD, hFront⟩ := response_comoving_word w a S B hx hF hw (q :: s) m 0
  obtain ⟨P, hP, hProbe⟩ := response_comoving_probe_jet w a S B hx hF q.2 j
  obtain ⟨k, _, C, hC, hRear⟩ := response_comoving_word w a S B hx hF hw (q :: s) (m+n) (j+1)
  refine ⟨k, D*P*C, by positivity, ?_⟩
  filter_upwards [hFront, hProbe, hRear] with L hFront hProbe hRear
  intro R M hR hRL u hu T
  let v := fun b => T (q :: s) b - T s b
  have hLp := zero_lt_one.trans_le (hR.trans hRL)
  let word := fun (r : TestsAtMarks) => r.flatMap (responseActualMarkLetters w L)
  let d := responseHistoryLetters x L q.1
  let front := d.reverse.map responseInverseLetter
  let rear := d ++ word s
  let U := w.W (responseProbe L (amplitude c.hbar q.2))
  have hSplit : word (q :: s) = front ++ Sum.inl U :: rear := by
    simp only [word,List.flatMap_cons,responseActualMarkLetters,front,rear,d,U,
      List.append_assoc,List.cons_append]
  have hlen : (word s).length = n := by
    have hMark (p : History × Label) :
        (responseActualMarkLetters w L p).length = 4*p.1.length+1 := by
      simp only [responseActualMarkLetters, List.length_append, List.length_map, List.length_reverse,
        List.length_cons, responseHistoryLetters_length]
      omega
    simp only [word, n, List.length_flatMap, hMark]
  have hd : d.length = m := responseHistoryLetters_length L q.1
  have hf : front.length ≤ m := by simp only [front,List.length_map,List.length_reverse,hd,le_refl]
  have hr : rear.length ≤ m+n := by simp only [rear,List.length_append,hd,hlen,le_refl]
  have hIn := hRear rear hr (fun i hi => by
    change i ∈ word (q :: s)
    rw [hSplit]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hi)) hR hRL
      (ComovingJet.constant hR hRL hu)
  have hOut := hFront front hf (fun i hi => by
    change i ∈ word (q :: s)
    rw [hSplit]
    exact List.mem_append_left _ hi) hR hRL (hProbe hR hRL hIn)
  change ComovingJet x L R 0 _ v
  have hDiff : v = fun b : ℝ =>
      let z := responseWordUnitary w b rear u
      responseWordUnitary w b front (U z - z) := by
    funext b
    exact mid_mark_remainder w hLp b q s u
  rw [hDiff]
  rw [show D*P*C*(Real.sqrt R / L)*M = D*(P*(Real.sqrt R / L)*(C*M)) by ring]
  exact hOut

include hx hF hw in
private theorem comoving_marked_difference (s : TestsAtMarks) :
    ∃ k : ℕ, ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {R M : ℝ}, 1 ≤ R → R ≤ L →
      ∀ {u : x.H.E}, ComovingGraph x L R k M u →
      ComovingJet x L R 0 (K * (Real.sqrt R / L) * M)
        (fun b => responseWordUnitary w b (s.flatMap (responseActualMarkLetters w L)) u - u) := by
  induction s with
  | nil =>
    refine ⟨0, 0, le_rfl, Eventually.of_forall fun L R M hR hRL u _ => ?_⟩
    simp only [List.flatMap_nil, responseWordUnitary, LinearIsometryEquiv.coe_refl, id_eq,
      sub_self, zero_mul]
    exact ComovingJet.constant hR hRL (ComovingGraph.zero hR le_rfl)
  | cons q s ih =>
    obtain ⟨j,A,hA,hInc⟩ := comoving_cons_difference w a S B hx hF hw q s
    obtain ⟨k,C,hC,hTail⟩ := ih
    refine ⟨max j k, A+C, add_nonneg hA hC, ?_⟩
    filter_upwards [hInc, hTail] with L hI hT
    intro R M hR hRL u hu
    have h := (hI hR hRL (hu.lower (le_max_left _ _))).add
      (hT hR hRL (hu.lower (le_max_right _ _)))
    rw [add_mul, add_mul]
    simpa only [sub_add_sub_cancel] using h

include hx hF hw in
/-- The zero-strength value, slope and signed Taylor remainder on one incident band, with
the exact gains from `sp:II:small-columns`. -/
theorem response_comoving_marked (hJ : ComovingPrice x x.J.symm) (s : TestsAtMarks) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ R : ℝ, 1 ≤ R → R ≤ L → ∀ v : x.H.E,
      (∀ᵐ r ∂x.F.energy.law v, r ≤ 2*R) →
      ‖quantumResponse w s L 0 v - v‖ ≤ C * (Real.sqrt R / L) * ‖v‖ ∧
      ∃ d, ‖d‖ ≤ C * R * ‖v‖ ∧ ∀ b : ℝ, |b| * L ≤ 1 →
        ‖quantumResponse w s L b v - quantumResponse w s L 0 v - b • d‖ ≤
          C * b^2 * L * R^(3/2 : ℝ) * ‖v‖ := by
  obtain ⟨k,K,hK,hMark⟩ := comoving_marked_difference w a S B hx hF hw s
  obtain ⟨A,hA,hEntry⟩ := response_comoving_entrance hJ k
  refine ⟨K*A, by positivity, ?_⟩
  filter_upwards [hMark] with L hMark
  intro R hR hRL v hv
  have hLp := zero_lt_one.trans_le (hR.trans hRL)
  have hRp := zero_lt_one.trans_le hR
  let V := (x.F.scaling L).symm
  let u := x.F.scaling L v
  let T := fun b => responseWordUnitary w b (s.flatMap (responseActualMarkLetters w L)) u
  have hWord (r : ℝ) : quantumResponse w s L r v = V (T r) := by
    simpa only [responseExperimentLetters, responseWordUnitary, LinearIsometryEquiv.trans_apply,
      responseWordUnitary_append, responseLetterUnitary, LinearIsometryEquiv.coe_refl, id_eq, V, T, u]
      using (responseExperimentLetters_apply w hLp r s v).symm
  obtain ⟨h₀, d, hd, hRest⟩ := hMark hR hRL (hEntry hR hRL hv)
  refine ⟨?_, V d, ?_, fun b hb => ?_⟩
  · have hVu : V u = v := LinearIsometryEquiv.symm_apply_apply _ _
    rw [hWord, show V (T 0) - v = V (T 0 - u) by rw [map_sub, hVu], V.norm_map]
    exact h₀.norm.trans_eq (by ring)
  · rw [V.norm_map]
    refine hd.norm.trans_eq ?_
    calc
      _ = K*A * (Real.sqrt R)^2 * ‖v‖ := by field_simp
      _ = _ := by rw [Real.sq_sqrt hRp.le]
  · rw [hWord, hWord, ← map_real_smul V V.continuous, ← map_sub, ← map_sub, V.norm_map]
    have hCost := (hRest b hb).norm
    rw [sub_sub_sub_cancel_right] at hCost
    refine hCost.trans_eq ?_
    have hPow : R^(3/2 : ℝ) = Real.sqrt R * R := by
      rw [show (3/2 : ℝ) = 1/2+1 by norm_num, Real.rpow_add hRp, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [hPow, mul_pow (L:ℝ) (Real.sqrt R), Real.sq_sqrt hRp.le]
    field_simp

end QG.Scalar.Fields
