import QG.Scalar.Dynamics.Einstein.Fluctuations.TaylorWord

/-! In each telescoping difference of marked products the inverse
history acts on the increment of a single fixed probe. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Canonical
open private responseActualMarkLetters responseHistoryLetters_length
  responseInverseLetter responseHistoryLetters_valid responseInverseWord_apply
  responseWordUnitary_append from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} (w : Field x)

private theorem mid_mark_remainder {L : ℝ} (hL : 0 < L) (b : ℝ)
    (a : History × Label) (s : TestsAtMarks) (u : x.H.E) :
    let word := fun r => r.flatMap (responseActualMarkLetters w L)
    let d := responseHistoryLetters x L a.1
    let U := w.W (responseProbe L (amplitude c.hbar a.2))
    let v := responseWordUnitary w b (d ++ word s) u
    responseWordUnitary w b (word (a :: s)) u - responseWordUnitary w b (word s) u =
      responseWordUnitary w b (d.reverse.map responseInverseLetter) (U v - v) := by
  intro word d U v
  have hInv := responseInverseWord_apply w b d (responseHistoryLetters_valid x hL a.1)
  have hSplit : word (a :: s) =
      d.reverse.map responseInverseLetter ++ Sum.inl U :: (d ++ word s) := by
    simp only [word,List.flatMap_cons,responseActualMarkLetters,d,U,
      List.append_assoc,List.cons_append]
  have hBack : responseWordUnitary w b (d.reverse.map responseInverseLetter) v =
      responseWordUnitary w b (word s) u := by
    rw [hInv]
    dsimp only [v]
    rw [responseWordUnitary_append, LinearIsometryEquiv.symm_apply_apply]
  rw [hSplit,responseWordUnitary_append,map_sub,hBack]
  rfl

private theorem mid_mark_price {L : ℝ} (hL : 0 < L) (B C D b A : ℝ) :
    D * L^(1/40 : ℝ) * (B / Real.sqrt L * (C * L^(1/40 : ℝ) * A)) * b^2 * L^3 =
      (D * B * C) * b^2 * L^(5/2+1/20 : ℝ) * A := by
  have hP : L^(1/40 : ℝ) * L^(1/40 : ℝ) * (Real.sqrt L)⁻¹ * L^3 =
      L^(5/2+1/20 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hL.le, ← Real.rpow_natCast L 3,
      ← Real.rpow_add hL, ← Real.rpow_add hL, ← Real.rpow_add hL]
    norm_num
  rw [← hP]
  ring

variable (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    {f : Factors x} (h : Assigned x f)

include hx hF h in
private theorem mid_cons_difference (q : History × Label) (s : TestsAtMarks) :
    ∃ k : ℕ, ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {u y : x.H.E},
      Graph (x.F.energy.power k) (x.J.symm u) y →
      let T := fun r b => responseWordUnitary w b (r.flatMap (responseActualMarkLetters w L)) u
      let v := fun b => T (q :: s) b - T s b
      ∃ d : x.H.E, ∀ b : ℝ, |b| * L ≤ 1 →
        ‖v b - v 0 - b • d‖ ≤ C * b^2 * L^(5/2+1/20 : ℝ) * ‖y‖ := by
  let n := (s.map fun p => 4 * p.1.length + 1).sum
  let m := 2 * q.1.length
  have hε : (0 : ℝ) < 1/40 := by norm_num
  obtain ⟨j,_,D,hD,hFront⟩ := mid_push_word w a S B hx hF h (q :: s) m 0 hε
  obtain ⟨P,hP,hProbe⟩ := mid_push_probe_difference w a S B hx hF q.2 j
  obtain ⟨k,_,C,hC,hRear⟩ := mid_push_word w a S B hx hF h (q :: s) (m+n) (j+1) hε
  refine ⟨k,D*P*C,by positivity,?_⟩
  intro L hL u y hy T v
  have hLp := zero_lt_one.trans_le hL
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
  have hv := MidTaylor.constant hLp.le (u := u) (m := k)
    (show x.F.energy.graphBound k (x.J.symm u) ‖y‖ from ⟨_,hy,le_rfl⟩)
  have hIn := hRear hL rear hr (fun i hi => by
    change i ∈ word (q :: s)
    rw [hSplit]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hi)) hv
  have hOut := hFront hL front hf (fun i hi => by
    change i ∈ word (q :: s)
    rw [hSplit]
    exact List.mem_append_left _ hi) (hProbe hL hIn)
  have hDiff : v = fun b : ℝ =>
      let z := responseWordUnitary w b rear u
      responseWordUnitary w b front (U z - z) := by
    funext b
    exact mid_mark_remainder w hLp b q s u
  rw [hDiff]
  obtain ⟨_,e,_,hRest⟩ := hOut
  refine ⟨e,fun b hb => ?_⟩
  obtain ⟨z,hz,hzN⟩ := hRest b hb
  have he := (powerZero x.F.energy _ _).mp (by simpa only [Nat.cast_zero] using hz)
  rw [← he, LinearIsometryEquiv.norm_map, mid_mark_price hLp] at hzN
  exact hzN

include hx hF h in
/-- A norm Taylor bound for the undilated experiment. At each mark,
the common history and its exact inverse cancel on the identity part. -/
theorem mid_laboratory_taylor (s : TestsAtMarks) :
    ∃ k : ℕ, ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {u y : x.H.E},
      Graph (x.F.energy.power k) (x.J.symm u) y →
      let T := fun b => responseWordUnitary w b (s.flatMap (responseActualMarkLetters w L)) u
      ∃ d : x.H.E, ∀ b : ℝ, |b| * L ≤ 1 →
        ‖T b - T 0 - b • d‖ ≤ C * b^2 * L^(5/2+1/20 : ℝ) * ‖y‖ := by
  induction s with
  | nil =>
    refine ⟨0,0,le_rfl,?_⟩
    intro L _ u y _ T
    exact ⟨0, by simp [T,responseWordUnitary]⟩
  | cons q s ih =>
    obtain ⟨j,A,hA,hInc⟩ := mid_cons_difference w a S B hx hF h q s
    obtain ⟨k,C,hC,hTail⟩ := ih
    refine ⟨max j k,A+C,add_nonneg hA hC,?_⟩
    intro L hL u y hy T
    have hE := (freeOrbit x.F c.quantum).positive
    obtain ⟨y₀,hy₀,h₀⟩ := powerMono hE (Nat.cast_le.mpr (le_max_left j k)) hy
    obtain ⟨y₁,hy₁,h₁⟩ := powerMono hE (Nat.cast_le.mpr (le_max_right j k)) hy
    obtain ⟨d,hd⟩ := hInc hL hy₀
    obtain ⟨e,he⟩ := hTail hL hy₁
    let U (b : ℝ) := responseWordUnitary w b (s.flatMap (responseActualMarkLetters w L)) u
    refine ⟨d+e,fun b hb => ?_⟩
    rw [show T b - T 0 - b • (d+e) =
      (T b - U b - (T 0 - U 0) - b • d) + (U b - U 0 - b • e) by rw [smul_add]; abel]
    refine (norm_add_le _ _).trans ((add_le_add (hd b hb) (he b hb)).trans ?_)
    rw [add_mul,add_mul,add_mul]
    gcongr

end QG.Scalar.Fields
