import QG.Scalar.Dynamics.Einstein.Rotations.MiddleDerivatives

/-! Uniform higher-order control of the actual zero-strength laboratory suffix. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Canonical
open private mid_probe_segment_price from QG.Scalar.Dynamics.Einstein.Rotations.MiddleDerivatives
open private responseActualMarkLetters responseInverseLetter responseKickAmplitude
  responseHistoryLetters_length from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private responseHistoryLetters_mem from QG.Scalar.Fields.Probes.Moments.ResponseSlopeDomains
open private response_list_uniform from QG.Scalar.Fields.Probes.Moments.ResponseCutSuffix
open private fieldLine_zero from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private physicalWait_symm from QG.Scalar.Fields.Reconstruction.SourceFlight

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c}

private theorem mid_wait_price {f : Factors x} (h : Assigned x f) (m : ℕ) :
    ∃ k ≥ m, ∃ C ≥ (1 : ℝ), ∀ (t : ℝ) {u y : x.H.E},
      Graph (x.F.energy.power k) (x.J.symm u) y →
      x.F.energy.graphBound m (x.J.symm (x.wait t u)) (C * ‖y‖) := by
  let T := x.J.trans x.energyMap
  obtain ⟨q, D, hq, hD, hBack⟩ := h.2.2.2.2 (m : ℝ) (Nat.cast_nonneg m)
  obtain ⟨p, A, _, hA, hForward⟩ := h.2.2.2.1 q hq
  let k := max m ⌈p⌉₊
  let C := max 1 (D*A)
  refine ⟨k, le_max_left _ _, C, le_max_left _ _, fun t {u y} hy => ?_⟩
  have hpk : p ≤ (k : ℝ) := (Nat.le_ceil p).trans (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨z, hz, hzN⟩ := powerMono (freeOrbit x.F c.quantum).positive hpk hy
  obtain ⟨v, hv, hvN⟩ := hForward ⟨x.J.symm u, hz.1⟩
  obtain ⟨hFlight, hFlightN⟩ := response_free_energyGraph q t hv
  obtain ⟨b, hb, hbN⟩ := hBack ⟨_, hFlight.1⟩
  rw [hz.2] at hvN
  rw [hFlight.2, hFlightN] at hbN
  have he := response_cut_wait_spectral x t (x.J.symm u)
  rw [x.J.apply_symm_apply] at he
  refine ⟨b, he.symm ▸ hb, ?_⟩
  calc
    _ ≤ D * (A * ‖y‖) := hbN.trans (mul_le_mul_of_nonneg_left
      (hvN.trans (mul_le_mul_of_nonneg_left hzN hA.le)) hD.le)
    _ = (D*A) * ‖y‖ := by ring
    _ ≤ C * ‖y‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private theorem mid_probe_price (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar) (b : Label) (m : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {u y : x.H.E},
      Graph (x.F.energy.power m) (x.J.symm u) y →
      x.F.energy.graphBound m (x.J.symm (w.W (responseProbe L (amplitude c.hbar b)) u))
        (C * ‖y‖) := by
  obtain ⟨C, _, hP⟩ := mid_probe_segment_price w a S B hx hF b m
  refine ⟨max 1 C, le_max_left _ _, fun {L} hL {u y} hy => ?_⟩
  obtain ⟨z,hz,hN⟩ := hP hL 1 (by simp) hy
  rw [one_smul] at hz
  exact ⟨z, hz, hN.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

private theorem mid_stone_price (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar) (b : Label) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ t : ℝ, |t| = L → ∀ {u y : x.H.E},
      Graph (x.F.energy.power 1) (x.J.symm u) y →
      ∃ z, Graph (w.Φ (t • dilate L (amplitude c.hbar b))).operator u z ∧
        ‖z‖ ≤ (C * L^(3/2 : ℝ)) * ‖y‖ := by
  obtain ⟨C, hC, hG⟩ := mid_kick_generator w a S B hx hF b 0
  refine ⟨C, hC, fun {L} hL t ht {u y} hy => ?_⟩
  obtain ⟨z, hz, v, hv, hN⟩ := hG hL t ht (u := u) (y := y) (by simpa using hy)
  rw [Nat.cast_zero, powerZero] at hv
  rw [← hv, LinearIsometryEquiv.norm_map] at hN
  exact ⟨z, hz, hN⟩

private def midProbeLabels (s : TestsAtMarks) : List Label := s.map Prod.snd
private def midKickLabels (s : TestsAtMarks) : List Label := s.flatMap fun a => a.1.map Prod.fst

private theorem mid_letter_cases (w : Field x) (L : ℝ) (s : TestsAtMarks)
    (i : ResponseLetter x) (hi : i ∈ s.flatMap (responseActualMarkLetters w L)) :
    (∃ t : ℝ, i = .inl (x.wait t)) ∨
    (∃ z ∈ midProbeLabels s, i = .inl (w.W (responseProbe L (amplitude c.hbar z)))) ∨
    (∃ z ∈ midKickLabels s, ∃ t : ℝ, |t| = |L| ∧ i = .inr (t • dilate L (amplitude c.hbar z))) := by
  obtain ⟨a, ha, hMark⟩ := List.mem_flatMap.mp hi
  simp only [responseActualMarkLetters, List.mem_append, List.mem_map, List.mem_reverse,
    List.mem_cons] at hMark
  have hKick (u : Label × ℝ) (hu : u ∈ a.1) : u.1 ∈ midKickLabels s :=
    List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨u, hu, rfl⟩⟩
  rcases hMark with ⟨j, hj, rfl⟩ | rfl | hj
  · rcases responseHistoryLetters_mem L a.1 j hj with ⟨u, _, rfl⟩ | ⟨u, hu, rfl⟩
    · exact Or.inl ⟨-(L*u.2), congrArg Sum.inl (LinearIsometryEquiv.ext (physicalWait_symm _))⟩
    · exact Or.inr (Or.inr ⟨u.1, hKick u hu, -L, abs_neg _, by
        simp only [responseInverseLetter, responseKickAmplitude, neg_smul]⟩)
  · exact Or.inr (Or.inl ⟨a.2, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩)
  · rcases responseHistoryLetters_mem L a.1 i hj with ⟨u, _, rfl⟩ | ⟨u, hu, rfl⟩
    · exact Or.inl ⟨L*u.2, rfl⟩
    · exact Or.inr (Or.inr ⟨u.1, hKick u hu, L, rfl, rfl⟩)

private theorem mid_letter_price (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar) {f : Factors x}
    (h : Assigned x f) (s : TestsAtMarks) (m : ℕ) :
    ∃ k ≥ m, ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L →
      ∀ i ∈ s.flatMap (responseActualMarkLetters w L), ∀ {u y : x.H.E},
        Graph (x.F.energy.power k) (x.J.symm u) y →
        x.F.energy.graphBound m (x.J.symm (responseLetterUnitary w 0 i u)) (C * ‖y‖) := by
  let P (b : Label) (C : ℝ) : Prop := ∀ {L : ℝ}, 1 ≤ L → ∀ {u y : x.H.E},
    Graph (x.F.energy.power m) (x.J.symm u) y →
    x.F.energy.graphBound m (x.J.symm (w.W (responseProbe L (amplitude c.hbar b)) u)) (C * ‖y‖)
  have hMono (b : Label) : Monotone (P b) := by
    intro C D hCD hC L hL u y hy
    obtain ⟨z, hz, hzN⟩ := hC hL hy
    exact ⟨z, hz, hzN.trans (mul_le_mul_of_nonneg_right hCD (norm_nonneg _))⟩
  obtain ⟨D, hD, hProbe⟩ := response_list_uniform (midProbeLabels s) P 1 hMono
    (fun b _ => mid_probe_price w a S B hx hF b m)
  obtain ⟨k, hk, A, hA, hWait⟩ := mid_wait_price h m
  let C := max A D
  have hC : 1 ≤ C := hA.trans (le_max_left _ _)
  refine ⟨k, hk, C, hC, fun {L} hL i hi {u y} hy => ?_⟩
  rcases mid_letter_cases w L s i hi with ⟨t, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, _, t, _, rfl⟩
  · obtain ⟨z, hz, hzN⟩ := hWait t hy
    exact ⟨z, hz, hzN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  · obtain ⟨v, hv, hvN⟩ := powerMono (freeOrbit x.F c.quantum).positive (Nat.cast_le.mpr hk) hy
    obtain ⟨z, hz, hzN⟩ := hProbe b hb hL hv
    exact ⟨z, hz, hzN.trans (mul_le_mul (le_max_right _ _) hvN (norm_nonneg _) (zero_le_one.trans hC))⟩
  · obtain ⟨z, hz, hzN⟩ := powerMono (freeOrbit x.F c.quantum).positive (Nat.cast_le.mpr hk) hy
    change x.F.energy.graphBound m (x.J.symm (w.W ((0 : ℝ) • (t • dilate L (amplitude c.hbar b))) u)) _
    rw [fieldLine_zero w (line_valid (dilate_valid (zero_lt_one.trans_le hL) (amplitude_valid c.quantum b)) t)]
    exact ⟨z, hz, hzN.trans (le_mul_of_one_le_left (norm_nonneg _) hC)⟩

private theorem mid_suffix_price (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar) {f : Factors x}
    (h : Assigned x f) (s : TestsAtMarks) (n : ℕ) : ∀ m : ℕ,
    ∃ k ≥ m, ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ rear : List (ResponseLetter x),
      rear.length ≤ n → (∀ i ∈ rear, i ∈ s.flatMap (responseActualMarkLetters w L)) →
      ∀ {u y : x.H.E}, Graph (x.F.energy.power k) (x.J.symm u) y →
      x.F.energy.graphBound m (x.J.symm (responseWordUnitary w 0 rear u)) (C * ‖y‖) := by
  induction n with
  | zero =>
    intro m
    refine ⟨m, le_rfl, 1, le_rfl, fun {_} _ rear hr _ {_ y} hy => ?_⟩
    have he : rear = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hr)
    subst rear
    exact ⟨y, hy, by rw [one_mul]⟩
  | succ n ih =>
    intro m
    obtain ⟨j, hj, A, hA, hOne⟩ := mid_letter_price w a S B hx hF h s m
    obtain ⟨k, hk, D, hD, hRest⟩ := ih j
    have hC : 1 ≤ A*D := one_le_mul_of_one_le_of_one_le hA hD
    refine ⟨k, hj.trans hk, A*D, hC, fun {L} hL rear hLen hMem {u y} hy => ?_⟩
    cases rear with
    | nil =>
      obtain ⟨z, hz, hzN⟩ := powerMono (freeOrbit x.F c.quantum).positive (Nat.cast_le.mpr (hj.trans hk)) hy
      exact ⟨z, hz, hzN.trans (le_mul_of_one_le_left (norm_nonneg _) hC)⟩
    | cons i rest =>
      obtain ⟨z, hz, hzN⟩ := hRest hL rest (Nat.le_of_succ_le_succ hLen)
        (fun b hb => hMem b (List.mem_cons_of_mem _ hb)) hy
      obtain ⟨v, hv, hvN⟩ := hOne hL i (hMem i List.mem_cons_self) hz
      exact ⟨v, hv, hvN.trans ((mul_le_mul_of_nonneg_left hzN (zero_le_one.trans hA)).trans_eq
        (mul_assoc _ _ _).symm)⟩

/-- The literal laboratory insertion at zero costs `L^(3/2)` from one
fixed higher ordinary-energy order, uniform on the given marked list. -/
theorem response_mid_laboratory (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar) {f : Factors x}
    (h : Assigned x f) (hFactors : FactorBounds f) :
    ∀ s, FixedList s → ∃ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ L ≥ (1 : ℝ),
      ResponseLaboratoryStonePrice w s L m (C * L^(3/2 : ℝ)) := by
  intro s _
  let n := (s.map fun a => 4 * a.1.length + 1).sum
  obtain ⟨k, _, D, hD, hSuffix⟩ := mid_suffix_price w a S B hx hF h s n 1
  have hMap : GraphControl x.F.energy x.energyMap := by
    rw [h.1]
    exact graphControl_trans (hFactors f.particle (by simp)).2 (hFactors f.radial (by simp)).1
  have hInit : GraphControl x.F.energy x.J.symm := by
    have hC := graphControl_trans hMap h.2.2.2.2
    have he : x.energyMap.trans (x.J.trans x.energyMap).symm = x.J.symm := by
      ext v
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_trans,
        LinearIsometryEquiv.symm_apply_apply]
    rwa [he] at hC
  obtain ⟨p, E, _, hE, hInit⟩ := hInit k (Nat.cast_nonneg k)
  let P (b : Label) (C : ℝ) : Prop := ∀ {L : ℝ}, 1 ≤ L → ∀ t : ℝ, |t| = L → ∀ {u y : x.H.E},
    Graph (x.F.energy.power 1) (x.J.symm u) y →
    ∃ z, Graph (w.Φ (t • dilate L (amplitude c.hbar b))).operator u z ∧
      ‖z‖ ≤ (C * L^(3/2 : ℝ)) * ‖y‖
  have hMono (b : Label) : Monotone (P b) := by
    intro C A hCA hC L hL t ht u y hy
    obtain ⟨z, hz, hzN⟩ := hC hL t ht hy
    refine ⟨z, hz, hzN.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA
      (Real.rpow_nonneg (zero_le_one.trans hL) _)) (norm_nonneg _)
  obtain ⟨A, hA, hStone⟩ := response_list_uniform (midKickLabels s) P 0 hMono
    (fun b _ => mid_stone_price w a S B hx hF b)
  let m := max 2 ⌈p⌉₊
  refine ⟨m, A*D*E, by positivity, fun L hL front rear g hWord u y hy => ?_⟩
  have hMem : Sum.inr g ∈ s.flatMap (responseActualMarkLetters w L) := by
    rw [hWord]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨b, hb, t, ht, he⟩ := (mid_letter_cases w L s _ hMem).resolve_left (by rintro ⟨_, h⟩; cases h)
    |>.resolve_left (by rintro ⟨_, _, h⟩; cases h)
  have hLabLen : (s.flatMap (responseActualMarkLetters w L)).length = n := by
    have hMark (a : History × Label) : (responseActualMarkLetters w L a).length = 4*a.1.length+1 := by
      simp only [responseActualMarkLetters, List.length_append, List.length_map, List.length_reverse,
        List.length_cons, responseHistoryLetters_length]
      omega
    simp only [n, List.length_flatMap, hMark]
  have hRear : rear.length ≤ n := by rw [hWord, List.length_append, List.length_cons] at hLabLen; omega
  have hpk : p ≤ (m : ℝ) := (Nat.le_ceil p).trans (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨z, hz, hzN⟩ := powerMono (freeOrbit x.F c.quantum).positive hpk hy
  obtain ⟨v, hv, hvN⟩ := hInit ⟨u, hz.1⟩
  rw [hz.2] at hvN
  obtain ⟨j, hj, hjN⟩ := hSuffix hL rear hRear (fun i hi => by
    rw [hWord]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hi)) hv
  cases he
  have hj' : Graph (x.F.energy.power 1) (x.J.symm (responseWordUnitary w 0 rear u)) j := by
    simpa only [Nat.cast_one] using hj
  obtain ⟨d, hd, hdN⟩ := hStone b hb hL t (ht.trans (abs_of_nonneg (zero_le_one.trans hL))) hj'
  refine ⟨d, hd, hdN.trans ?_⟩
  calc
    _ ≤ (A * L^(3/2 : ℝ)) * (D * (E * ‖y‖)) := mul_le_mul_of_nonneg_left
      (hjN.trans (mul_le_mul_of_nonneg_left
        (hvN.trans (mul_le_mul_of_nonneg_left hzN hE.le)) (zero_le_one.trans hD))) (by positivity)
    _ = _ := by ring

end QG.Scalar.Fields
