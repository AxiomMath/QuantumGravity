import QG.Scalar.BlackHoles.Evaporation.Observations.SlotNumberRead

/-! The finite first-crossing partner count on the physical history span. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Boson QG.Recognition QG.Scalar.Microscopic QG.Canonical

open private slotModeWave slotModeWave_valid slotModeWave_gram slotCoordinates phaseAmplitude phase_coordinates
  coordinateProjection_apply ordinaryHistoryModes cis_nat_pow from QG.Scalar.BlackHoles.Evaporation.Observations.SlotNumberRead

local instance : DecidableEq SlotMode := Classical.decEq SlotMode

private theorem cis_add_count (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem cis_separates_counts {m n : ℕ} (hne : m ≠ n) :
    ∃ t : ℝ, conj (cis (t * (m : ℝ))) ≠ conj (cis (t * (n : ℝ))) := by
  let t := Real.pi / ((m : ℝ) - n)
  have hd : (m : ℝ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have ht : t * ((m : ℝ) - n) = Real.pi := div_mul_cancel₀ _ hd
  have he : t * (m : ℝ) = t * (n : ℝ) + Real.pi := by rw [mul_sub] at ht; linarith
  have hp : cis Real.pi = -1 := by simpa [cis, mul_comm] using Complex.exp_pi_mul_I
  refine ⟨t, fun h => ?_⟩
  have h' : cis (t * (m : ℝ)) = cis (t * (n : ℝ)) := by
    simpa only [starRingEnd_self_apply] using congrArg conj h
  rw [he, cis_add_count, hp, mul_neg_one] at h'
  have hz : cis (t * (n : ℝ)) ≠ 0 := Complex.exp_ne_zero _
  exact hz (by linear_combination (-1 / 2 : ℂ) * h')

section PhaseConverse

variable {c : Constants} (x : Realized c) {s : IdleLaw.Setting} (H : Harmonics) (d : Mesh s)
  (hs : 0 < spacing s)

private theorem slotCoordinates_counter_zero (q : SlotMode) (m : ℕ) (v : x.H.E)
    (hcounter : ∀ t g, Amplitude g →
      ⟪v, x.F.expVec (phaseAmplitude (slotModeWave c H d) q t g)⟫_ℂ =
        cis (t * (m : ℝ)) * ⟪v, x.F.expVec g⟫_ℂ)
    (n : SlotMode →₀ ℕ) (hne : n q ≠ m) : slotCoordinates x H d hs v n = 0 := by
  let U := slotCoordinates x H d hs
  let S := visitSectors x
  let e := slotModeWave c H d
  obtain ⟨t, ht⟩ := cis_separates_counts hne
  let a (k : SlotMode →₀ ℕ) := conj (cis (t * (k q : ℝ)))
  let W : lp (fun _ : SlotMode →₀ ℕ => _) 2 :=
    ⟨fun k => a k • U v k, (lp.memℓp (U v)).mono' fun k => by
      change ‖conj (cis (t * (k q : ℝ))) • U v k‖ ≤ ‖U v k‖
      rw [norm_smul, Complex.norm_conj, show ‖cis (t * (k q : ℝ))‖ = 1 from
        Complex.norm_exp_I_mul_ofReal _, one_mul]⟩
  let z := U.symm W
  have hz : z = conj (cis (t * (m : ℝ))) • v := by
    apply ext_inner_right ℂ
    have hL : innerSL ℂ z = innerSL ℂ (conj (cis (t * (m : ℝ))) • v) := by
      apply onTotal S.total
      rintro ⟨g, hg⟩
      change ⟪z, S.expVec g⟫_ℂ = ⟪conj (cis (t * (m : ℝ))) • v, S.expVec g⟫_ℂ
      have hgp : Amplitude (phaseAmplitude e q t g) :=
        amplitude_add hg (amplitude_smul _ (slotModeWave_valid c H d hs q))
      have h := hcounter t g hg
      rw [← visitSectors_expVec x _ hgp, ← visitSectors_expVec x _ hg] at h
      rw [inner_smul_left, starRingEnd_self_apply, ← h, ← U.inner_map_map z,
        ← U.inner_map_map v, lp.inner_eq_tsum, lp.inner_eq_tsum]
      apply tsum_congr
      intro k
      have hp := phase_coordinates S e (slotModeWave_valid c H d hs) (slotModeWave_gram c H d hs) q t hg k
      change U (S.expVec (phaseAmplitude e q t g)) k = cis (t * (k q : ℝ)) • U (S.expVec g) k at hp
      rw [show U z = W from U.apply_symm_apply W, hp]
      change ⟪a k • U v k, U (S.expVec g) k⟫_ℂ = _
      rw [inner_smul_left, inner_smul_right]
      simp [a]
    exact DFunLike.congr_fun hL
  have heq := congrArg (fun u => U u n) hz
  rw [show U z = W from U.apply_symm_apply W, map_smul, lp.coeFn_smul, Pi.smul_apply] at heq
  change a n • U v n = _ at heq
  have hz' : (a n - conj (cis (t * (m : ℝ)))) • U v n = 0 := by rw [sub_smul, heq, sub_self]
  exact (smul_eq_zero.mp hz').resolve_left (sub_ne_zero.mpr ht)

private theorem slotNumberProjection_fixed (test : Set SlotMode) (occupation : SlotMode → ℕ) (v : x.H.E)
    (hv : ∀ q ∈ test, ∀ t g, Amplitude g →
      ⟪v, x.F.expVec (phaseAmplitude (slotModeWave c H d) q t g)⟫_ℂ =
        cis (t * (occupation q : ℝ)) * ⟪v, x.F.expVec g⟫_ℂ) :
    slotNumberProjection x H d hs test occupation v = v := by
  let U := slotCoordinates x H d hs
  apply U.injective
  apply lp.ext
  funext n
  have hP := coordinateProjection_apply U (fun n => ∀ q ∈ test, n q = occupation q) v n
  change U (slotNumberProjection x H d hs test occupation v) n = _ at hP
  rw [hP]
  by_cases h : ∀ q ∈ test, n q = occupation q
  · rw [ite_eq_left h]
  · push Not at h
    obtain ⟨q, hq, hne⟩ := h
    rw [ite_eq_right (fun h => hne (h q hq)),
      slotCoordinates_counter_zero x H d hs q (occupation q) v (hv q hq) n hne]

end PhaseConverse

section ProductPhase

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier} {s : IdleLaw.Setting}
  {d : Mesh s} {gates : Gates F d} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D} {Y : Walk x H gates} {W : PartnerSplit.Data P}

private theorem reserved_bin_pos (P : PartnerPorts.Data x H F d D) {l : ℕ} (hl : l ∈ P.lines) : 0 < l := by
  have he := d.allowed.2.2.2.2.2.1.1
  have hc : mass s l ∈ PartnerPorts.portBand d l := by
    change (mass s l - mass s l) / _ ∈ Ioo _ _
    rw [sub_self, zero_div]
    exact ⟨by linarith, by linarith⟩
  have hpos : 0 < PartnerPorts.bandScale s / P.C := by
    apply div_pos _ (zero_lt_one.trans P.large)
    unfold PartnerPorts.bandScale
    exact Real.rpow_pos_of_pos (by unfold r; positivity) _
  have hm := hpos.trans_le (P.bands l hl hc).1
  by_contra! hn
  have hl0 : l = 0 := Nat.eq_zero_of_le_zero hn
  simp [IdleLaw.mass, hl0] at hm

private theorem wordOverlap_phase (hs : 0 < spacing s) (q : SlotMode) (t : ℝ) (slot : ℤ)
    (ν : IdleLaw.Word) (hν : ∀ j ∈ ν.support, 0 < j.2) {f : Amp} (hf : Amplitude f) :
    PartnerPorts.wordOverlap c H d slot ν (phaseAmplitude (slotModeWave c H d) q t f) =
      (if slot = -(q.1 : ℤ) then cis t ^ ν q.2.val else 1) * PartnerPorts.wordOverlap c H d slot ν f := by
  let e := slotModeWave c H d
  have hp (j : Bin) (hj : j ∈ ν.support) :
      pairAmp (wave c H d j slot) (phaseAmplitude e q t f) =
      (if j = q.2.val ∧ slot = -(q.1 : ℤ) then cis t else 1) * pairAmp (wave c H d j slot) f := by
    rw [phaseAmplitude, pair_add_right hf (amplitude_smul _ (slotModeWave_valid c H d hs q))
      (visitWave_valid d hs c H j (hν j hj) slot), pair_smul_right]
    change _ + _ * pairAmp (wave c H d j slot) (wave c H d q.2.val (-(q.1 : ℤ))) = _
    rw [visitWave_orthonormal d hs c H j q.2.val (hν j hj) q.2.property]
    split_ifs with h
    · rw [h.1, h.2]
      change _ + (cis t - 1) * pairAmp (wave c H d q.2.val (-(q.1 : ℤ))) f * 1 = _
      ring
    · simp
  simp only [PartnerPorts.wordOverlap, Finsupp.prod]
  calc
    _ = ∏ j ∈ ν.support, (if j = q.2.val ∧ slot = -(q.1 : ℤ) then cis t ^ ν j else 1) *
        (pairAmp (wave c H d j slot) f ^ ν j / (Real.sqrt (ν j).factorial : ℂ)) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [hp j hj]
      by_cases h : j = q.2.val ∧ slot = -(q.1 : ℤ) <;> simp [h, mul_pow, mul_div_assoc]
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      by_cases hslot : slot = -(q.1 : ℤ)
      · simp only [hslot, and_true, ite_true, Finset.prod_ite_eq']
        by_cases hj : q.2.val ∈ ν.support
        · simp [hj]
        · simp [hj, Finsupp.notMem_support_iff.mp hj]
      · simp [hslot]

private theorem ordinaryOverlap_phase (P : PartnerPorts.Data x H F d D) {N : ℕ} {u : ℕ → IdleLaw.Word}
    (hu : PartnerHistory.Separated P N u) (q : SlotMode) (hq : q.1 < N) (t : ℝ)
    {f : Amp} (hf : Amplitude f) :
    PartnerHistory.ordinaryOverlap c H d N u (phaseAmplitude (slotModeWave c H d) q t f) =
      conj (cis t ^ u q.1 q.2.val) * PartnerHistory.ordinaryOverlap c H d N u f := by
  unfold PartnerHistory.ordinaryOverlap
  calc
    _ = ∏ k ∈ Finset.range N, (if k = q.1 then conj (cis t ^ u k q.2.val) else 1) *
        conj (PartnerPorts.wordOverlap c H d (-(k : ℤ)) (u k) f) := by
      apply Finset.prod_congr rfl
      intro k hk
      rw [wordOverlap_phase P.spacingPositive q t _ _ (fun j hj => (hu k (Finset.mem_range.mp hk) j hj).1) hf,
        map_mul]
      by_cases h : k = q.1 <;> simp [h]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_ite_eq_of_mem' _ _ _ (Finset.mem_range.mpr hq)]

private theorem partnerPacket_phase (P : PartnerPorts.Data x H F d D) (q : SlotMode)
    (hq : q.2.val.2 ∉ P.lines) (t : ℝ) (slot : ℤ) (j : D.Index) {f : Amp} (hf : Amplitude f) :
    ⟪x.F.expVec (phaseAmplitude (slotModeWave c H d) q t f), P.packet slot j⟫_ℂ =
      ⟪x.F.expVec f, P.packet slot j⟫_ℂ := by
  have hphase : Amplitude (phaseAmplitude (slotModeWave c H d) q t f) :=
    amplitude_add hf (amplitude_smul _ (slotModeWave_valid c H d P.spacingPositive q))
  rw [P.expansion slot j _ hphase, P.expansion slot j f hf]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro ν hν
  have hword (σ : Equiv.Perm (Fin 3)) :
      PartnerPorts.wordOverlap c H d slot (P.layout.encode j.2 ν σ)
        (phaseAmplitude (slotModeWave c H d) q t f) =
      PartnerPorts.wordOverlap c H d slot (P.layout.encode j.2 ν σ) f := by
    have hused : P.layout.encode j.2 ν σ ∈ P.usedWords :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨ν, hν, Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩⟩⟩
    have hbin (b : Bin) (hb : b ∈ (P.layout.encode j.2 ν σ).support) : b.2 ∈ P.lines :=
      P.usedLines _ hused b hb
    have hz : P.layout.encode j.2 ν σ q.2.val = 0 :=
      Finsupp.notMem_support_iff.mp (fun hb => hq (hbin q.2.val hb))
    rw [wordOverlap_phase P.spacingPositive q t slot _ (fun b hb => reserved_bin_pos P (hbin b hb)) hf, hz]
    simp
  unfold PartnerPorts.signedOverlap
  simp_rw [hword]

private theorem partnerVector_phase (A : PartnerHistory.Data Y W) {N : ℕ} {u : ℕ → IdleLaw.Word}
    (hu : PartnerHistory.Separated P N u) {a : ℕ} (ha : a < N) (j : D.Index) (q : SlotMode)
    (hq : q.1 < N) (hq' : q.2.val.2 ∉ P.lines) (t : ℝ) {f : Amp} (hf : Amplitude f) :
    ⟪A.vector N u a j, x.F.expVec (phaseAmplitude (slotModeWave c H d) q t f)⟫_ℂ =
      cis (t * (u q.1 q.2.val : ℝ)) * ⟪A.vector N u a j, x.F.expVec f⟫_ℂ := by
  have hphase : Amplitude (phaseAmplitude (slotModeWave c H d) q t f) :=
    amplitude_add hf (amplitude_smul _ (slotModeWave_valid c H d P.spacingPositive q))
  have he : ⟪x.F.expVec (phaseAmplitude (slotModeWave c H d) q t f), A.vector N u a j⟫_ℂ =
      conj (cis t ^ u q.1 q.2.val) * ⟪x.F.expVec f, A.vector N u a j⟫_ℂ := by
    rw [A.product N u hu a ha j _ hphase, A.product N u hu a ha j f hf,
      A.ordinaryExpansion N u hu _ hphase, A.ordinaryExpansion N u hu f hf,
      ordinaryOverlap_phase P hu q hq t hf, partnerPacket_phase P q hq' t _ j hf, mul_assoc]
  simpa only [map_mul, starRingEnd_self_apply, inner_conj_symm, cis_nat_pow] using congrArg conj he

end ProductPhase

section PartnerProjection

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier} {s : IdleLaw.Setting}
  {d : Mesh s} {gates : Gates F d} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D} {Y : Walk x H gates} {W : PartnerSplit.Data P}

private instance finitePartnerSpan (A : PartnerHistory.Data Y W) (N : ℕ) (u : ℕ → IdleLaw.Word) (a : ℕ) :
    FiniteDimensional ℂ (A.countSpan N u a) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range (A.vector N u a))

/-- The orthogonal projection onto the actual finite span of every partner row. -/
def partnerCountProjection (A : PartnerHistory.Data Y W) (N : ℕ) (u : ℕ → IdleLaw.Word) (a : ℕ) : Op x.H :=
  (A.countSpan N u a).starProjection

/-- The finite partner-span projection has exactly the canonical fixed space. -/
theorem partnerCountProjection_spec (A : PartnerHistory.Data Y W) (N : ℕ) (u : ℕ → IdleLaw.Word) (a : ℕ) :
    A.CountProjection N u a (partnerCountProjection A N u a) := by
  let U := A.countSpan N u a
  refine ⟨⟨isSelfAdjoint_starProjection U, ?_⟩, ?_⟩
  · exact U.isIdempotentElem_starProjection.eq
  · exact fun _ => Submodule.starProjection_eq_self_iff

end PartnerProjection

section Counts

open QG.Canonical.BH.IdleLaw (Table Live Counts)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  (T : Table B) (s : Live B)

private abbrev OpeningRecord := QG.Canonical.BH.IdleLaw.Record (s := s) (T.atKey s)

/-- The finite partner count is a subprojection of the actual ordinary count
on every unreserved bin before the terminal slot. -/
theorem partnerCountProjection_ordinary (u : OpeningRecord T s)
    (hu : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots u.emitted)
    {a : ℕ} (ha : a < (T.atKey s).noSlots) :
    ordinaryHistoryProjection T s u *
      partnerCountProjection (T.atKey s).history (T.atKey s).noSlots u.emitted a =
    partnerCountProjection (T.atKey s).history (T.atKey s).noSlots u.emitted a := by
  let P := T.atKey s
  let O := ordinaryHistoryProjection T s u
  let A := partnerCountProjection P.history P.noSlots u.emitted a
  let U := P.history.countSpan P.noSlots u.emitted a
  have hspan : U ≤ LinearMap.ker (O.toLinearMap - 1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply LinearMap.mem_ker.mpr
    change O (P.history.vector P.noSlots u.emitted a j) - P.history.vector P.noSlots u.emitted a j = 0
    apply sub_eq_zero.mpr
    apply slotNumberProjection_fixed
    intro q hq t g hg
    have hq' : q.1 < P.noSlots ∧ q.2.val.2 ∉ P.ports.lines := hq
    exact partnerVector_phase P.history hu ha j q hq'.1 hq'.2 t hg
  ext v
  change O (A v) = A v
  have hm := LinearMap.mem_ker.mp (hspan (U.starProjection_apply_mem v))
  change O (A v) - A v = 0 at hm
  exact sub_eq_zero.mp hm

/-- The partner-augmented event supplies the canonical grid-counter law. -/
theorem partnerCountProjection_grid (u : OpeningRecord T s)
    (hu : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots u.emitted)
    {crossing : ℕ} (hcrossing : crossing < (T.atKey s).noSlots)
    {a : ℕ} (ha : a < (T.atKey s).noSlots) {j : Bin} (hj : 0 < j.2)
    (hline : j.2 ∉ (T.atKey s).ports.lines) (v : x.H.E) :
    QG.Canonical.BH.IdleLaw.counter T s j a (u.emitted a j)
      (partnerCountProjection (T.atKey s).history (T.atKey s).noSlots u.emitted crossing v) := by
  let Q := partnerCountProjection (T.atKey s).history (T.atKey s).noSlots u.emitted crossing
  have h := DFunLike.congr_fun (partnerCountProjection_ordinary T s u hu hcrossing) v
  change ordinaryHistoryProjection T s u (Q v) = Q v at h
  rw [← h]
  exact ordinaryHistoryProjection_grid T s u ha hj hline (Q v)

/-- Different ordinary occupation histories give mutually orthogonal full
partner-count spans even if their partners are delivered at the same slot. -/
theorem partnerCountProjection_orthogonal (u v : OpeningRecord T s)
    (hu : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots u.emitted)
    (hv : PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots v.emitted)
    {a b k : ℕ} (ha : a < (T.atKey s).noSlots) (hb : b < (T.atKey s).noSlots)
    (hk : k < (T.atKey s).noSlots) (hne : u.emitted k ≠ v.emitted k) :
    partnerCountProjection (T.atKey s).history (T.atKey s).noSlots u.emitted a *
      partnerCountProjection (T.atKey s).history (T.atKey s).noSlots v.emitted b = 0 := by
  let P := T.atKey s
  let Q₁ := partnerCountProjection P.history P.noSlots u.emitted a
  let Q₂ := partnerCountProjection P.history P.noSlots v.emitted b
  let O₁ := ordinaryHistoryProjection T s u
  let O₂ := ordinaryHistoryProjection T s v
  have hj : ∃ j, u.emitted k j ≠ v.emitted k j := by
    by_contra! he
    exact hne (Finsupp.ext he)
  obtain ⟨j, hj⟩ := hj
  have hsupport : j ∈ (u.emitted k).support ∨ j ∈ (v.emitted k).support := by
    by_contra! h
    exact hj ((Finsupp.notMem_support_iff.mp h.1).trans (Finsupp.notMem_support_iff.mp h.2).symm)
  have hbin : 0 < j.2 ∧ j.2 ∉ P.ports.lines := hsupport.elim (hu k hk j) (hv k hk j)
  have h₁ : Q₁ * O₁ = Q₁ := by
    have h := congrArg star (partnerCountProjection_ordinary T s u hu ha)
    change star (O₁ * Q₁) = star Q₁ at h
    have hQ₁ : star Q₁ = Q₁ := (partnerCountProjection_spec P.history P.noSlots u.emitted a).1.1.star_eq
    have hO₁ : star O₁ = O₁ := (ordinaryHistoryProjection_project T s u).1.star_eq
    rwa [star_mul, hQ₁, hO₁] at h
  have h₂ : O₂ * Q₂ = Q₂ := partnerCountProjection_ordinary T s v hv hb
  have hO : O₁ * O₂ = 0 := ordinaryHistoryProjection_orthogonal T s u v hk hbin.1 hbin.2 hj
  calc
    Q₁ * Q₂ = Q₁ * (O₁ * O₂) * Q₂ := by rw [← mul_assoc Q₁, h₁, mul_assoc, h₂]
    _ = 0 := by rw [hO, mul_zero, zero_mul]

/-- The record levels select the unique first crossing of the partner threshold. -/
theorem record_partner_firstCrossing (u : OpeningRecord T s) :
    ∃! a, a < (T.atKey s).noSlots ∧ PartnerWalk.crossing s.val (u.m a) (u.m (a + 1)) := by
  apply PartnerHistory.firstCrossing (fun k _ => u.down k) (opening_slot_spacing_pos s (T.atKey s)).le
  · rw [u.initial]
    exact (T.atKey s).crossing.initialHigh
  · rw [u.finish, IdleLaw.mass, Nat.cast_zero, zero_mul]
    unfold threshold r
    positivity

private def partnerCrossingSlot (u : OpeningRecord T s) : ℕ :=
  (record_partner_firstCrossing T s u).exists.choose

private theorem partnerCrossingSlot_spec (u : OpeningRecord T s) :
    let a := partnerCrossingSlot T s u
    a < (T.atKey s).noSlots ∧ PartnerWalk.crossing s.val (u.m a) (u.m (a + 1)) :=
  (record_partner_firstCrossing T s u).exists.choose_spec

/-- A finite family of separated records with distinct ordinary prefixes gives
the canonical count family on their exact first-crossing partner spans. -/
def countsOfSeparatedHistories {n : ℕ} (u : Fin n → OpeningRecord T s)
    (hu : ∀ l, PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots (u l).emitted)
    (hne : Pairwise fun l k => ∃ a < (T.atKey s).noSlots, (u l).emitted a ≠ (u k).emitted a) :
    Counts T (T.atKey s) where
  n := n
  result := u
  take l := partnerCountProjection (T.atKey s).history (T.atKey s).noSlots (u l).emitted
    (partnerCrossingSlot T s (u l))
  measure := ⟨fun l => (partnerCountProjection_spec _ _ _ _).1, fun l k hlk => by
    obtain ⟨a, ha, hd⟩ := hne hlk
    exact partnerCountProjection_orthogonal T s (u l) (u k) (hu l) (hu k)
      (partnerCrossingSlot_spec T s (u l)).1 (partnerCrossingSlot_spec T s (u k)).1 ha hd⟩
  packet l := ⟨hu l, partnerCrossingSlot T s (u l), (partnerCrossingSlot_spec T s (u l)).1,
    (partnerCrossingSlot_spec T s (u l)).2, partnerCountProjection_spec _ _ _ _⟩
  grid l _ ha _ hj hline v := partnerCountProjection_grid T s (u l) (hu l)
    (partnerCrossingSlot_spec T s (u l)).1 ha hj hline v

end Counts

end QG.Scalar.Evaporation
