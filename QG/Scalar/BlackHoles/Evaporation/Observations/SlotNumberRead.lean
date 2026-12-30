import QG.Scalar.BlackHoles.Evaporation.Observations.ReflectedRun
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

/-! Physical number projections for the canonical negative slot waves. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Boson QG.Recognition QG.Scalar.Microscopic

open private occupationCoefficient occupationProduct occupationProduct_eq_zero occupationVector
  remainderCoherent remainderCoherent_total visitCoordinates visitCoordinates_coherent
  modeInclusion modeInclusion_apply coordinate_column_inner
  from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

/-- An emitted slot and a strictly positive grid bin at that slot. -/
abbrev SlotMode := ℕ × VisitPositiveBin

local instance : DecidableEq SlotMode := Classical.decEq SlotMode

private def slotModeWave {s : IdleLaw.Setting} (c : Constants) (H : Harmonics) (d : Mesh s)
    (q : SlotMode) : Amp :=
  wave c H d q.2.val (-(q.1 : ℤ))

private theorem slotModeWave_valid {s : IdleLaw.Setting} (c : Constants) (H : Harmonics) (d : Mesh s)
    (hs : 0 < spacing s) (q : SlotMode) : Amplitude (slotModeWave c H d q) :=
  visitWave_valid d hs c H q.2.val q.2.property (-(q.1 : ℤ))

private theorem slotModeWave_gram {s : IdleLaw.Setting} (c : Constants) (H : Harmonics) (d : Mesh s)
    (hs : 0 < spacing s) (q r : SlotMode) :
    pairAmp (slotModeWave c H d q) (slotModeWave c H d r) = if q = r then 1 else 0 := by
  rw [slotModeWave, slotModeWave, visitWave_orthonormal d hs c H _ _ q.2.property r.2.property]
  have h : (q.2.val = r.2.val ∧ -(q.1 : ℤ) = -(r.1 : ℤ)) ↔ q = r := by
    constructor
    · intro h
      exact Prod.ext (Int.ofNat.inj (neg_injective h.2)) (Subtype.ext h.1)
    · rintro rfl
      exact ⟨rfl, rfl⟩
  simp only [h]

/-- The canonical outgoing packet has an exact bounded finite-cutoff annihilator. -/
theorem return_canonical_wave_annihilator {s : IdleLaw.Setting} {c : Constants} (x : Realized c)
    (H : Harmonics) (d : Mesh s) (hs : 0 < spacing s) (q : SlotMode) (n : ℕ) :
    ∃ U : Op x.H, annihilates x (wave c H d q.2.val (-(q.1 : ℤ))) n U :=
  return_finite_annihilator x (slotModeWave_valid c H d hs q) n

section Occupations

variable {ι : Type} {K : Hilbert} (S : Sectors K) (e : ι → Amp)
  (he : ∀ i, Amplitude (e i)) (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

private def phaseAmplitude (q : ι) (t : ℝ) (g : Amp) : Amp :=
  g + ((cis t - 1) * pairAmp (e q) g) • e q

include he ho in
private theorem phaseAmplitude_pair (q : ι) (t : ℝ) {g : Amp} (hg : Amplitude g) (i : ι) :
    pairAmp (e i) (phaseAmplitude e q t g) = (if i = q then cis t else 1) * pairAmp (e i) g := by
  rw [phaseAmplitude, pair_add_right hg (amplitude_smul _ (he q)) (he i), pair_smul_right, ho]
  split_ifs with h
  · subst i
    ring
  · simp

private theorem cis_nat_pow (t : ℝ) (n : ℕ) : cis t ^ n = cis (t * (n : ℝ)) := by
  unfold cis
  rw [← Complex.exp_nsmul]
  congr 1
  push_cast
  simp only [nsmul_eq_mul]
  ring

private theorem phase_occupation (q : ι) (t : ℝ) (z : ι → ℂ) (n : ι →₀ ℕ) :
    visitOccupationCoefficient (fun i => (if i = q then cis t else 1) * z i) n =
      cis (t * (n q : ℝ)) * visitOccupationCoefficient z n := by
  have h (i : ι) : occupationCoefficient ((if i = q then cis t else 1) * z i) (n i) =
      (if i = q then cis t ^ n i else 1) * occupationCoefficient (z i) (n i) := by
    by_cases hi : i = q <;> simp [occupationCoefficient, hi, mul_pow, mul_div_assoc]
  simp only [visitOccupationCoefficient, occupationProduct, Finsupp.prod, h,
    Finset.prod_mul_distrib, Finset.prod_ite_eq']
  by_cases hq : q ∈ n.support
  · simp [hq, cis_nat_pow]
  · have hzero := Finsupp.notMem_support_iff.mp hq
    simp [hq, hzero, cis]

private theorem zero_occupationVector {L : Hilbert} (v : L.E) :
    occupationVector (ι := ι) 0 v = lp.single 2 0 v := by
  apply lp.ext
  funext n
  change occupationProduct (0 : ι → ℂ) n • v = lp.single (E := fun _ : ι →₀ ℕ => L.E) 2 0 v n
  by_cases hn : n = 0
  · subst n
    simp [occupationProduct]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (by
      intro hz
      exact hn (Finsupp.support_eq_empty.mp hz))
    rw [occupationProduct_eq_zero hi rfl, zero_smul, lp.single_apply_ne _ _ _ hn]

include he ho in
private theorem zero_modeInclusion (r : RemainderAmplitude e) :
    (visitOccupationColumns S e he ho).V 0 (remainderCoherent e S r) = S.expVec r.val.val := by
  change modeInclusion e he ho S 0 (remainderCoherent e S r) = _
  apply (visitCoordinates e he ho S).injective
  rw [modeInclusion_apply, LinearIsometryEquiv.apply_symm_apply]
  have hc := visitCoordinates_coherent e he ho S (0, r)
  simp only [physicalCoherent, map_zero, zero_add, zero_occupationVector] at hc
  exact hc.symm

include he ho in
private theorem phase_zero_column (q : ι) (t : ℝ) {g : Amp} (hg : Amplitude g)
    (u : (visitOccupationColumns S e he ho).rem.E) :
    ⟪(visitOccupationColumns S e he ho).V 0 u, S.expVec (phaseAmplitude e q t g)⟫_ℂ =
      ⟪(visitOccupationColumns S e he ho).V 0 u, S.expVec g⟫_ℂ := by
  let A := ((visitOccupationColumns S e he ho).V 0).toContinuousLinearMap
  have hgp : Amplitude (phaseAmplitude e q t g) := amplitude_add hg (amplitude_smul _ (he q))
  have hEq : (innerSL ℂ (S.expVec (phaseAmplitude e q t g))).comp A =
      (innerSL ℂ (S.expVec g)).comp A := by
    apply onTotal (remainderCoherent_total e S)
    intro r
    change ⟪S.expVec (phaseAmplitude e q t g),
      (visitOccupationColumns S e he ho).V 0 (remainderCoherent e S r)⟫_ℂ =
      ⟪S.expVec g, (visitOccupationColumns S e he ho).V 0 (remainderCoherent e S r)⟫_ℂ
    rw [zero_modeInclusion, S.coherent_pair hgp r.val.property,
      S.coherent_pair hg r.val.property, phaseAmplitude,
      pair_add_left hg (amplitude_smul _ (he q)) r.val.property,
      pair_smul_left, r.property q, mul_zero, add_zero]
  have h := congrArg conj (DFunLike.congr_fun hEq u)
  change ⟪A u, S.expVec (phaseAmplitude e q t g)⟫_ℂ = ⟪A u, S.expVec g⟫_ℂ
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_conj_symm] using h

include he ho in
private theorem phase_coordinates (q : ι) (t : ℝ) {g : Amp} (hg : Amplitude g) (n : ι →₀ ℕ) :
    visitCoordinates e he ho S (S.expVec (phaseAmplitude e q t g)) n =
      cis (t * (n q : ℝ)) • visitCoordinates e he ho S (S.expVec g) n := by
  let T := visitCoordinates e he ho S
  have hgp : Amplitude (phaseAmplitude e q t g) := amplitude_add hg (amplitude_smul _ (he q))
  have h (f : Amp) (u : (visitOccupationColumns S e he ho).rem.E) :
      ⟪u, T (S.expVec f) n⟫_ℂ = ⟪(visitOccupationColumns S e he ho).V n u, S.expVec f⟫_ℂ :=
    (coordinate_column_inner S e he ho n (S.expVec f) u).symm
  have hphase (u : (visitOccupationColumns S e he ho).rem.E) :
      ⟪(visitOccupationColumns S e he ho).V n u, S.expVec (phaseAmplitude e q t g)⟫_ℂ =
        cis (t * (n q : ℝ)) * ⟪(visitOccupationColumns S e he ho).V n u, S.expVec g⟫_ℂ := by
    rw [visitOccupation_allocation S e he ho _ hgp, visitOccupation_allocation S e he ho _ hg,
      phase_zero_column S e he ho q t hg]
    simp_rw [phaseAmplitude_pair e he ho q t hg]
    rw [phase_occupation, mul_assoc]
  apply ext_inner_left ℂ
  intro u
  calc
    ⟪u, T (S.expVec (phaseAmplitude e q t g)) n⟫_ℂ =
        ⟪(visitOccupationColumns S e he ho).V n u, S.expVec (phaseAmplitude e q t g)⟫_ℂ := h _ u
    _ = cis (t * (n q : ℝ)) * ⟪(visitOccupationColumns S e he ho).V n u, S.expVec g⟫_ℂ := hphase u
    _ = cis (t * (n q : ℝ)) * ⟪u, T (S.expVec g) n⟫_ℂ := congrArg (cis (t * (n q : ℝ)) * ·) (h g u).symm
    _ = ⟪u, cis (t * (n q : ℝ)) • T (S.expVec g) n⟫_ℂ := (inner_smul_right _ _ _).symm

end Occupations

section CoordinateProjection

variable {K : Hilbert} {ι : Type} {L : ι → Hilbert}
  (U : K.E ≃ₗᵢ[ℂ] lp (fun i => (L i).E) 2) (keep : ι → Prop)

private def numberMask (v : lp (fun i => (L i).E) 2) : lp (fun i => (L i).E) 2 :=
  ⟨fun i => if keep i then v i else 0, (lp.memℓp v).mono' fun i => by
    split_ifs <;> simp⟩

@[simp] private theorem numberMask_apply (v : lp (fun i => (L i).E) 2) (i : ι) :
    numberMask keep v i = if keep i then v i else 0 := rfl

private def coordinateProjection : Op K :=
  LinearMap.mkContinuous
    { toFun := fun v => U.symm (numberMask keep (U v))
      map_add' := fun v w => by
        rw [← map_add]
        congr 1
        apply lp.ext
        funext i
        simp only [map_add, lp.coeFn_add, Pi.add_apply, numberMask_apply]
        split_ifs <;> simp
      map_smul' := fun a v => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        apply lp.ext
        funext i
        simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, numberMask_apply]
        split_ifs <;> simp } 1 (fun v => by
          change ‖U.symm (numberMask keep (U v))‖ ≤ 1 * ‖v‖
          rw [U.symm.norm_map, one_mul, ← U.norm_map v]
          exact lp.norm_mono (by norm_num) (fun i => by
            rw [numberMask_apply]
            split_ifs <;> simp))

private theorem coordinateProjection_apply (v : K.E) (i : ι) :
    U (coordinateProjection U keep v) i = if keep i then U v i else 0 := by
  change U (U.symm (numberMask keep (U v))) i = _
  rw [U.apply_symm_apply, numberMask_apply]

private theorem coordinateProjection_project : Body.project (coordinateProjection U keep) := by
  constructor
  · change (coordinateProjection U keep).adjoint = coordinateProjection U keep
    ext v
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right, ← U.inner_map_map, ← U.inner_map_map u,
      lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    rw [coordinateProjection_apply, coordinateProjection_apply]
    split_ifs <;> simp
  · ext v
    apply U.injective
    apply lp.ext
    funext i
    change U (coordinateProjection U keep (coordinateProjection U keep v)) i = _
    rw [coordinateProjection_apply, coordinateProjection_apply]
    split_ifs <;> simp

private theorem coordinateProjection_disjoint (other : ι → Prop)
    (h : ∀ i, keep i → ¬ other i) : coordinateProjection U keep * coordinateProjection U other = 0 := by
  ext v
  apply U.injective
  apply lp.ext
  funext i
  change U (coordinateProjection U keep (coordinateProjection U other v)) i = U (0 : K.E) i
  rw [coordinateProjection_apply, coordinateProjection_apply, map_zero]
  by_cases hi : keep i
  · simp [hi, h i hi]
  · simp [hi]

end CoordinateProjection

section Physical

variable {c : Constants} (x : Realized c) {s : IdleLaw.Setting} (H : Harmonics) (d : Mesh s)
  (hs : 0 < spacing s)

private abbrev slotCoordinates := visitCoordinates (slotModeWave c H d)
  (slotModeWave_valid c H d hs) (slotModeWave_gram c H d hs) (visitSectors x)

/-- Project onto all occupations matching `occupation` on `test`. Every untested
port and the entire orthogonal Fock remainder are retained. -/
def slotNumberProjection (test : Set SlotMode) (occupation : SlotMode → ℕ) : Op x.H :=
  coordinateProjection (slotCoordinates x H d hs) (fun n => ∀ q ∈ test, n q = occupation q)

/-- The count event is an orthogonal projection on the full physical Fock space. -/
theorem slotNumberProjection_project (test : Set SlotMode) (occupation : SlotMode → ℕ) :
    Body.project (slotNumberProjection x H d hs test occupation) :=
  coordinateProjection_project _ _

/-- Two configurations that disagree at any common tested mode give orthogonal
projections, irrespective of the occupation at any spectator mode. -/
theorem slotNumberProjection_orthogonal (test other : Set SlotMode) (occupation count : SlotMode → ℕ)
    {q : SlotMode} (hq : q ∈ test) (hq' : q ∈ other) (hne : occupation q ≠ count q) :
    slotNumberProjection x H d hs test occupation * slotNumberProjection x H d hs other count = 0 :=
  coordinateProjection_disjoint _ _ _ (fun _ h h' => hne ((h q hq).symm.trans (h' q hq')))

/-- The coherent number test on a projected vector at any tested mode. -/
theorem slotNumberProjection_phase (test : Set SlotMode) (occupation : SlotMode → ℕ)
    {q : SlotMode} (hq : q ∈ test) (v : x.H.E) (t : ℝ) {g : Amp} (hg : Amplitude g) :
    let f := wave c H d q.2.val (-(q.1 : ℤ))
    let P := slotNumberProjection x H d hs test occupation
    ⟪P v, x.F.expVec (g + ((cis t - 1) * pairAmp f g) • f)⟫_ℂ =
      cis (t * (occupation q : ℝ)) * ⟪P v, x.F.expVec g⟫_ℂ := by
  let U := slotCoordinates x H d hs
  let S := visitSectors x
  let e := slotModeWave c H d
  let gp := phaseAmplitude e q t g
  have hgp : Amplitude gp := amplitude_add hg (amplitude_smul _ (slotModeWave_valid c H d hs q))
  let P := slotNumberProjection x H d hs test occupation
  change ⟪P v, x.F.expVec gp⟫_ℂ = _ * ⟪P v, x.F.expVec g⟫_ℂ
  rw [← visitSectors_expVec x _ hgp, ← visitSectors_expVec x _ hg,
    ← U.inner_map_map, ← U.inner_map_map (P v) (S.expVec g), lp.inner_eq_tsum, lp.inner_eq_tsum,
    ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hP : U (P v) n = if ∀ q ∈ test, n q = occupation q then U v n else 0 :=
    coordinateProjection_apply U (fun n => ∀ q ∈ test, n q = occupation q) v n
  have hp := phase_coordinates S e (slotModeWave_valid c H d hs) (slotModeWave_gram c H d hs) q t hg n
  change U (S.expVec gp) n = cis (t * (n q : ℝ)) • U (S.expVec g) n at hp
  rw [hp, hP]
  split_ifs with h
  · rw [h q hq, inner_smul_right]
  · simp

end Physical

/-- Every live opening has strictly positive frequency spacing. -/
theorem opening_slot_spacing_pos {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (s : QG.Canonical.BH.IdleLaw.Live B) (P : QG.Canonical.BH.IdleLaw.Opening B s.val) :
    0 < spacing s.val := by
  have hr : 0 ≤ QG.ScalarModel.BH.r s.val.1 := by unfold QG.ScalarModel.BH.r; positivity
  have ht : 0 ≤ s.val.2.1 := (mul_nonneg (by norm_num) hr).trans s.property.2.1.1
  have hspacing : 0 ≤ spacing s.val := div_nonneg (by positivity) (mul_nonneg ht (sq_nonneg _))
  apply hspacing.lt_of_ne'
  intro hz
  have h := P.crossing.initialHigh
  rw [IdleLaw.mass, hz, mul_zero] at h
  exact (not_lt_of_ge (by unfold threshold QG.ScalarModel.BH.r; positivity)) h

/-- The physical projection supplies the literal canonical number test on the
opening's mesh for each tested positive bin. -/
theorem slotNumberProjection_counter {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} (T : QG.Canonical.BH.IdleLaw.Table B)
    (s : QG.Canonical.BH.IdleLaw.Live B) (hs : 0 < spacing s.val) (test : Set SlotMode)
    (occupation : SlotMode → ℕ) {q : SlotMode} (hq : q ∈ test) (v : x.H.E) :
    QG.Canonical.BH.IdleLaw.counter T s q.2.val q.1 (occupation q)
      (slotNumberProjection x B.H (T.atKey s).d hs test occupation v) :=
  fun t g hg => slotNumberProjection_phase x B.H (T.atKey s).d hs test occupation hq v t (g := g) hg

section History

open QG.Canonical.BH.IdleLaw (Table Live)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  (T : Table B) (s : Live B)

private def ordinaryHistoryModes : Set SlotMode :=
  {q | q.1 < (T.atKey s).noSlots ∧ q.2.val.2 ∉ (T.atKey s).ports.lines}

/-- The ordinary count event of a record fixes every positive unreserved bin
at each slot before the opening's horizon. Reserved bins remain spectators. -/
def ordinaryHistoryProjection (u : QG.Canonical.BH.IdleLaw.Record (s := s) (T.atKey s)) : Op x.H :=
  slotNumberProjection x B.H (T.atKey s).d (opening_slot_spacing_pos s (T.atKey s))
    (ordinaryHistoryModes T s) (fun q => u.emitted q.1 q.2.val)

theorem ordinaryHistoryProjection_project (u : QG.Canonical.BH.IdleLaw.Record (s := s) (T.atKey s)) :
    Body.project (ordinaryHistoryProjection T s u) :=
  slotNumberProjection_project x B.H (T.atKey s).d (opening_slot_spacing_pos s (T.atKey s)) _ _

/-- The ordinary history projection supplies the `Counts.grid` identity. -/
theorem ordinaryHistoryProjection_grid (u : QG.Canonical.BH.IdleLaw.Record (s := s) (T.atKey s))
    {a : ℕ} (ha : a < (T.atKey s).noSlots) {j : Bin} (hj : 0 < j.2)
    (hline : j.2 ∉ (T.atKey s).ports.lines) (v : x.H.E) :
    QG.Canonical.BH.IdleLaw.counter T s j a (u.emitted a j) (ordinaryHistoryProjection T s u v) :=
  slotNumberProjection_counter T s (opening_slot_spacing_pos s (T.atKey s))
    (ordinaryHistoryModes T s) (fun q => u.emitted q.1 q.2.val) (q := (a, ⟨j, hj⟩)) ⟨ha, hline⟩ v

theorem ordinaryHistoryProjection_orthogonal
    (u v : QG.Canonical.BH.IdleLaw.Record (s := s) (T.atKey s))
    {a : ℕ} (ha : a < (T.atKey s).noSlots) {j : Bin} (hj : 0 < j.2)
    (hline : j.2 ∉ (T.atKey s).ports.lines) (hne : u.emitted a j ≠ v.emitted a j) :
    ordinaryHistoryProjection T s u * ordinaryHistoryProjection T s v = 0 :=
  slotNumberProjection_orthogonal x B.H (T.atKey s).d (opening_slot_spacing_pos s (T.atKey s))
    (ordinaryHistoryModes T s) (ordinaryHistoryModes T s)
    (fun q => u.emitted q.1 q.2.val) (fun q => v.emitted q.1 q.2.val)
    (q := (a, ⟨j, hj⟩)) ⟨ha, hline⟩ ⟨ha, hline⟩ hne

end History

end QG.Scalar.Evaporation
