import QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
import QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
import QG.Scalar.Dynamics.Einstein.MarkedWords.FrameLine

/-! Exact shift of one marked response with a fixed unitary wait family. -/

noncomputable section

open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson
open private responseKickAmplitude responseKickAmplitude_smul from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private response_stone_group from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
open private adjoint_unitaryOp from QG.Scalar.Fields.Reconstruction.CausalPhysicalWord

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- Each kick in a history, paired with the prefix before that kick. -/
def responseEarlier (d : History) : List (History × Label) :=
  (List.range d.length).map (fun i => (d.take i, ((d[i]?).getD (0, 0)).1))

/-- A shifted kick pulled to the incoming frame of its prefix, with its scalar phase. -/
def responseShiftLine (w : Field x) (L b : ℝ) (a : History × Label → ℝ)
    (p : History × Label) (t : ℝ) : Op x.H :=
  cis (-(t * a p)) • comoving x L
    (returned w L (scaled b p.1) (t • (L • dilate L (amplitude c.hbar p.2))))

private theorem responseEarlier_append (d : History) (e : Label × ℝ) :
    responseEarlier (d ++ [e]) = responseEarlier d ++ [(d, e.1)] := by
  unfold responseEarlier
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [List.take_append_of_le_length hi'.le, List.getElem?_append_left hi']
  · simp

/-- The scaled entrance followed by all physical kicks and their fixed waits. -/
def responseClockFrame (w : Field x) (W : ℝ → Unitary x.H x.H) (L b : ℝ)
    (d : History) : Unitary x.H x.H :=
  (x.F.scaling L).trans ((scaled b d).foldl (fun P e =>
      (P.trans (w.W (L • dilate L (amplitude c.hbar e.1)))).trans (W (L * e.2)))
    (LinearIsometryEquiv.refl ℂ x.H.E))

/-- The original marked probe pulled back through the chosen clock frame. -/
def responseClockMark (w : Field x) (W : ℝ → Unitary x.H x.H) (L b : ℝ)
    (p : History × Label) : Op x.H :=
  pullOp (responseClockFrame w W L b p.1)
    (unitaryOp (w.W (responseProbe L (amplitude c.hbar p.2))))

/-- The centred kick through the clock frame of its preceding prefix. -/
def responseClockLine (w : Field x) (W : ℝ → Unitary x.H x.H) (L b : ℝ)
    (a : History × Label → ℝ) (p : History × Label) (t : ℝ) : Op x.H :=
  responseFrameLine w (responseClockFrame w W L b p.1)
    (L • dilate L (amplitude c.hbar p.2)) (a p) t

/-- Appending a kick applies that kick and then the wait of the new event. -/
theorem responseClockFrame_append (w : Field x) (W : ℝ → Unitary x.H x.H) (L b : ℝ)
    (d : History) (e : Label × ℝ) (v : x.H.E) :
    responseClockFrame w W L b (d ++ [e]) v =
      W (L * e.2) (w.W (b • (L • dilate L (amplitude c.hbar e.1)))
        (responseClockFrame w W L b d v)) := by
  simp only [responseClockFrame, LinearIsometryEquiv.trans_apply, scaled, List.map_append,
    List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [show L • dilate L (amplitude c.hbar (b • e.1)) = b • responseKickAmplitude c L e.1
    from responseKickAmplitude_smul c L b e.1]
  rfl

private theorem responseClockLine_apply (w : Field x) (W : ℝ → Unitary x.H x.H) (L b : ℝ)
    (a : History × Label → ℝ) (d : History) (z : Label) (t : ℝ) (v : x.H.E) :
    responseClockLine w W L b a (d, z) t v =
      cis (-(t * a (d, z))) • (responseClockFrame w W L b d).symm
        (w.W (t • responseKickAmplitude c L z) (responseClockFrame w W L b d v)) := rfl

private theorem response_cis_add (s t : ℝ) : cis (s + t) = cis s * cis t := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem response_clock_shifted_run (w : Field x) (W : ℝ → Unitary x.H x.H)
    {L : ℝ} (hL : 0 < L)
    (b t : ℝ) (d : History) (a : History × Label → ℝ) :
    let A (d : History) := ((responseEarlier d).reverse.map fun p => responseClockLine w W L b a p t).prod
    ∃ s : ℝ, ∀ v : x.H.E, responseClockFrame w W L b d (A d v) =
      cis s • responseClockFrame w W L (b + t) d v := by
  let A (d : History) := ((responseEarlier d).reverse.map fun p => responseClockLine w W L b a p t).prod
  change ∃ s : ℝ, ∀ v : x.H.E, responseClockFrame w W L b d (A d v) =
    cis s • responseClockFrame w W L (b + t) d v
  induction d using List.reverseRecOn with
  | nil =>
    exact ⟨0, fun v => by simp [A, responseEarlier, responseClockFrame, scaled, cis]⟩
  | append_singleton d e ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨-(t * a (d, e.1)) + s, fun v => ?_⟩
    have hA : A (d ++ [e]) = responseClockLine w W L b a (d, e.1) t * A d := by
      simp only [A, responseEarlier_append, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons, List.prod_cons]
    have hf : Amplitude (responseKickAmplitude c L e.1) :=
      line_valid (dilate_valid hL (amplitude_valid c.quantum e.1)) L
    rw [hA, responseClockFrame_append, responseClockFrame_append]
    change W (L * e.2) (w.W (b • responseKickAmplitude c L e.1)
      (responseClockFrame w W L b d (responseClockLine w W L b a (d, e.1) t (A d v)))) = _
    rw [responseClockLine_apply, map_smul, LinearIsometryEquiv.apply_symm_apply, hs,
      map_smul, map_smul, map_smul, map_smul, map_smul,
      response_stone_group (w.physical _ hf), smul_smul, ← response_cis_add]
    rfl

private theorem response_shifted_pull {H : Hilbert} (U V : Unitary H H) (A B : Op H)
    (s : ℝ) (h : unitaryOp U * A = cis s • unitaryOp V) :
    pullOp V B = A.adjoint * pullOp U B * A := by
  have hc : star (cis s) * cis s = 1 := by
    change conj (cis s) * cis s = 1
    have hn : ‖cis s‖ = 1 := by simp [cis, Complex.norm_exp]
    rw [Complex.conj_mul', hn]
    norm_num
  calc
    pullOp V B = star (cis s • unitaryOp V) * B * (cis s • unitaryOp V) := by
      simp only [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
        hc, mul_comm (cis s) (star (cis s)), one_smul,
        ContinuousLinearMap.star_eq_adjoint, adjoint_unitaryOp, pullOp]
    _ = A.adjoint * pullOp U B * A := by
      rw [← h, star_mul, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.star_eq_adjoint, adjoint_unitaryOp, pullOp]
      simp only [mul_assoc]

private theorem response_pull_sub_scalar {H : Hilbert} (U : Unitary H H) (B : Op H) (q : ℂ) :
    pullOp U (B - q • 1) = pullOp U B - q • 1 := by
  have hU : unitaryOp U.symm * unitaryOp U = 1 :=
    ContinuousLinearMap.ext U.symm_apply_apply
  simp only [pullOp, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hU]

/-- Shift one scalar-subtracted mark for a fixed unitary wait family. -/
theorem response_clock_shifted_mark_centered (w : Field x) (W : ℝ → Unitary x.H x.H)
    {L : ℝ} (hL : 0 < L) (b t : ℝ) (d : History) (z : Label)
    (a : History × Label → ℝ) (q : ℂ) :
    let A (t : ℝ) := ((responseEarlier d).reverse.map fun p => responseClockLine w W L b a p t).prod
    responseClockMark w W L (b + t) (d, z) - q • 1 =
      (A t).adjoint * (responseClockMark w W L b (d, z) - q • 1) * A t := by
  intro A
  obtain ⟨s, hs⟩ := response_clock_shifted_run w W hL b t d a
  have h : unitaryOp (responseClockFrame w W L b d) * A t =
      cis s • unitaryOp (responseClockFrame w W L (b + t) d) := ContinuousLinearMap.ext hs
  simpa only [response_pull_sub_scalar, responseClockMark] using
    response_shifted_pull _ _ (A t)
      (unitaryOp (w.W (responseProbe L (amplitude c.hbar z))) - q • 1) s h

/-- The chosen frame with the physical wait gives the original ordered response. -/
theorem response_clock_actual (w : Field x) (s : TestsAtMarks) (L b : ℝ) :
    (s.map (responseClockMark w x.wait L b)).prod = quantumResponse w s L b := by
  unfold quantumResponse
  induction s with
  | nil =>
    apply ContinuousLinearMap.ext
    intro v
    exact ((x.F.scaling L).symm_apply_apply v).symm
  | cons p s ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    let U := x.F.scaling L
    let A := macroscopic w L (scaled b p.1) (amplitude c.hbar p.2)
    let B := (s.map fun p => macroscopic w L (scaled b p.1) (amplitude c.hbar p.2)).prod
    change pullOp U A * pullOp U B = pullOp U (A * B)
    apply ContinuousLinearMap.ext
    intro v
    change U.symm (A (U (U.symm (B (U v))))) = U.symm (A (B (U v)))
    rw [U.apply_symm_apply]

/-- Conjugation by the latest-to-earliest shifted kicks transports the
scalar-subtracted response at the current strength to the shifted strength. -/
theorem response_shifted_mark_centered (w : Field x) {L : ℝ} (hL : 0 < L)
    (b t : ℝ) (d : History) (z : Label) (a : History × Label → ℝ) (q : ℂ) :
    let A (t : ℝ) := ((responseEarlier d).reverse.map fun p => responseShiftLine w L b a p t).prod
    quantumResponse w [(d, z)] L (b + t) - q • 1 =
      (A t).adjoint * (quantumResponse w [(d, z)] L b - q • 1) * A t := by
  have h (s : ℝ) : responseClockMark w x.wait L s (d, z) = quantumResponse w [(d, z)] L s := by
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using
      response_clock_actual w [(d, z)] L s
  have hLine (p : History × Label) : responseClockLine w x.wait L b a p t =
      responseShiftLine w L b a p t := rfl
  simpa only [h, hLine] using response_clock_shifted_mark_centered w x.wait hL b t d z a q

/-- The exact shifted response at one mark is a conjugate of the response
at its current strength by the earlier kicks pulled through their prefixes. -/
theorem response_shifted_mark (w : Field x) {L : ℝ} (hL : 0 < L)
    (b t : ℝ) (d : History) (z : Label) (a : History × Label → ℝ) :
    let A (t : ℝ) := ((responseEarlier d).reverse.map fun p => responseShiftLine w L b a p t).prod
    quantumResponse w [(d, z)] L (b + t) = (A t).adjoint * quantumResponse w [(d, z)] L b * A t := by
  simpa only [zero_smul, sub_zero] using response_shifted_mark_centered w hL b t d z a 0

end QG.Scalar.Fields
