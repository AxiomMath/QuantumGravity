import QG.Scalar.Fields.Operators.MarkedCutLimit
import QG.Scalar.Fields.Operators.Translate
import QG.Scalar.Fields.Operators.OrientedSource
import QG.Scalar.Fields.Operators.Restart

/-! The exact measured centering cancels every instantaneous physical kick. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private realized_wait_zero from QG.Scalar.Fields.Operators.OrientedSource
open private cis_mul from QG.Scalar.Fields.Reconstruction.ReadingTransfer

variable {c : Constants} {x : Realized c} (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B)

include hx in
private theorem marked_field_mul {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (v : x.H.E) : w.W f (w.W g v) = ordinaryPhase f g • w.W (f+g) v := by
  obtain ⟨u,rfl⟩ := x.J.surjective v
  rw [field_action x A S B hx w hg,field_action x A S B hx w hf,
    field_action x A S B hx w (amplitude_add hf hg),A.W_mul S B hf hg,map_smul]

include hx in
private theorem marked_field_zero (v : x.H.E) : w.W 0 v = v := by
  obtain ⟨u,rfl⟩ := x.J.surjective v
  rw [field_action x A S B hx w zero_amplitude,A.W_zero]

include hx in
private theorem marked_field_commute {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (v : x.H.E) :
    w.W f (w.W g v) = cis (2 * (pairAmp g f).im) • w.W g (w.W f v) := by
  rw [marked_field_mul w A S B hx hf hg,marked_field_mul w A S B hx hg hf,smul_smul,add_comm g f]
  congr 1
  rw [cis,ordinaryPhase_eq,ordinaryPhase_eq,← Complex.exp_add]
  congr 1
  push_cast
  linear_combination -pair_skew g f

private theorem marked_run_snoc_zero (L : ℝ) (s : History) (z : Label) (v : x.H.E) :
    run w L (s ++ [(z,0)]) v =
      w.W (L • dilate L (amplitude c.hbar z)) (run w L s v) := by
  simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil,LinearIsometryEquiv.trans_apply,
    mul_zero,realized_wait_zero]

private def instantaneousOffset (c : Constants) (L : ℝ) (f : Amp) (s : History) : ℝ :=
  (s.map fun p => 2 * (pairAmp (L • dilate L (amplitude c.hbar p.1)) f).im).sum

set_option maxHeartbeats 500000 in
include hx in
private theorem instantaneous_commute {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (s : History) (hs : ∀ p ∈ s, p.2 = 0) (v : x.H.E) :
    w.W f (run w L s v) = cis (instantaneousOffset c L f s) • run w L s (w.W f v) := by
  induction s using List.reverseRecOn with
  | nil => simp [run,instantaneousOffset,cis]
  | append_singleton s p ih =>
    obtain ⟨z,t⟩ := p
    have ht : t = 0 := hs (z,t) (by simp)
    subst t
    have hs' (a : Label × ℝ) (ha : a ∈ s) := hs a (List.mem_append_left _ ha)
    have hg := line_valid (dilate_valid hL (amplitude_valid c.quantum z)) L
    rw [marked_run_snoc_zero,marked_run_snoc_zero,marked_field_commute w A S B hx hf hg,
      ih hs',map_smul,smul_smul]
    simp only [instantaneousOffset,List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil,add_zero,cis, ← Complex.exp_add, Complex.ofReal_add]
    congr 2
    ring

set_option maxHeartbeats 500000 in
include hx in
private theorem instantaneous_graph {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (s : History) (hs : ∀ p ∈ s, p.2 = 0) {v y : x.H.E}
    (hy : Graph (w.Φ f).operator v y) :
    Graph (w.Φ f).operator (run w L s v)
      (run w L s (y + instantaneousOffset c L f s • v)) := by
  induction s using List.reverseRecOn with
  | nil => simpa [run,instantaneousOffset] using hy
  | append_singleton s p ih =>
    obtain ⟨z,t⟩ := p
    have ht : t = 0 := hs (z,t) (by simp)
    subst t
    have hs' (a : Label × ℝ) (ha : a ∈ s) := hs a (List.mem_append_left _ ha)
    have hg := line_valid (dilate_valid hL (amplitude_valid c.quantum z)) L
    obtain h := weyl_graph (W := w.W) (marked_field_mul w A S B hx)
      (marked_field_zero w A S B hx) (w.physical f hf) hf hg (ih hs')
    rw [marked_run_snoc_zero,marked_run_snoc_zero]
    have he : run w L s (y + instantaneousOffset c L f (s ++ [(z,0)]) • v) =
        run w L s (y + instantaneousOffset c L f s • v) +
          (2 * (pairAmp (L • dilate L (amplitude c.hbar z)) f).im) • run w L s v := by
      rw [← map_real_smul (run w L s) (run w L s).continuous, ← map_add]
      congr 1
      simp only [instantaneousOffset,List.map_append,List.map_cons,List.map_nil,List.sum_append,
        List.sum_cons,List.sum_nil,add_zero,add_smul,add_assoc]
    rwa [he]

include hx in
private theorem instantaneous_mean (hJ : x.J S.vac = S.vac)
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) (s : History) (hs : ∀ p ∈ s, p.2 = 0) :
    rawMean (w.Φ f) (run w L s x.o) = instantaneousOffset c L f s := by
  obtain ⟨hv,hm⟩ := fieldAt_ground x A S B hx w hJ hf
  have hy : Graph (w.Φ f).operator x.o ((w.Φ f).operator ⟨x.o,hv⟩) := ⟨hv,rfl⟩
  have hsGraph := instantaneous_graph w A S B hx hL hf s hs hy
  have hBase := operatorPair hy
  have hRun := operatorPair hsGraph
  change (⟪x.o,(w.Φ f).operator ⟨x.o,hv⟩⟫_ℂ).re = rawMean (w.Φ f) x.o at hBase
  change (⟪run w L s x.o, run w L s ((w.Φ f).operator ⟨x.o,hv⟩ +
    instantaneousOffset c L f s • x.o)⟫_ℂ).re = rawMean (w.Φ f) (run w L s x.o) at hRun
  rw [LinearIsometryEquiv.inner_map_map,inner_add_right,← Complex.coe_smul,inner_smul_right,
    Complex.add_re,inner_self_eq_norm_sq_to_K,vacuum_norm x] at hRun
  simpa [hBase,hm] using hRun.symm

private theorem instantaneous_offset_scale (L : ℝ) (t : ℝ) (f : Amp) (s : History) :
    instantaneousOffset c L (t • f) s = t * instantaneousOffset c L f s := by
  unfold instantaneousOffset
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    change 2 * (pairAmp _ ((t : ℂ) • f)).im + _ = _
    rw [pair_smul_right,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    ring

open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

private theorem instantaneous_offset_scaled (L b : ℝ) (f : Amp) (s : History) :
    instantaneousOffset c L f (scaled b s) = b * instantaneousOffset c L f s := by
  induction s with
  | nil => simp [instantaneousOffset, scaled]
  | cons a s ih =>
    change 2 * (pairAmp (L • dilate L (amplitude c.hbar (b • a.1))) f).im +
      instantaneousOffset c L f (scaled b s) = b * instantaneousOffset c L f (a :: s)
    rw [amplitude_smul_label]
    change 2 * (pairAmp ((L : ℂ) • dilate L ((b : ℂ) • amplitude c.hbar a.1)) f).im + _ = _
    rw [dilate_smul_amp, smul_comm (L : ℂ) (b : ℂ), pair_smul_left,
      Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ih]
    change 2 * (b * (pairAmp ((L : ℂ) • dilate L (amplitude c.hbar a.1)) f).im) +
      b * instantaneousOffset c L f s =
      b * (2 * (pairAmp ((L : ℂ) • dilate L (amplitude c.hbar a.1)) f).im +
        instantaneousOffset c L f s)
    ring

include hx in
private theorem instantaneous_returned {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (d : History) (hd : ∀ p ∈ d, p.2 = 0) :
    returned w L d f = cis (instantaneousOffset c L f d) • unitaryOp (w.W f) := by
  ext v
  change (run w L d).symm (w.W f (run w L d v)) = _
  rw [instantaneous_commute w A S B hx hL hf d hd, map_smul, LinearIsometryEquiv.symm_apply_apply]
  rfl

include hx in
/-- Exact cancellation of the measured scalar for every instantaneous
physical history, on every Hilbert input. -/
theorem marked_instantaneous_fluctuation (hJ : x.J S.vac = S.vac)
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) (s : History) (hs : ∀ p ∈ s, p.2 = 0) :
    fluctuation w L (s,f) = unitaryOp (w.W (dilate L f)) := by
  have hD := dilate_valid hL hf
  have hM := instantaneous_mean w A S B hx hJ hL (line_valid hD L⁻¹) s hs
  change Zmean w L s f = instantaneousOffset c L (responseProbe L f) s at hM
  have hh : L * Zmean w L s f = instantaneousOffset c L (dilate L f) s := by
    rw [hM,responseProbe,instantaneous_offset_scale,← mul_assoc,mul_inv_cancel₀ hL.ne',one_mul]
  ext v
  change cis (-L * Zmean w L s f) • (run w L s).symm
    (w.W (dilate L f) (run w L s v)) = w.W (dilate L f) v
  rw [instantaneous_commute w A S B hx hL hD s hs,map_smul,LinearIsometryEquiv.symm_apply_apply,
    smul_smul,neg_mul,hh]
  simp [cis,← Complex.exp_add]

include hx in
/-- Each instantaneous centered letter evaluates whenever the same microscopic
field evaluates. This preserves the evaluated column on its actual domain. -/
theorem marked_instantaneous_centered (hJ : x.J S.vac = S.vac)
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) (s : History) (hs : ∀ p ∈ s, p.2 = 0)
    {v y : x.H.E} (hy : Graph (w.Φ (dilate L f)).operator v y) :
    QG.Targets.Evaluates (centered w L (s,f)) v y := by
  have hD := dilate_valid hL hf
  have hM := instantaneous_mean w A S B hx hJ hL (line_valid hD L⁻¹) s hs
  change Zmean w L s f = instantaneousOffset c L (responseProbe L f) s at hM
  have hh : L * Zmean w L s f = instantaneousOffset c L (dilate L f) s := by
    rw [hM,responseProbe,instantaneous_offset_scale,← mul_assoc,mul_inv_cancel₀ hL.ne',one_mul]
  let U := x.F.scaling L
  have hg := instantaneous_graph w A S B hx hL hD s hs hy
  have hShift := (shiftGraph (w.Φ (dilate L f)) (-(L * Zmean w L s f)) _ _).mpr hg
  have he : run w L s (y + instantaneousOffset c L (dilate L f) s • v) +
      -(L * Zmean w L s f) • run w L s v = run w L s y := by
    rw [hh, map_add, map_real_smul (run w L s) (run w L s).continuous, neg_smul,
      ← sub_eq_add_neg, add_sub_cancel_right]
  rw [he] at hShift
  have h := (marked_centered_evaluates w hL (s,f) hf (U.symm v) (U.symm y)).mpr
  simp only [U,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply] at h
  apply h
  simpa only [shifted,sub_eq_add_neg] using hShift

private theorem evaluates_append_field {H : Hilbert} (s t : List (PartialOp H))
    {v u y : H.E} (ht : QG.Targets.Evaluates t v u) (hs : QG.Targets.Evaluates s u y) :
    QG.Targets.Evaluates (s ++ t) v y := by
  induction s generalizing y with
  | nil => change u = y at hs; simpa [← hs] using ht
  | cons a s ih =>
    obtain ⟨p,hp,hpy⟩ := hs
    exact ⟨p,ih hp,hpy⟩

include hx in
/-- A finite ordered microscopic graph word with instantaneous marks
evaluates to exactly the same column after measured centering. -/
theorem marked_instantaneous_word_evaluates (hJ : x.J S.vac = S.vac)
    {L : ℝ} (hL : 0 < L) (s : List (History × Amp))
    (hs : ∀ a ∈ s, Amplitude a.2 ∧ ∀ p ∈ a.1, p.2 = 0) {v y : x.H.E}
    (hy : QG.Targets.Evaluates (s.map fun a => (w.Φ (dilate L a.2)).operator) v y) :
    QG.Targets.Evaluates (s.flatMap (centered w L)) v y := by
  induction s generalizing y with
  | nil => exact hy
  | cons a s ih =>
    obtain ⟨p,hp,hpy⟩ := hy
    have ha := hs a List.mem_cons_self
    have hRest := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)) hp
    have hHead := marked_instantaneous_centered w A S B hx hJ hL ha.1 a.1 ha.2
      (show Graph (w.Φ (dilate L a.2)).operator p.val y from ⟨p.property,hpy⟩)
    exact evaluates_append_field _ _ hRest hHead

include hx in
/-- Any fixed list of instantaneous marks has the ordinary ordered Gaussian
limit with its original labels and with centering by the measured means. -/
theorem marked_instantaneous_characteristic (hJ : x.J S.vac = S.vac)
    (s : List (History × Amp))
    (hs : ∀ a ∈ s, Amplitude a.2 ∧ ∀ p ∈ a.1, p.2 = 0) :
    Tendsto (fun L => ev x.o (s.map (fluctuation w L)).prod) atTop
      (𝓝 (gaussianWord (s.map Prod.snd))) := by
  have hAmp (f : Amp) (hf : f ∈ s.map Prod.snd) : Amplitude f := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    exact (hs a ha).1
  refine (marked_empty_cut_characteristic w A S B hx hJ _ hAmp).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  simp only [List.map_map]
  congr 2
  apply List.map_congr_left
  intro a ha
  change fluctuation w L ([],a.2) = fluctuation w L a
  have h := hs a ha
  rcases a with ⟨d,f⟩
  rw [marked_instantaneous_fluctuation w A S B hx hJ hL h.1 [] (by simp),
    marked_instantaneous_fluctuation w A S B hx hJ hL h.1 d h.2]


private theorem instantaneous_pair_toAmp (c : Constants) (y f : Amp) :
    pairAmp y (toAmp c f) = pairAmp (toAmp c y) f := by
  apply MeasureTheory.integral_congr_ae
  refine MeasureTheory.ae_of_all _ fun k => Finset.sum_congr rfl (fun i _ => ?_)
  simp only [toAmp, weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

private theorem instantaneous_offset_probe {L : ℝ} (hL : 0 < L) (z : Label) (f : Amp) :
    2 * (pairAmp (L • dilate L (amplitude c.hbar z)) (responseProbe L f)).im =
      ell c f (energyData c z) := by
  have hweight : pairAmp (energyData c z) (toAmp c f) =
      pairAmp (toAmp c (energyData c z)) f :=
    instantaneous_pair_toAmp c _ _
  have hpair : pairAmp (toAmp c (energyData c z)) f = pairAmp (amplitude c.hbar z) f :=
    realFrame_pair_congr (energy_toAmp_ae c z) EventuallyEq.rfl
  rw [ell, hweight, hpair, responseProbe]
  change 2 * (pairAmp ((L : ℂ) • dilate L (amplitude c.hbar z))
    ((L⁻¹ : ℝ) • dilate L f)).im = _
  rw [show (L⁻¹ • dilate L f : Amp) = ((L⁻¹ : ℝ) : ℂ) • dilate L f from rfl,
    pair_smul_left, pair_smul_right, Complex.conj_ofReal, ← mul_assoc,
    mul_comm (L : ℂ) _, ← Complex.ofReal_mul, inv_mul_cancel₀ hL.ne',
    Complex.ofReal_one, one_mul, dilate_pair hL]

private theorem instantaneous_offset_readings {L : ℝ} (hL : 0 < L) (f : Amp) (s : History) :
    instantaneousOffset c L (responseProbe L f) s =
      (s.map fun a => ell c f (energyData c a.1)).sum := by
  simp only [instantaneousOffset, instantaneous_offset_probe hL]

open private toAmp_zero toAmp_add from QG.Scalar.Fields.Operators.Restart

private theorem instantaneous_classical_center (e : Canonical.Background x) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (s : History) (hr : Canonical.Regular e s)
    (hs : ∀ p ∈ s, p.2 = 0) :
    instantaneousOffset c L (responseProbe L f) s = ell c f (Canonical.follow e s) := by
  induction s using List.reverseRecOn with
  | nil =>
    simp [instantaneousOffset, Canonical.follow, ell, pairAmp]
  | append_singleton s p ih =>
    have ht : p.2 = 0 := hs p (by simp)
    have hr₀ : Canonical.Regular e s := by
      intro i
      have hi : (i : ℕ) < (s ++ [p]).length := by simp
      simpa [Canonical.restart, List.take_append_of_le_length i.isLt.le,
        List.getElem?_append_left i.isLt, List.getElem_append_left i.isLt] using hr ⟨i,hi⟩
    have hm : Mark s s := by
      cases s using List.reverseRecOn with
      | nil => exact Or.inl rfl
      | append_singleton d a =>
        refine Or.inr ⟨d.length, by simp, 1, by simp, ?_⟩
        simp [prefixAt]
    have ha : Amplitude (toAmp c (Canonical.follow e s)) :=
      mark_toAmp e (Or.inr ⟨s,hr₀,rfl⟩) (Set.mem_singleton s) hm
    have hstart : Canonical.restart e (s ++ [p]) s.length =
        Canonical.follow e s + energyData c p.1 := by
      simp [Canonical.restart]
    have hi : s.length < (s ++ [p]).length := by simp
    obtain ⟨hy,δ,hδ,hsize,_⟩ := regular_restart e hr hi
    have hF : Canonical.follow e (s ++ [p]) = e.flow (Canonical.restart e (s ++ [p]) s.length) 0 := by
      simp [Canonical.follow, List.foldl_append, hstart, ht]
    have hzero := (e.evolution _ δ hy hsize hδ).1.1
    have hfollow := hF.eventuallyEq.trans (hzero.trans hstart.eventuallyEq)
    have hcongr : toAmp c (Canonical.follow e (s ++ [p])) =ᵐ[MeasureTheory.volume]
        toAmp c (Canonical.follow e s + energyData c p.1) :=
      hfollow.mono fun k hk => by simp only [toAmp, weightedAmp, hk]
    have he : ell c f (Canonical.follow e (s ++ [p])) =
        ell c f (Canonical.follow e s) + ell c f (energyData c p.1) := by
      simp only [ell]
      rw [instantaneous_pair_toAmp, realFrame_pair_congr hcongr EventuallyEq.rfl,
        toAmp_add, pair_add_left ha (energy_toAmp c p.1) hf, Complex.add_im, mul_add,
        ← instantaneous_pair_toAmp, ← instantaneous_pair_toAmp]
    rw [he, ← ih hr₀ (fun a ha => hs a (List.mem_append_left _ ha)),
      ← instantaneous_offset_probe hL p.1 f]
    simp [instantaneousOffset]

private theorem responseProbe_graph_of_dilate {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    {v y : x.H.E} (hy : Graph (w.Φ (dilate L f)).operator v y) :
    Graph (w.Φ (responseProbe L f)).operator v (L⁻¹ • y) := by
  have hd := dilate_valid hL hf
  apply ((w.physical _ (line_valid hd L⁻¹)).2 _ _).mp
  have hscale : HasDerivAt (fun t : ℝ => t * L⁻¹) L⁻¹ 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const L⁻¹
  have hd' : HasDerivAt (fun t : ℝ => w.W (t • dilate L f) v)
      (Complex.I • y) (0 * L⁻¹) := by
    simpa only [zero_mul] using ((w.physical _ hd).2 _ _).mpr hy
  have h := hd'.scomp 0 hscale
  simpa only [Function.comp_def, responseProbe, smul_smul, smul_comm L⁻¹ Complex.I] using h

include hx in
/-- The field part of the canonical marked RMS law on instantaneous histories.
The scale threshold is independent of the number and sizes of the kicks.
The norm is taken on the literal reached column and the centre is the
classical reading on the canonical background. -/
theorem marked_instantaneous_field_rms (e : Canonical.Background x)
    (hJ : x.J S.vac = S.vac) {f : Amp} (hf : Amplitude f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ s : History, Canonical.Regular e s → (∀ p ∈ s, p.2 = 0) →
      rms (w.Φ (responseProbe L f)) (run w L s x.o) (ell c f (Canonical.follow e s)) ε := by
  have ho : x.o = S.vac := by
    have h := x.Q.vacuum
    change x.o = x.θ.boundary.fock.o at h
    rwa [hx] at h
  obtain ⟨y,_,hbound⟩ := marked_cut_vacuum_graph_limit A S B hf (generators_spec A S B hf).2
  filter_upwards [eventually_gt_atTop ((‖y‖ + 1) / ε), hbound 1 zero_lt_one] with L hL hbound
  have hpos : 0 < L := (div_pos (by positivity) hε).trans hL
  obtain ⟨z,hz,hzBound⟩ := hbound
  have hgraph := (field_graph x A S B hx w (dilate_valid hpos hf) freqMeas _ _).mp hz
  rw [hJ, ← ho] at hgraph
  have hscaled := responseProbe_graph_of_dilate w hpos hf hgraph
  intro s hr hs
  have hP := line_valid (dilate_valid hpos hf) L⁻¹
  have hR := instantaneous_graph w A S B hx hpos hP s hs hscaled
  change Graph (w.Φ (responseProbe L f)).operator (run w L s x.o)
    (run w L s (L⁻¹ • x.J z + instantaneousOffset c L (responseProbe L f) s • x.o)) at hR
  rw [instantaneous_classical_center e hpos hf s hr hs] at hR
  refine ⟨_,hR,?_⟩
  simp only [map_add, map_real_smul (run w L s) (run w L s).continuous,
    add_sub_cancel_right, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos)]
  have hnorm : ‖z‖ < ‖y‖ + 1 := by
    have h := norm_add_le (z - S.scaling L y) (S.scaling L y)
    rw [sub_add_cancel, LinearIsometryEquiv.norm_map] at h
    linarith only [h,hzBound]
  have hprice := (div_lt_iff₀ hε).mp hL
  rw [← div_eq_inv_mul, div_lt_iff₀ hpos]
  exact hnorm.trans (by simpa [mul_comm] using hprice)

include hx in
/-- The fixed-scale quadratic-response slope for instantaneous histories.
The Weyl commutation law gives the derivative on the full Hilbert space. -/
theorem instantaneous_response_slope {L : ℝ} (hL : 0 < L) (s : TestsAtMarks)
    (hs : ∀ a ∈ s, ∀ p ∈ a.1, p.2 = 0) :
    let β := (s.map fun a => (a.1.map fun p => ell c (amplitude c.hbar a.2) (energyData c p.1)).sum).sum
    ∀ v : x.H.E, HasDerivAt (fun b => quantumResponse w s L b v)
      ((Complex.I * (β : ℂ)) • quantumResponse w s L 0 v) 0 := by
  intro β v
  let test (a : History × Label) := responseProbe L (amplitude c.hbar a.2)
  let φ (a : History × Label) := instantaneousOffset c L (test a) a.1
  have hβ : (s.map φ).sum = β := by simp only [β, φ, test, instantaneous_offset_readings hL]
  have hWord (b : ℝ) :
      (s.map fun a => macroscopic w L (scaled b a.1) (amplitude c.hbar a.2)).prod =
        cis (b * β) • (s.map fun a => unitaryOp (w.W (test a))).prod := by
    rw [← hβ]
    clear hβ β
    induction s with
    | nil => simp [cis]
    | cons a s ih =>
      have ha := hs a List.mem_cons_self
      have hf : Amplitude (test a) :=
        line_valid (dilate_valid hL (amplitude_valid c.quantum a.2)) L⁻¹
      have hScaled (p : Label × ℝ) (hp : p ∈ scaled b a.1) : p.2 = 0 := by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact ha q hq
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [show macroscopic w L (scaled b a.1) (amplitude c.hbar a.2) =
          returned w L (scaled b a.1) (test a) from rfl,
        instantaneous_returned w A S B hx hL hf _ hScaled, instantaneous_offset_scaled,
        ih (fun a' ha' => hs a' (List.mem_cons_of_mem _ ha')), smul_mul_assoc, mul_smul_comm,
        smul_smul, mul_add, ← cis_mul]
  have he (b : ℝ) : quantumResponse w s L b v = cis (b * β) • quantumResponse w s L 0 v := by
    simp only [quantumResponse, hWord, zero_mul, show cis 0 = 1 by simp [cis], one_smul]
    change (x.F.scaling L).symm
      ((cis (b * β) • (s.map fun a => unitaryOp (w.W (test a))).prod) (x.F.scaling L v)) = _
    rw [smul_apply, map_smul]
    rfl
  have hφ := ((hasDerivAt_id' (0 : ℝ)).mul_const β).ofReal_comp.const_mul Complex.I
  have h := hφ.cexp.smul_const (quantumResponse w s L 0 v)
  convert h using 1
  · funext b
    exact he b
  · simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]

end QG.Scalar.Fields
