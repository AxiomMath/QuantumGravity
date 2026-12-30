import QG.Boson.FormLimit
import QG.Boson.PhaseCovariance

/-! The cut Weyl operators on the completed sectors. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Boson.Shear
open ScalarModel Recognition

variable {H : Hilbert} {c : Constants} (a : Shear c) (S : Sectors H) (b : WhiteBasis)
    {f g : Amp}

def twist (d : realFrameSpace) := (a.form d).action S b (-1 / c.hbar)

def W (f : Amp) : Unitary H H := (a.twist S b (shift f)).trans (S.displacement f)

theorem W_apply (f : Amp) (v : H.E) :
    a.W S b f v = S.displacement f (a.twist S b (shift f) v) := rfl

theorem W_independent (b' : WhiteBasis) (f : Amp) :
    a.W S b f = a.W S b' f := by
  ext v
  rw [W_apply, W_apply, twist, twist, WickForm.action_independent S b b']

theorem W_mul (hf : Amplitude f) (hg : Amplitude g) (v : H.E) :
    a.W S b f (a.W S b g v) = ordinaryPhase f g • a.W S b (f+g) v := by
  simp only [W_apply, twist, WickForm.action_translate S b _ hg, S.displacement_mul hf hg,
    shift_add hf hg]
  rw [WickForm.action_add S b _ _ _ (a.poly_add b (shift f) (shift g))]

theorem W_zero (v : H.E) : a.W S b 0 v = v := by
  apply (a.W S b 0).injective
  rw [a.W_mul S b zero_amplitude zero_amplitude, real_phase rfl, one_smul, zero_add]

theorem twist_zero (v : H.E) : a.twist S b 0 v = v := by
  have h := a.W_zero S b v
  rwa [W_apply, shift_zero, S.displacement_zero] at h

theorem W_config (u : realFrameSpace) (v : H.E) :
    a.W S b (configuration u) v = S.M u v := by
  rw [W_apply, shift_config, twist_zero]
  rfl

theorem W_inv (hf : Amplitude f) (v : H.E) : a.W S b f (a.W S b (-f) v) = v := by
  rw [a.W_mul S b hf (amplitude_neg hf), real_phase, one_smul, add_neg_cancel, W_zero]
  simp [pairAmp]

theorem W_tendsto {ι : Type} {l : Filter ι} {u : ι → Amp}
    (hu : ∀ i, Amplitude (u i)) (hf : Amplitude f)
    (hl : Tendsto (fun i => ampLp (u i)) l (𝓝 (ampLp f))) (v : H.E) :
    Tendsto (fun i => a.W S b (u i) v) l (𝓝 (a.W S b f v)) := by
  have hp := a.form_tendsto b (shift_tendsto hu hf hl)
  exact unitary_tendsto_apply (U := fun i => S.displacement (u i)) (V := S.displacement f)
    (S.displacement_tendsto hu hf hl)
    ((a.form (shift f)).action_tendsto S b (A := fun i => a.form (shift (u i))) hp _ v)

theorem W_label (z w : Label) (v : H.E) :
    a.W S b (amplitude c.hbar z) (a.W S b (amplitude c.hbar w) v) =
      phase c.hbar (sigma z w) • a.W S b (amplitude c.hbar (z + w)) v := by
  rw [W_mul _ _ _ (amplitude_valid c.quantum _) (amplitude_valid c.quantum _),
    phase_label c.quantum, amplitude_add_label]

theorem strong (v : H.E) :
    Continuous fun z => a.W S b (amplitude c.hbar z) v := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact a.W_tendsto S b (amplitude_valid c.quantum) (amplitude_valid c.quantum z)
    ((ampLp_continuous c.quantum).tendsto _) v

theorem W_line (z : Label) (s t : ℝ) (v : H.E) :
    a.W S b (amplitude c.hbar (s • z)) (a.W S b (amplitude c.hbar (t • z)) v) =
      a.W S b (amplitude c.hbar ((s+t) • z)) v := by
  rw [a.W_mul S b (amplitude_valid c.quantum _) (amplitude_valid c.quantum _),
    ← amplitude_add_label, ← add_smul, real_phase, one_smul]
  rw [amplitude_smul_label, amplitude_smul_label]
  let f := amplitude c.hbar z
  change pairAmp ((s : ℂ) • f) ((t : ℂ) • f) = pairAmp ((t : ℂ) • f) ((s : ℂ) • f)
  simp only [pair_smul_left, pair_smul_right, Complex.conj_ofReal]
  ring

theorem W_shift_zero {z : Label} (hz : commutingShift z = 0) (v : H.E) :
    a.W S b (amplitude c.hbar z) v = S.displacement (amplitude c.hbar z) v := by
  rw [W_apply, shift_zero_of_commuting c.quantum hz, twist_zero]

theorem W_commutant (T : Op H)
    (ht : ∀ z v, T (a.W S b (amplitude c.hbar z) v) = a.W S b (amplitude c.hbar z) (T v)) :
    ∃ s : ℂ, ∀ v, T v = s • v := by
  have hall (f : Amp) (hf : Amplitude f) (v : H.E) :
      T (a.W S b f v) = a.W S b f (T v) := by
    obtain ⟨z,hz⟩ := label_approx c.quantum hf
    have hv := a.W_tendsto S b (fun i => amplitude_valid c.quantum (z i)) hf hz
    exact tendsto_nhds_unique (((T.continuous.tendsto _).comp (hv v)).congr
      (fun n => ht (z n) v)) (hv (T v))
  have hm (u : realFrameSpace) (v : H.E) : T (S.M u v) = S.M u (T v) := by
    simpa only [a.W_config S b] using hall _ (config_valid u) v
  apply S.ordinary_commutant T
  intro f hf v
  obtain ⟨w,rfl⟩ := (a.twist S b (shift f)).surjective v
  have h := hall f hf w
  rw [W_apply, W_apply, twist, ← WickForm.commutes _ _ _ _ T hm] at h
  exact h

theorem action (z : Label) (v : H.E) :
    Tendsto (fun n : ℕ => S.displacement (amplitude c.hbar z)
      ((S.joint b n).bounded (fun x => forward c.hbar 1 (wickDifference c a.cut (frame b) z x)) v))
      atTop (𝓝 (a.W S b (amplitude c.hbar z) v)) := by
  have h := (a.form (shift (amplitude c.hbar z))).tendsto S b (-1 / c.hbar) v
  apply (((S.displacement (amplitude c.hbar z)).continuous.tendsto _).comp h).congr
  intro n
  have hw : (fun x : Fin n → ℝ => forward c.hbar 1 (wickDifference c a.cut (frame b) z x)) =
      Recognition.wave (-1 / c.hbar) ∘ (a.form (shift (amplitude c.hbar z))).poly b n := by
    funext x
    rw [a.wickDifference_eq, Function.comp_apply, forward, Recognition.wave]
    congr 1
    push_cast
    ring
  rw [hw]
  rfl

def cutField : CutField c H (S.fock c.hbar) where
  cut := a.cut
  basis := frame b
  frame := frame_real b
  joint := S.joint b
  commuting := S.commuting b
  integral _ x z := a.shifted_integrable z _ (combination_valid b x)
  measurable z n := by
    rw [show wickDifference c a.cut (frame b) z (n := n) =
      (a.form (shift (amplitude c.hbar z))).poly b n from funext (a.wickDifference_eq b z)]
    exact WickForm.measurable _ _ _
  W z := a.W S b (amplitude c.hbar z)
  action := a.action S b

end QG.Boson.Shear
