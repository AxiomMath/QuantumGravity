import QG.Canonical.InstalledSupply
import QG.Scalar.Fields.Operators.Extension

/-! The physical shear acts trivially on the separated high amplitudes. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical.InstalledSupply

/-- High amplitudes vanish almost everywhere below the installed radial edge. -/
def HighFieldSupport {c : Constants} (x : Realized c) (f : Amp) : Prop :=
  ∀ᵐ k ∂volume, c.length * ‖k‖ < lowEdge x → f k = 0

theorem highFieldSupport_of_tsupport {c : Constants} (x : Realized c) {f : Amp}
    (hf : ∀ k ∈ tsupport f, lowEdge x ≤ c.length * ‖k‖) : HighFieldSupport x f :=
  ae_of_all _ fun k hk => image_eq_zero_of_notMem_tsupport fun hs => hk.not_ge (hf k hs)

theorem highFieldSupport_smul {c : Constants} {x : Realized c} {f : Amp}
    (hf : HighFieldSupport x f) (t : ℂ) : HighFieldSupport x (t • f) :=
  hf.mono fun k hk h => by
    change t • f k = 0
    rw [hk h, smul_zero]

/-- A single leg at the dyadic upper edge kills the entire cutoff weight. -/
theorem shearWeight_zero_of_high_leg (cut : ShearCut) (k : Shell 3) (i : Fin 3)
    (hi : 2 / (2 : ℝ) ^ cut.first ≤ ‖k i‖) : cut.weight k = 0 := by
  by_contra hn
  have hsmall := (weight_small cut k hn).1
  have hr : 0 ≤ ∑ j : Fin 3, ‖k j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg ‖k j‖
  have hleg : ‖k i‖ ≤ Real.sqrt (∑ j, ‖k j‖ ^ 2) :=
    (Real.le_sqrt (norm_nonneg (k i)) hr).mpr
      (Finset.single_le_sum (f := fun j : Fin 3 => ‖k j‖ ^ 2)
        (fun j _ => sq_nonneg ‖k j‖) (Finset.mem_univ i))
  have hpow : 0 < (2 : ℝ) ^ cut.first := by positivity
  have hlow : 2 ≤ ‖k i‖ * (2 : ℝ) ^ cut.first := (div_le_iff₀ hpow).mp hi
  have hbound : 2 ≤ (2 : ℝ) ^ cut.first * Real.sqrt (∑ j, ‖k j‖ ^ 2) := calc
    2 ≤ ‖k i‖ * (2 : ℝ) ^ cut.first := hlow
    _ = (2 : ℝ) ^ cut.first * ‖k i‖ := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hleg hpow.le
  exact (not_lt_of_ge hbound) hsmall

/-- The cubic density vanishes whenever one leg reaches the upper cutoff edge. -/
theorem cutDensity_zero_of_high_leg (c : Constants) (cut : ShearCut) (v : Amp)
    (p : Space3 × Space3) (i : Fin 3) (hi : 2 / (2 : ℝ) ^ cut.first ≤ ‖planeTriple p i‖) :
    cutDensity c cut v p = 0 := by
  change (cut.weight (planeTriple p) : ℂ) * cubicKernel c v (planeTriple p) = 0
  rw [shearWeight_zero_of_high_leg cut (planeTriple p) i hi, Complex.ofReal_zero, zero_mul]

private theorem highFieldSupport_shift {c : Constants} {x : Realized c} {f : Amp}
    (hf : Amplitude f) (hs : HighFieldSupport x f) : HighFieldSupport x (frameRep (shift f)) := by
  have hneg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hs
  filter_upwards [hs, hneg, shift_rep hf] with k hk hn hr
  intro hlow
  have h₁ := hk hlow
  have h₂ : f (-k) = 0 := hn (by simpa only [norm_neg] using hlow)
  rw [hr]
  ext i
  simp [shiftAmp, rotateScalar, signAmp, undoScalar, realMate, h₁, h₂]

variable {c : Constants} {x : Realized c} (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
  (hx : x.θ.boundary = a.boundary S b)

include hx

private theorem cutoff_le_lowEdge :
    c.length * (2 / (2 : ℝ) ^ a.cut.first) ≤ lowEdge x := by
  unfold lowEdge
  rw [hx]
  exact le_max_right _ _

/-- The contracted cubic of a high shift vanishes with arbitrary other white directions. -/
theorem shear_contraction_high {f : Amp} (hs : HighFieldSupport x f)
    (v w : realFrameSpace) : a.A (shift f) v w = 0 := by
  by_cases hf : Amplitude f
  · let R : ℝ := 2 / (2 : ℝ) ^ a.cut.first
    have hlength : 0 < c.length := by
      unfold Constants.length
      exact Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
    have hnull : ∀ᵐ k ∂volume, k ∉ Metric.sphere (0 : Space3) R := by
      apply ae_iff.mpr
      rw [show {k : Space3 | ¬ k ∉ Metric.sphere 0 R} = Metric.sphere 0 R by ext k; simp]
      exact Measure.addHaar_sphere (volume : Measure Space3) 0 R
    have hshift : ∀ᵐ k ∂volume, ‖k‖ ≤ R → frameRep (shift f) k = 0 := by
      filter_upwards [highFieldSupport_shift hf hs, hnull] with k hk hn hr
      have hlt : ‖k‖ < R := lt_of_le_of_ne hr fun he =>
        hn (by simpa only [Metric.mem_sphere, dist_zero_right] using he)
      exact hk ((mul_lt_mul_of_pos_left hlt hlength).trans_le (cutoff_le_lowEdge a S b hx))
    have hp := (plane_leg_quasiMeasurePreserving 0).ae hshift
    rw [a.eval]
    have hzero (i : Spins 3) :
        (∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => a.K k i)
          (frameRep (shift f)) (frameRep v) (frameRep w) p) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hp] with p hp
      change ‖p.1‖ ≤ R → frameRep (shift f) p.1 = 0 at hp
      by_cases hle : ‖p.1‖ ≤ R
      · rw [spinTriple, hp hle]
        simp
      · have hK : a.K (planeTriple p) i = 0 := by
          apply norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
          have hb := a.bound (planeTriple p) i 0
          change ‖a.K (planeTriple p) i‖ ≤ a.C * (if ‖p.1‖ ≤ R then 1 / ‖p.1‖ else 0) at hb
          simpa only [ite_eq_right hle, mul_zero] using hb
        simp only [spinTriple, hK, zero_mul, Pi.zero_apply]
    simp only [hzero, Finset.sum_const_zero, Complex.zero_re]
  · simp only [shift, dite_eq_right hf, map_zero, zero_apply]

/-- The physical shear phase is the identity on high amplitudes. -/
theorem shear_twist_high {f : Amp} (hs : HighFieldSupport x f)
    (v : x.H.E) : a.twist S b (shift f) v = v := by
  have hA := shear_contraction_high a S b hx hs
  have hpoly (n : ℕ) (u : Fin n → ℝ) :
      (a.form (shift f)).poly b n u = (a.form 0).poly b n u := by
    rw [WickForm.poly_eq, WickForm.poly_eq]
    simp only [a.form_B, a.form_L, a.form_r, hA, map_zero, zero_apply,
      mul_zero, add_zero, Finset.sum_const_zero, sub_zero]
  have hfirst := (a.form (shift f)).tendsto S b (-1 / c.hbar) v
  have hlast := (a.form 0).tendsto S b (-1 / c.hbar) v
  have he : a.twist S b (shift f) v = a.twist S b 0 v := by
    apply tendsto_nhds_unique hfirst
    refine hlast.congr fun n => ?_
    simp only [WickForm.step, S.cylinder_apply, funext (hpoly n)]
  exact he.trans (a.twist_zero S b v)

/-- The cut displacement equals the ordinary displacement on high amplitudes. -/
theorem shear_W_high {f : Amp} (hs : HighFieldSupport x f) :
    a.W S b f = S.displacement f := by
  ext v
  rw [a.W_apply, shear_twist_high a S b hx hs]

/-- Every matching field has the ordinary action on high amplitudes in the installed coordinates. -/
theorem high_field_action (w : Field x) {f : Amp} (hf : Amplitude f) (hs : HighFieldSupport x f)
    (v : x.H.E) : w.W f (x.J v) = x.J (S.displacement f v) := by
  rw [field_action x a S b hx w hf, shear_W_high a S b hx hs]

/-- The physical spectral law of a high amplitude is the transported ordinary law. -/
theorem high_field_law (w : Field x) {f : Amp} (hf : Amplitude f) (hs : HighFieldSupport x f)
    (v : x.H.E) : (w.Φ f).law (x.J v) = (w.freeΦ f).law v :=
  stone_law (field_ordinary x a S b hx w hf) (w.physical f hf) x.J
    (fun t => high_field_action a S b hx w (line_valid hf t) (highFieldSupport_smul hs (t : ℂ))) v

/-- Every measurable spectral multiplier has the same high-amplitude graph in ordinary coordinates. -/
theorem high_field_mult_graph (w : Field x) {f : Amp} (hf : Amplitude f)
    (hs : HighFieldSupport x f) {p : ℝ → ℂ} (hp : Measurable p) (v u : x.H.E) :
    Graph ((w.Φ f).mult p) v u ↔ Graph ((w.freeΦ f).mult p) (x.J.symm v) (x.J.symm u) := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (transferGraph (high_field_law a S b hx w hf hs) hp (x.J.symm v) (x.J.symm u)).symm

/-- The physical generator graph is the ordinary graph after applying `x.J.symm`. -/
theorem high_field_graph (w : Field x) {f : Amp} (hf : Amplitude f)
    (hs : HighFieldSupport x f) (v u : x.H.E) :
    Graph (w.Φ f).operator v u ↔ Graph (w.freeΦ f).operator (x.J.symm v) (x.J.symm u) :=
  high_field_mult_graph a S b hx w hf hs freqMeas v u

/-- The installed position and momentum modes inherit the high-amplitude graph equivalences. -/
theorem high_mode_graphs (w : Field x) {f : Amp} (hf : Amplitude f)
    (hs : HighFieldSupport x f) (v u : x.H.E) :
    (Graph (w.Φ (modeQ f)).operator v u ↔ Graph (w.freeΦ (modeQ f)).operator (x.J.symm v) (x.J.symm u)) ∧
    (Graph (w.Φ (modeP f)).operator v u ↔ Graph (w.freeΦ (modeP f)).operator (x.J.symm v) (x.J.symm u)) :=
  ⟨high_field_graph a S b hx w (amplitude_smul _ hf) (highFieldSupport_smul hs _) v u,
    high_field_graph a S b hx w (amplitude_smul _ hf) (highFieldSupport_smul hs _) v u⟩

/-- The ordinary high-mode ladder is equivalent to the physical ladder on the same columns. -/
theorem high_ladderAt (w : Field x) {f : Amp} (hf : Amplitude f) (hs : HighFieldSupport x f)
    {α : Type} (T : Columns x.H (α → ℕ)) (i : α) :
    ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E) (w.Φ (modeQ f)) (w.Φ (modeP f)) i ↔
      ladderAt T x.J.symm (w.freeΦ (modeQ f)) (w.freeΦ (modeP f)) i := by
  simp only [ladderAt, LinearIsometryEquiv.coe_refl, id_eq,
    high_field_graph a S b hx w (f := modeQ f) (amplitude_smul _ hf)
      (highFieldSupport_smul hs _),
    high_field_graph a S b hx w (f := modeP f) (amplitude_smul _ hf)
      (highFieldSupport_smul hs _)]

end QG.Scalar.Fields
