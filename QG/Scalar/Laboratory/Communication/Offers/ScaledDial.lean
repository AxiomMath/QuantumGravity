import QG.Scalar.Laboratory.Communication.Offers.ScaledSpares
import QG.Scalar.Laboratory.Dials.DialPacketCore
import QG.Scalar.Laboratory.Communication.Apertures.ApertureLow

/-! The installed clock and mate amplitudes and their whole ordinary
occupation family share the stage dilation. -/

noncomputable section
open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.ScaledDial

open ScalarModel ScalarModel.Lab Boson Canonical.InstalledSupply QG.Scalar.Laboratory
open ScaledLadders ScaledSpares
open private dilate_annular from QG.Scalar.Laboratory.Communication.Apertures.ApertureLow
open private dilate_smul_amp dilate_mate_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private species_scale from QG.Scalar.Laboratory.Communication.Controllers.SpareDilation

variable {c : Constants} {x : Realized c} {ι : Type} {m r : ℕ} {L : ℝ}
  {w w' : Field x} {A : OscFrame w ι} {A' : OscFrame w' ι}
  {O : Ordinary A} {O' : Ordinary A'}
  {F : Canonical.Spares.Frame O m} {F' : Canonical.Spares.Frame O' m}

/-- Physical momentum in the support of a dilated mode pulls back to
the support at its original scale. -/
theorem source_support {f : Amp} {z : Space3} (hz : z ∈ tsupport (dilate L f)) :
    L • z ∈ tsupport f := by
  have h : tsupport (dilate L f) ⊆ (fun p : Space3 => L • p) ⁻¹' tsupport f := by
    have hc : Continuous (fun p : Space3 => L • p) := by fun_prop
    apply closure_minimal _ ((isClosed_tsupport f).preimage hc)
    intro p hp
    by_contra hn
    have hZero := image_eq_zero_of_notMem_tsupport (show L • p ∉ tsupport f from hn)
    apply hp
    funext i
    simp [dilate, hZero]
  exact h hz

/-- The physical support radius shrinks with the reciprocal scale. -/
theorem support_norm_lt (hL : 0 < L) {f : Amp} {R : ℝ}
    (hR : ∀ z ∈ tsupport f, ‖z‖ < R) :
    ∀ z ∈ tsupport (dilate L f), ‖z‖ < R / L := by
  intro z hz
  have h := hR _ (source_support hz)
  rw [norm_smul, Real.norm_of_nonneg hL.le, mul_comm] at h
  exact (lt_div_iff₀ hL).mpr h

/-- The dial remains installed in the given dilated spare frame.
The support constraint is retained at every scale at least one. -/
def modes (M : InstalledDialModes F r) (hL : 1 ≤ L)
    (hq : F'.q = dilate L ∘ F.q) (hp : F'.p = dilate L ∘ F.p) : InstalledDialModes F' r where
  f s k := dilate L (M.f s k)
  smooth s k := ⟨dilate_annular (zero_lt_one.trans_le hL) (M.smooth s k).1,
    species_scale (t := true) (zero_lt_one.trans_le hL) (M.smooth s k).2⟩
  distinct s k u l := by
    simp only [dilate_mate_amp, dilate_pair (zero_lt_one.trans_le hL)]
    exact M.distinct s k u l
  disjoint s k i := by
    simp only [hq, hp, Function.comp_apply, dilate_mate_amp,
      dilate_pair (zero_lt_one.trans_le hL)]
    exact M.disjoint s k i
  unitSupport s k z hz := by
    have h := M.unitSupport s k _ (source_support hz)
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hL)] at h
    have hlen : 0 ≤ c.length := Real.sqrt_nonneg _
    exact (mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg z)) hlen).trans h

theorem modes_f (M : InstalledDialModes F r) (hL : 1 ≤ L)
    (hq : F'.q = dilate L ∘ F.q) (hp : F'.p = dilate L ∘ F.p)
    (s : Canonical.Timing.Preset) (k : Frequency r) :
    (modes M hL hq hp).f s k = dilate L (M.f s k) := rfl

/-- The actual label of an ordinary clock or its reflected mate. -/
def clockLabel (M : InstalledDialModes F r) (i : Clock r) : Amp :=
  if i.2 then realMate (M.f i.1.1 i.1.2) else M.f i.1.1 i.1.2

theorem clockLabel_modes (M : InstalledDialModes F r) (hL : 1 ≤ L)
    (hq : F'.q = dilate L ∘ F.q) (hp : F'.p = dilate L ∘ F.p) (i : Clock r) :
    clockLabel (modes M hL hq hp) i = dilate L (clockLabel M i) := by
  unfold clockLabel
  split_ifs
  · rw [modes_f, dilate_mate_amp]
  · rfl

/-- Both ordinary ladders use the transported columns of the entire
clock occupation decomposition, including the reflected modes. -/
theorem ladders (M : InstalledDialModes F r) (hL : 1 ≤ L)
    (hq : F'.q = dilate L ∘ F.q) (hp : F'.p = dilate L ∘ F.p)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (T : Columns x.H (Clock r → ℕ))
    (hT : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockLabel M i))) (w.freeΦ (modeP (clockLabel M i))) i) :
    ∀ i, ladderAt (columns S L T) (LinearIsometryEquiv.refl ℂ x.H.E)
      (w'.freeΦ (modeQ (clockLabel (modes M hL hq hp) i)))
      (w'.freeΦ (modeP (clockLabel (modes M hL hq hp) i))) i := by
  intro i
  let f := clockLabel M i
  have hValid : Amplitude f := by
    unfold f clockLabel
    split_ifs
    · exact mate_valid (M.smooth _ _).1.1
    · exact (M.smooth _ _).1.1
  rw [clockLabel_modes]
  simpa only [modeQ, modeP, dilate_smul_amp] using
    (ScaledLadders.ladder (w' := w') a S b hx (zero_lt_one.trans_le hL)
      (amplitude_smul (Complex.I / Real.sqrt 2) hValid)
      (amplitude_smul (-(Real.sqrt 2 : ℂ)⁻¹) hValid) T i (hT i))

/-- The sharp cap uses the transported zero-clock range. -/
theorem zero_range (S : Sectors x.H) (L : ℝ) (T : Columns x.H (Clock r → ℕ)) :
    range ((columns S L T).V 0) = S.scaling L '' range (T.V 0) := columns_range S L T 0

/-- The same scaled ordinary columns also admit their dense finite-packet core. -/
theorem packetCore (M : InstalledDialModes F r) (hL : 1 ≤ L)
    (hq : F'.q = dilate L ∘ F.q) (hp : F'.p = dilate L ∘ F.p)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (T : Columns x.H (Clock r → ℕ))
    (hT : ∀ i, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockLabel M i))) (w.freeΦ (modeP (clockLabel M i))) i) :
    Nonempty (DialPacketCore (columns S L T) (modes M hL hq hp).f) :=
  (modes M hL hq hp).packetCore_of_ladders a S b hx (columns S L T)
    (ladders M hL hq hp a S b hx T hT)

end QG.Scalar.Measurements.Laboratory.ScaledDial
