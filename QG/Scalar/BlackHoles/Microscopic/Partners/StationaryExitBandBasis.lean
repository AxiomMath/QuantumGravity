import QG.Scalar.BlackHoles.Microscopic.Partners.StationaryExitBands
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
import QG.Scalar.Geometry.Normalization.EpochProjection

/-! An orthonormal extension of the terminal slot modes inside the
full transverse one-particle band. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Boson QG.Canonical QG.Scalar.Geometry
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.TerminalBand

open private frameRep_amplitude from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

variable {c : Constants} {s : IdleLaw.Setting} {d : Mesh s}

theorem measurable_bands (d : Mesh s) (lines : Finset ℕ) :
    MeasurableSet (ExitBands.bands d lines) := by
  unfold ExitBands.bands
  refine MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => ?_
  apply measurableSet_Ioo.preimage
  fun_prop

theorem bandPart_valid (lines : Finset ℕ) {f : Amp} (hf : Amplitude f) :
    Amplitude (ExitBands.bandPart c d lines f) := by
  have hs := (measurable_bands d lines).preimage
    (show Measurable (frequency c) by unfold frequency; fun_prop)
  refine ⟨fun i => ?_, ?_⟩
  · convert (hf.1 i).indicator hs.nullMeasurableSet using 1
    funext k
    by_cases hk : frequency c k ∈ ExitBands.bands d lines <;>
      simp [ExitBands.bandPart, hk]
  · filter_upwards [hf.2] with k hk
    by_cases he : frequency c k ∈ ExitBands.bands d lines
    · simpa [ExitBands.bandPart, he] using hk
    · simp [ExitBands.bandPart, he, screen_zero]

/-- The one-particle space uses every component supported in the
terminal frequency band, with the original transverse screen. -/
def space (c : Constants) (V : Set ℝ) : Submodule ℂ amplitudeSpace where
  carrier := {u | ∀ᵐ k ∂volume, frequency c k ∉ V → frameRep (u : RealFrameAmbient) k = 0}
  zero_mem' := realFrame_rep_zero.mono fun _ h _ => h
  add_mem' := by
    intro u v hu hv
    filter_upwards [hu, hv, frameRep_add (u : RealFrameAmbient) (v : RealFrameAmbient)]
      with k hk hl he hV
    exact he.trans (by simp [hk hV, hl hV])
  smul_mem' := by
    intro z u hu
    filter_upwards [hu, frameRep_smul z (u : RealFrameAmbient)] with k hk he hV
    exact he.trans (by simp [hk hV])

private def point {V : Set ℝ} {f : Amp} (hf : Amplitude f)
    (hs : ∀ᵐ k ∂volume, frequency c k ∉ V → f k = 0) : space c V :=
  ⟨amplitudePoint hf, by
    filter_upwards [hs, frameRep_ampLp hf] with k hk he h
    exact he.trans (hk h)⟩

private def rep {V : Set ℝ} (u : space c V) : Amp :=
  frameRep ((u : amplitudeSpace) : RealFrameAmbient)

private theorem rep_valid {V : Set ℝ} (u : space c V) : Amplitude (rep u) :=
  frameRep_amplitude u.val.property

private theorem rep_inner {V : Set ℝ} (u v : space c V) :
    pairAmp (rep u) (rep v) = ⟪u,v⟫_ℂ := by
  have h (w : space c V) : ampLp (rep w) = ((w : amplitudeSpace) : RealFrameAmbient) :=
    frameRep_ext (frameRep_ampLp (rep_valid w))
  calc
    _ = ⟪ampLp (rep u), ampLp (rep v)⟫_ℂ := (ampLp_inner (rep_valid u) (rep_valid v)).symm
    _ = _ := congrArg₂ (inner ℂ) (h u) (h v)

private theorem rep_point {V : Set ℝ} {f : Amp} (hf : Amplitude f)
    (hs : ∀ᵐ k ∂volume, frequency c k ∉ V → f k = 0) :
    rep (point hf hs) =ᵐ[volume] f :=
  frameRep_ampLp hf

private theorem rep_supported {V : Set ℝ} (u : space c V) :
    ∀ᵐ k ∂volume, frequency c k ∉ V → rep u k = 0 := u.property

private theorem cut_pair (lines : Finset ℕ) (u : space c (ExitBands.bands d lines)) (f : Amp) :
    pairAmp (rep u) (ExitBands.bandPart c d lines f) = pairAmp (rep u) f := by
  unfold pairAmp
  apply integral_congr_ae
  filter_upwards [rep_supported u] with k hk
  by_cases h : frequency c k ∈ ExitBands.bands d lines
  · simp [ExitBands.bandPart, h]
  · simp [ExitBands.bandPart, h, hk h]

variable (c d) (lines : Finset ℕ)

/-- A maximal family in the full band and its explicit distinguished
slot directions. The slot index remains a natural number. -/
structure Basis (H : Harmonics) where
  carrier : Set (space c (ExitBands.bands d lines))
  orthonormal : Orthonormal ℂ ((↑) : carrier → space c (ExitBands.bands d lines))
  total : (Submodule.span ℂ carrier)ᗮ = ⊥
  slot : (ℕ × lines) ↪ carrier
  slot_amplitude : ∀ i, rep ((slot i).val) =ᵐ[volume] ExitBands.monopoleAt c H d i.1 i.2

variable {c d lines}

private theorem monopole_supported (H : Harmonics) (i : ℕ × lines) :
    ∀ᵐ k ∂volume, frequency c k ∉ ExitBands.bands d lines →
      ExitBands.monopoleAt c H d i.1 i.2 k = 0 :=
  Eventually.of_forall fun _ hk => ExitBands.monopoleAt_zero i.1 i.2
    (fun hi => hk (mem_iUnion₂.mpr ⟨i.2.val, i.2.property, hi⟩))

/-- Extend the original slot directions in the full band. The extra
basis directions account for every other radial, temporal and spin mode
in the measured band. -/
def basis (H : Harmonics) (hs : 0 < spacing s)
    (hpos : ∀ l ∈ lines, 0 < l) : Basis c d lines H := by
  let f (i : ℕ × lines) := ExitBands.monopoleAt c H d i.1 i.2
  have hf (i : ℕ × lines) : Amplitude (f i) :=
    visitWave_valid d hs c H _ (hpos i.2 i.2.property) _
  let v (i : ℕ × lines) : space c (ExitBands.bands d lines) :=
    point (hf i) (monopole_supported H i)
  have hv : Orthonormal ℂ v := orthonormal_iff_ite.mpr fun i j => by
    change ⟪amplitudePoint (hf i),amplitudePoint (hf j)⟫_ℂ = _
    rw [amplitudePoint_inner]
    unfold f ExitBands.monopoleAt
    rw [visitWave_orthonormal d hs c H _ _ (hpos i.2 i.2.property) (hpos j.2 j.2.property)]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨hl, ha⟩
      exact Prod.ext (Int.ofNat.inj (neg_injective ha)) (Subtype.ext (congrArg Prod.snd hl))
    · rintro rfl
      exact ⟨rfl, rfl⟩
  let e : range v → ℕ × lines := fun x => x.property.choose
  have he (u : range v) : v (e u) = u.val := u.property.choose_spec
  have hr : Orthonormal ℂ ((↑) : range v → space c (ExitBands.bands d lines)) := by
    have he' : Function.Injective e := fun u w h =>
      Subtype.ext ((he u).symm.trans ((congrArg v h).trans (he w)))
    have hcomp : v ∘ e = ((↑) : range v → space c (ExitBands.bands d lines)) := funext he
    exact hcomp ▸ hv.comp e he'
  let ext := exists_maximal_orthonormal hr
  let U := ext.choose
  have hU := ext.choose_spec
  refine ⟨U, hU.2.1, (maximal_orthonormal_iff_orthogonalComplement_eq_bot hU.2.1).mp hU.2.2,
    ⟨fun i => ⟨v i, hU.1 (mem_range_self i)⟩, fun i j h =>
      hv.linearIndependent.injective (congrArg Subtype.val h)⟩, fun i => ?_⟩
  exact rep_point (hf i) (monopole_supported H i)

namespace Basis

variable {H : Harmonics} (U : Basis c d lines H)

def mode (i : U.carrier) : Amp := rep i.val

theorem mode_valid (i : U.carrier) : Amplitude (U.mode i) := rep_valid i.val

theorem gram (i j : U.carrier) :
    pairAmp (U.mode i) (U.mode j) = if i = j then 1 else 0 :=
  (rep_inner i.val j.val).trans (orthonormal_iff_ite.mp U.orthonormal i j)

theorem bandPart_pair (i : U.carrier) (f : Amp) :
    pairAmp (U.mode i) (ExitBands.bandPart c d lines f) = pairAmp (U.mode i) f :=
  cut_pair lines i.val f

/-- A transverse amplitude orthogonal to this whole family has no
terminal-band component in the original Lebesgue measure. -/
theorem remainder_bandPart {f : Amp} (hf : Amplitude f)
    (h : ∀ i, pairAmp (U.mode i) f = 0) :
    ExitBands.bandPart c d lines f =ᵐ[volume] 0 := by
  let g := ExitBands.bandPart c d lines f
  have hg : Amplitude g := bandPart_valid lines hf
  have hs : ∀ᵐ k ∂volume, frequency c k ∉ ExitBands.bands d lines → g k = 0 :=
    Eventually.of_forall fun k hk =>
      Set.indicator_of_notMem (s := frequency c ⁻¹' ExitBands.bands d lines)
        (a := k) hk f
  let v := point hg hs
  have ht : v ∈ (Submodule.span ℂ U.carrier)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      rw [← rep_inner, realFrame_pair_congr EventuallyEq.rfl (rep_point hg hs)]
      exact (cut_pair lines u f).trans (h ⟨u,hu⟩)
    | zero => simp
    | add u w _ _ hu hw => simp [inner_add_left, hu, hw]
    | smul z u _ hu => simp [inner_smul_left, hu]
  rw [U.total, Submodule.mem_bot] at ht
  have hz : rep v =ᵐ[volume] (0 : Amp) := by
    rw [ht]
    exact realFrame_rep_zero
  exact (rep_point hg hs).symm.trans hz

end Basis

end QG.Scalar.Microscopic.TerminalBand
