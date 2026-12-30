import QG.Canonical.BlackHoles.AxialInput
import QG.Boson.AmpSpace
import QG.Boson.Actions
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.Sequences
import QG.Recognition.Total

/-! Axial parity is the Fock lift of the orthogonal sign change on the
closed odd-harmonic subspace of the original Fourier L² amplitude space. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson
open scoped Classical InnerProductSpace Topology
open QG.Recognition
open QG.Canonical.BH.AxialInput

namespace QG.Scalar.Binding.AxialParity

private def validSpan (B : Harmonics) : Submodule ℂ RealFrameAmbient where
  carrier := {v | ∃ a ∈ Submodule.span ℂ (annularAxial B), Amplitude a ∧ ampLp a = v}
  zero_mem' := ⟨0, Submodule.zero_mem _, zero_amplitude, ampLp_zero⟩
  add_mem' := by
    rintro v w ⟨a, ha, hA, rfl⟩ ⟨b, hb, hB, rfl⟩
    exact ⟨a+b, Submodule.add_mem _ ha hb, amplitude_add hA hB, ampLp_add hA hB⟩
  smul_mem' := by
    rintro z v ⟨a, ha, hA, rfl⟩
    exact ⟨z • a, Submodule.smul_mem _ z ha, amplitude_smul z hA, ampLp_smul z hA⟩

/-- The Hilbert closure of the original valid annular odd harmonics. -/
def axialSpace (B : Harmonics) : Submodule ℂ RealFrameAmbient :=
  (validSpan B).topologicalClosure

private instance (B : Harmonics) : CompleteSpace (axialSpace B) :=
  (validSpan B).isClosed_topologicalClosure.completeSpace_coe

private theorem closed_screen : IsClosed {v : RealFrameAmbient |
    ∀ᵐ k ∂volume, Screen k (frameRep v k)} := by
  apply IsSeqClosed.isClosed
  intro v w hv hw
  obtain ⟨j, -, h⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  have hs : ∀ᵐ k ∂volume, ∀ n, Screen k (frameRep (v (j n)) k) :=
    ae_all_iff.mpr fun n => hv (j n)
  filter_upwards [h, hs] with k hk hs'
  exact (frame_screen_closed k).mem_of_tendsto
    (tendsto_pi_nhds.mpr fun a =>
      (PiLp.continuous_apply 2 (fun _ : Component => ℂ) a).continuousAt.tendsto.comp hk)
    (Eventually.of_forall hs')

private theorem rep_valid_of_mem {B : Harmonics} {v : RealFrameAmbient} (hv : v ∈ axialSpace B) :
    Amplitude (frameRep v) := by
  refine ⟨fun a => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a).comp_memLp v, ?_⟩
  apply (closure_minimal (s := ((validSpan B : Submodule ℂ RealFrameAmbient) : Set RealFrameAmbient))
    ?_ closed_screen) hv
  rintro _ ⟨a, -, ha, rfl⟩
  filter_upwards [frameRep_ampLp ha, ha.2] with k hk hs
  rwa [hk]

private theorem ampLp_rep {v : RealFrameAmbient} (hv : Amplitude (frameRep v)) :
    ampLp (frameRep v) = v :=
  frameRep_ext (frameRep_ampLp hv)

private theorem axial_valid {B : Harmonics} {a : Amp} (h : axial B a) : Amplitude a := by
  obtain ⟨_, _, hA, _, _⟩ := h
  exact hA

private theorem ampLp_mem_of_axial {B : Harmonics} {a : Amp} (ha : axial B a) :
    ampLp a ∈ axialSpace B := by
  obtain ⟨u, hu, ha, hv, hlim⟩ := ha
  let t n := if Amplitude (u n) then u n else 0
  have ht (n : ℕ) : Amplitude (t n) := by
    by_cases h : Amplitude (u n) <;> simp [t, h, zero_amplitude]
  have he : (fun n => normAmp (u n - a)) =ᶠ[atTop] fun n => normAmp (t n - a) := by
    filter_upwards [hv] with n hn
    simp [t, hn]
  have htlim := (ampLp_tendsto ht ha).mpr (hlim.congr' he)
  apply (validSpan B).isClosed_topologicalClosure.mem_of_tendsto htlim
  apply Eventually.of_forall
  intro n
  apply (validSpan B).le_topologicalClosure
  exact ⟨t n, by by_cases h : Amplitude (u n) <;> simp [t, h, hu n], ht n, rfl⟩

private theorem axial_of_ampLp_mem {B : Harmonics} {a : Amp} (ha : Amplitude a)
    (hA : ampLp a ∈ axialSpace B) : axial B a := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hA
  choose u hu hvalid hread using hv
  refine ⟨u, hu, ha, Eventually.of_forall hvalid, (ampLp_tendsto hvalid ha).mp ?_⟩
  simpa only [hread] using hlim

/-- Membership in the closed Fourier subspace is exactly the canonical
sequential definition on admissible amplitudes. -/
theorem axial_iff {B : Harmonics} {a : Amp} (ha : Amplitude a) :
    axial B a ↔ ampLp a ∈ axialSpace B :=
  ⟨ampLp_mem_of_axial, axial_of_ampLp_mem ha⟩

/-- Orthogonal projection decomposes every screened amplitude into the
actual axial subspace and its actual complex orthogonal complement. -/
theorem decomposition (B : Harmonics) {f : Amp} (hf : Amplitude f) :
    ∃ a b, axial B a ∧ complement B b ∧ f =ᵐ[volume] a+b := by
  let v := (axialSpace B).starProjection (ampLp f)
  let a := frameRep v
  let b := f-a
  have hv : v ∈ axialSpace B := (axialSpace B).starProjection_apply_mem _
  have ha : Amplitude a := rep_valid_of_mem hv
  have hb : Amplitude b := amplitude_sub hf ha
  have hra : ampLp a = v := ampLp_rep ha
  have hrb : ampLp b = ampLp f-v := (ampLp_sub hf ha).trans (congrArg (ampLp f - ·) hra)
  refine ⟨a, b, (axial_iff ha).mpr (hra ▸ hv), ⟨hb, ?_⟩, EventuallyEq.of_eq ?_⟩
  · intro z hz
    rw [← ampLp_inner (axial_valid hz) hb, hrb]
    exact ((axialSpace B).mem_orthogonal _).mp
      ((axialSpace B).sub_starProjection_mem_orthogonal _) _ (ampLp_mem_of_axial hz)
  · simp [b]

private def flipAmp (B : Harmonics) (f : Amp) : Amp :=
  frameRep ((axialSpace B)ᗮ.reflection (ampLp f))

private theorem flipAmp_valid (B : Harmonics) {f : Amp} (hf : Amplitude f) :
    Amplitude (flipAmp B f) := by
  let u := (axialSpace B).starProjection (ampLp f)
  have hu : Amplitude (frameRep u) :=
    rep_valid_of_mem ((axialSpace B).starProjection_apply_mem _)
  have hv : flipAmp B f =ᵐ[volume] f - (2 : ℂ) • frameRep u := by
    rw [flipAmp, Submodule.reflection_orthogonal_apply, Submodule.reflection_apply, neg_sub]
    simpa only [u, sub_eq_add_neg, neg_smul, two_smul, two_nsmul] using
      (frameRep_add (ampLp f) (-(2 : ℂ) • u)).trans
        ((frameRep_ampLp hf).add ((frameRep_smul (-(2 : ℂ)) u)))
  have h₀ := amplitude_sub hf (amplitude_smul (2 : ℂ) hu)
  refine ⟨fun a => (memLp_congr_ae (hv.fun_comp fun v => v a)).mpr (h₀.1 a), ?_⟩
  filter_upwards [hv, h₀.2] with k hk hs
  rwa [hk]

open private lift_exists from QG.Boson.Actions

private theorem unitary_exists {c : Constants} (x : Realized c) (B : Harmonics) :
    ∃ U : Unitary x.H x.H, ∀ f, Amplitude f → U (x.F.expVec f) = x.F.expVec (flipAmp B f) := by
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hE {u : Amp} (hu : Amplitude u) : x.F.expVec u = S.expVec u := by
    apply S.ext
    intro n
    exact (x.F.exponential u hu n).trans (S.exponential hu n).symm
  have hLp {u : Amp} (hu : Amplitude u) :
      ampLp (flipAmp B u) = (axialSpace B)ᗮ.reflection (ampLp u) :=
    ampLp_rep (flipAmp_valid B hu)
  obtain ⟨U, hU⟩ := lift_exists S (flipAmp B) (flipAmp_valid B) (fun {f g} hf hg => by
      rw [← ampLp_inner (flipAmp_valid B hf) (flipAmp_valid B hg), hLp hf, hLp hg,
        LinearIsometryEquiv.inner_map_map, ampLp_inner hf hg]) (fun {f} hf => by
      refine ⟨flipAmp B f, flipAmp_valid B hf, ?_⟩
      rw [flipAmp, hLp hf, Submodule.reflection_reflection]
      exact frameRep_ampLp hf)
  exact ⟨U, fun u hu => by rw [hE hu, hE (flipAmp_valid B hu), hU u hu]⟩

/-- The canonical sign unitary on the complete ordinary Fock space. -/
def parity {c : Constants} (x : Realized c) (B : Harmonics) : Parity x B where
  flip := (unitary_exists x B).choose
  decomposition := fun _ hf => decomposition B hf
  coherent := by
    intro a b ha hb
    have ha' : Amplitude a := axial_valid ha
    have hB : ampLp b ∈ (axialSpace B)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      have hV := rep_valid_of_mem hv
      have he := hb.2 _ ((axial_iff hV).mpr ((ampLp_rep hV).symm ▸ hv))
      rwa [← ampLp_inner hV hb.1, ampLp_rep hV] at he
    have hm : (axialSpace B)ᗮ.reflection (ampLp (a+b)) = ampLp (-a+b) := by
      have hA := ampLp_mem_of_axial ha
      rw [ampLp_add ha' hb.1, map_add, ampLp_add (amplitude_neg ha') hb.1, ampLp_neg ha',
        Submodule.reflection_mem_subspace_eq_self hB, Submodule.reflection_orthogonal_apply,
        Submodule.reflection_mem_subspace_eq_self hA]
    rw [(unitary_exists x B).choose_spec _ (amplitude_add ha' hb.1)]
    let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    have hE {u : Amp} (hu : Amplitude u) : x.F.expVec u = S.expVec u := by
      apply S.ext
      intro n
      exact (x.F.exponential u hu n).trans (S.exponential hu n).symm
    rw [hE (flipAmp_valid B (amplitude_add ha' hb.1)), hE (amplitude_add (amplitude_neg ha') hb.1)]
    apply S.expVec_congr (flipAmp_valid B (amplitude_add ha' hb.1)) (amplitude_add (amplitude_neg ha') hb.1)
    rw [flipAmp, hm]
    exact frameRep_ampLp (amplitude_add (amplitude_neg ha') hb.1)

private theorem flipAmp_lp (B : Harmonics) {u : Amp} (hu : Amplitude u) :
    ampLp (flipAmp B u) = (axialSpace B)ᗮ.reflection (ampLp u) :=
  ampLp_rep (flipAmp_valid B hu)

private theorem eq_of_ampLp {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (h : ampLp f = ampLp g) : f =ᵐ[volume] g :=
  (frameRep_ampLp hf).symm.trans (h ▸ frameRep_ampLp hg)

private theorem fock_exp_congr {H : Hilbert} {h : ℝ} (F : Fock H h)
    {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) (he : u =ᵐ[volume] v) :
    F.expVec u = F.expVec v := by
  let S : Sectors H := ⟨F.wave, F.valid, F.inner, F.full⟩
  have hE {u : Amp} (hu : Amplitude u) : F.expVec u = S.expVec u := by
    apply S.ext
    intro n
    exact (F.exponential u hu n).trans (S.exponential hu n).symm
  rw [hE hu, hE hv, S.expVec_congr hu hv he]

private theorem fock_D_congr {H : Hilbert} {h : ℝ} (F : Fock H h)
    {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) (he : u =ᵐ[volume] v) :
    F.D u = F.D v := by
  apply unitaryOnTotal ((totalSpan _).mpr
    ((coherent_range F.expVec).symm ▸ F.total : Dense
      (Submodule.span ℂ (Set.range (fun f : ValidAmp => F.expVec f)) : Set H.E)))
  rintro ⟨g,hg⟩
  rw [F.ordinary u g hu hg, F.ordinary v g hv hg,
    realFrame_pair_congr he he, realFrame_pair_congr he (EventuallyEq.rfl (f := g)),
    fock_exp_congr F (amplitude_add hu hg) (amplitude_add hv hg) (he.add EventuallyEq.rfl)]

private theorem flip_weyl {c : Constants} (x : Realized c) (B : Harmonics)
    {u : Amp} (hu : Amplitude u) :
    (x.F.D u).trans (parity x B).flip = (parity x B).flip.trans (x.F.D (flipAmp B u)) := by
  let F := x.F
  let V := (parity x B).flip
  have hV (g : Amp) (hg : Amplitude g) : V (F.expVec g) = F.expVec (flipAmp B g) :=
    (unitary_exists x B).choose_spec g hg
  have hPair {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
      pairAmp (flipAmp B f) (flipAmp B g) = pairAmp f g := by
    rw [← ampLp_inner (flipAmp_valid B hf) (flipAmp_valid B hg), flipAmp_lp B hf,
      flipAmp_lp B hg, LinearIsometryEquiv.inner_map_map, ampLp_inner hf hg]
  apply unitaryOnTotal ((totalSpan _).mpr
    ((coherent_range F.expVec).symm ▸ F.total : Dense
      (Submodule.span ℂ (Set.range (fun f : ValidAmp => F.expVec f)) : Set x.H.E)))
  rintro ⟨g,hg⟩
  have hSum : flipAmp B (u+g) =ᵐ[volume] flipAmp B u + flipAmp B g := by
    apply eq_of_ampLp (flipAmp_valid B (amplitude_add hu hg))
      (amplitude_add (flipAmp_valid B hu) (flipAmp_valid B hg))
    rw [flipAmp_lp B (amplitude_add hu hg), ampLp_add hu hg, map_add,
      ampLp_add (flipAmp_valid B hu) (flipAmp_valid B hg), flipAmp_lp B hu, flipAmp_lp B hg]
  change V (F.D u (F.expVec g)) = F.D (flipAmp B u) (V (F.expVec g))
  rw [F.ordinary u g hu hg, map_smul, hV _ (amplitude_add hu hg), hV g hg,
    F.ordinary _ _ (flipAmp_valid B hu) (flipAmp_valid B hg), hPair hu hu, hPair hu hg,
    fock_exp_congr F (flipAmp_valid B (amplitude_add hu hg))
      (amplitude_add (flipAmp_valid B hu) (flipAmp_valid B hg)) hSum]

/-- The actual ordinary Weyl displacement of an axial amplitude changes
sign under the canonical parity, on every Fock vector. -/
theorem odd_weyl {c : Constants} (x : Realized c) (B : Harmonics)
    {u : Amp} (hu : axial B u) (v : x.H.E) :
    (parity x B).flip (x.F.D u v) = x.F.D (-u) ((parity x B).flip v) := by
  have hU := axial_valid hu
  have h : flipAmp B u =ᵐ[volume] -u := by
    apply eq_of_ampLp (flipAmp_valid B hU) (amplitude_neg hU)
    rw [flipAmp_lp B hU, ampLp_neg hU, Submodule.reflection_orthogonal_apply,
      Submodule.reflection_mem_subspace_eq_self (ampLp_mem_of_axial hu)]
  have he := flip_weyl x B hU
  rw [fock_D_congr x.F (flipAmp_valid B hU) (amplitude_neg hU) h] at he
  exact DFunLike.congr_fun he v

end QG.Scalar.Binding.AxialParity
