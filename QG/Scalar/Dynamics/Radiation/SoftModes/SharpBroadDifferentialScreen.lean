import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Scalar.Dynamics.Radiation.SoftModes.BroadDifferential
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! The real Hamiltonian differential on the complete screen subspace. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson QG.Scalar.Geometry
open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

private theorem broad_screen_im_injective {u v : amplitudeSpace}
    (h : ∀ z : amplitudeSpace, (⟪z,u⟫_ℂ).im = (⟪z,v⟫_ℂ).im) : u = v := by
  have hz : (⟪Complex.I • (u-v), u-v⟫_ℂ).im = 0 := by
    rw [inner_sub_right, Complex.sub_im, h, sub_self]
  change (⟪Complex.I • (u-v).1, (u-v).1⟫_ℂ).im = 0 at hz
  rw [inner_smul_left, Complex.conj_I, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, neg_mul, Complex.neg_im, Complex.I_mul_im,
    ← Complex.ofReal_pow, Complex.ofReal_re, neg_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hz
  exact sub_eq_zero.mp (Subtype.ext hz)

/-- The symmetric label differential descends to bounded real operators on
the screened amplitudes, uniformly on a compact time set. -/
theorem BroadDifferential.screen {I : Set ℝ} {R : ℝ → ValidAmp → Amp}
    (h : BroadDifferential I R) (hI : IsCompact I) :
    ∃ (K : ℝ → amplitudeSpace →L[ℝ] amplitudeSpace) (M : ℝ),
      0 ≤ M ∧ (∀ s ∈ I, ‖K s‖ ≤ M) ∧ (∀ u, ContinuousOn (fun s => K s u) I) ∧
      (∀ s ∈ I, ∀ x : ValidAmp, (K s (amplitudePoint x.2)).1 = ampLp (R s x)) ∧
      ∀ s ∈ I, ∀ u v, (⟪u,K s v⟫_ℂ).im = (⟪v,K s u⟫_ℂ).im := by
  classical
  let rep (u : amplitudeSpace) : ValidAmp :=
    ⟨(point_repr u).choose, (point_repr u).choose_spec.choose⟩
  have hRep (u : amplitudeSpace) : amplitudePoint (rep u).2 = u :=
    (point_repr u).choose_spec.choose_spec
  have hValid (s : I) (x : ValidAmp) : Amplitude (R s.1 x) :=
    (h.curve (fun _ => x) continuousOn_const).valid s.1 s.2
  let image (s : I) (x : ValidAmp) : amplitudeSpace := amplitudePoint (hValid s x)
  let F (s : I) (u : amplitudeSpace) : amplitudeSpace := image s (rep u)
  have hPair (s : I) (x : ValidAmp) (u : amplitudeSpace) :
      (⟪u,image s x⟫_ℂ).im = (⟪amplitudePoint x.2,F s u⟫_ℂ).im := by
    calc
      _ = (⟪amplitudePoint (rep u).2,image s x⟫_ℂ).im := by rw [hRep]
      _ = _ := by simpa only [image, F, amplitudePoint_inner] using h.symmetry s.1 s.2 x (rep u)
  have hSym (s : I) (u z : amplitudeSpace) :
      (⟪z,F s u⟫_ℂ).im = (⟪u,F s z⟫_ℂ).im := by
    simpa only [F, hRep] using hPair s (rep u) z
  have hAction (s : I) (x : ValidAmp) : F s (amplitudePoint x.2) = image s x :=
    broad_screen_im_injective fun z => (hSym s _ z).trans (hPair s x z).symm
  let A (s : I) : amplitudeSpace →ₗ[ℝ] amplitudeSpace :=
    { toFun := F s
      map_add' := fun u v => by
        apply broad_screen_im_injective
        intro z
        rw [hSym s (u+v) z, inner_add_left, inner_add_right, Complex.add_im, Complex.add_im,
          hSym s u z, hSym s v z]
      map_smul' := fun r u => by
        change F s ((r : ℂ) • u) = (r : ℂ) • F s u
        apply broad_screen_im_injective
        intro z
        rw [hSym s ((r : ℂ) • u) z]
        change (⟪(r : ℂ) • u.1,(F s z).1⟫_ℂ).im = (⟪z.1,(r : ℂ) • (F s u).1⟫_ℂ).im
        have hz := (hSym s u z).symm
        change (⟪u.1,(F s z).1⟫_ℂ).im = (⟪z.1,(F s u).1⟫_ℂ).im at hz
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hz] }
  have hClosed (s : I) : IsClosed ((A s).graph : Set (amplitudeSpace × amplitudeSpace)) := by
    have hGraph : ((A s).graph : Set (amplitudeSpace × amplitudeSpace)) =
        ⋂ z : amplitudeSpace, {p | (⟪z,p.2⟫_ℂ).im = (⟪p.1,F s z⟫_ℂ).im} := by
      ext p
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_iInter, mem_ofPred_eq]
      change p.2 = F s p.1 ↔ ∀ z : amplitudeSpace, (⟪z,p.2⟫_ℂ).im = (⟪p.1,F s z⟫_ℂ).im
      constructor
      · intro hp z
        rw [hp]
        exact hSym s p.1 z
      · intro hp
        exact broad_screen_im_injective fun z => (hp z).trans (hSym s p.1 z).symm
    rw [hGraph]
    have hfst : Continuous (Prod.fst : amplitudeSpace × amplitudeSpace → amplitudeSpace) := continuous_fst
    have hsnd : Continuous (Prod.snd : amplitudeSpace × amplitudeSpace → amplitudeSpace) := continuous_snd
    exact isClosed_iInter fun z => isClosed_eq
      (Complex.continuous_im.comp (continuous_const.inner (𝕜 := ℂ) hsnd))
      (Complex.continuous_im.comp (hfst.inner (𝕜 := ℂ) continuous_const))
  let B (s : I) : amplitudeSpace →L[ℝ] amplitudeSpace :=
    ⟨A s, (A s).continuous_of_isClosed_graph (hClosed s)⟩
  let K (s : ℝ) : amplitudeSpace →L[ℝ] amplitudeSpace :=
    if hs : s ∈ I then B ⟨s,hs⟩ else 0
  have hK (s : ℝ) (hs : s ∈ I) : K s = B ⟨s,hs⟩ := dite_eq_left hs
  have hCont (u : amplitudeSpace) : ContinuousOn (fun s => K s u) I := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact ((h.curve (fun _ => rep u) continuousOn_const).continuous).congr fun s hs => by
      change (K s u).1 = _
      rw [hK s hs]
      rfl
  obtain ⟨M,hM⟩ := banach_steinhaus (g := B) fun u => by
    obtain ⟨C,hC⟩ := hI.exists_bound_of_continuousOn (hCont u)
    exact ⟨C,fun s => by simpa only [hK s.1 s.2] using hC s.1 s.2⟩
  refine ⟨K,max 0 M,le_max_left _ _,?_,hCont,?_,?_⟩
  · intro s hs
    rw [hK s hs]
    exact (hM ⟨s,hs⟩).trans (le_max_right _ _)
  · intro s hs x
    rw [hK s hs]
    exact congrArg Subtype.val (hAction ⟨s,hs⟩ x)
  · intro s hs u v
    rw [hK s hs]
    exact hSym ⟨s,hs⟩ v u

end QG.Scalar.Dynamics.Radiation
