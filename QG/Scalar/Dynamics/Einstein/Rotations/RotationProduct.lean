import QG.Scalar.Dynamics.Einstein.Rotations.RotationCut

/-! Composition and inversion of the displaced rotations and their tangents. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Radiation
open Scattering.RadialRegistration (base)
open QG.Scalar.Geometry (tangentId tangentComp tangentInv tangentBound_comp)
open QG.Scalar.Geometry.DifferenceProof (mapValid mapSub normCongr)
open private norm_add_le_amp from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Uniform tangent bounds let the two strong identity limits compose. -/
theorem RotationLimit.trans {R Q : ℕ → Tangent} (hR : RotationLimit R) (hQ : RotationLimit Q) :
    RotationLimit (fun n => tangentComp (R n) (Q n)) := by
  obtain ⟨⟨A, hA⟩, hR⟩ := hR
  obtain ⟨⟨B, hB⟩, hQ⟩ := hQ
  constructor
  · exact ⟨A * B, hA.mp (hB.mono fun _ hb ha => tangentBound_comp ha hb)⟩
  · intro u hu
    have hUpper : Tendsto (fun n => B * normAmp ((R n).direct u - u) +
        normAmp ((Q n).direct u - u)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using ((hR u hu).const_mul B).add (hQ u hu)
    refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) ?_ hUpper
    filter_upwards [hB] with n hn
    let f := (R n).direct u
    let T := (Q n).direct
    have hf : Amplitude f := mapValid (R n).continuous.1 hu
    have hTf : Amplitude (T f) := mapValid (Q n).continuous.1 hf
    have hTu : Amplitude (T u) := mapValid (Q n).continuous.1 hu
    change normAmp (T f - u) ≤ B * normAmp (f - u) + normAmp (T u - u)
    calc
      normAmp (T f - u) = normAmp ((T f - T u) + (T u - u)) := by rw [sub_add_sub_cancel]
      _ ≤ normAmp (T f - T u) + normAmp (T u - u) :=
        norm_add_le_amp (amplitude_sub hTf hTu) (amplitude_sub hTu hu)
      _ = normAmp (T (f - u)) + normAmp (T u - u) := by
        rw [normCongr (mapSub (Q n).continuous.1 hf hu)]
      _ ≤ _ := add_le_add ((hn.2 _ (amplitude_sub hf hu)).1) le_rfl

/-- The uniform inverse bound transfers the strong identity limit to the inverse. -/
theorem RotationLimit.symm {R : ℕ → Tangent} (h : RotationLimit R) :
    RotationLimit (fun n => tangentInv (R n)) := by
  obtain ⟨⟨K, hK⟩, hR⟩ := h
  refine ⟨⟨K, hK.mono fun _ hn => ⟨hn.1, fun u hu => (hn.2 u hu).symm⟩⟩, ?_⟩
  intro u hu
  exact particle_pull_limit (U := fun _ => tangentId) (fun _ => hu) (fun _ => hu) hK (hR u hu)

private theorem cut_expansion_congr {H : Hilbert} {S : Sectors H} {h : ℝ} {L : ℕ → ℝ}
    {U U' : ℕ → Unitary H H} {R : ℕ → Tangent} (hCut : CutExpansion S h L U R)
    (he : ∀ᶠ n in atTop, ∀ v, U n v = U' n v) : CutExpansion S h L U' R := by
  obtain ⟨V, hV, hF, hB, hExp⟩ := hCut
  refine ⟨V, hV, hF, hB, ?_⟩
  intro v hv p hp
  obtain ⟨u, hu, hError⟩ := hExp v hv p hp
  refine ⟨u, hu, ?_⟩
  filter_upwards [he, hError] with n hn hError
  rwa [← hn (v n)]

variable {c : Constants} {L : ℕ → ℝ} {a g z : ℕ → Amp}
    {U V : ℕ → Unitary completedHilbert completedHilbert}

/-- The common intermediate laboratory frame cancels in the composition. -/
theorem RotationCut.trans (h₁ : RotationCut c L a g U) (h₂ : RotationCut c L g z V)
    (hL : Tendsto L atTop atTop) : RotationCut c L a z (fun n => (U n).trans (V n)) := by
  obtain ⟨R, hR, hCut⟩ := h₁
  obtain ⟨Q, hQ, hCut'⟩ := h₂
  refine ⟨_, hR.trans hQ, cut_expansion_congr (hCut.trans hCut' hL) ?_⟩
  exact .of_forall fun n v => by
    let F (d : ℕ → Amp) : Unitary completedHilbert completedHilbert :=
      pulseLabFrame (base c) completedSectors (L n) (d n)
    exact congrArg (fun w => (F z).symm (V n w)) ((F g).apply_symm_apply (U n (F a v)))

/-- Reversing the rotation interchanges the laboratory frames. -/
theorem RotationCut.symm (h : RotationCut c L a g U) (hL : Tendsto L atTop atTop) :
    RotationCut c L g a (fun n => (U n).symm) := by
  obtain ⟨R, hR, hCut⟩ := h
  refine ⟨_, hR.symm, cut_expansion_congr (hCut.symm hL) ?_⟩
  exact .of_forall fun _ _ => rfl

/-- Eventual agreement of the two frames and of the physical rotation
preserves the cut and its limiting tangent. -/
theorem RotationCut.congr {a' g' : ℕ → Amp} {U' : ℕ → Unitary completedHilbert completedHilbert}
    (h : RotationCut c L a g U) (ha : a =ᶠ[atTop] a') (hg : g =ᶠ[atTop] g')
    (hU : ∀ᶠ n in atTop, ∀ v, U n v = U' n v) : RotationCut c L a' g' U' := by
  obtain ⟨R, hR, hCut⟩ := h
  refine ⟨R, hR, cut_expansion_congr hCut ?_⟩
  filter_upwards [ha, hg, hU] with n ha hg hU
  intro v
  rw [ha, hg, show U n = U' n from LinearIsometryEquiv.ext hU]

end QG.Scalar.Dynamics.Einstein
