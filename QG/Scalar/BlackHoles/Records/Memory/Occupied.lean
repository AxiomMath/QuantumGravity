import QG.Canonical.BlackHoles.BodyLaunch
import QG.Scalar.BlackHoles.Records.Memory.Readout

/-! Occupied-string bounds on the full digit algebra, with arbitrary flags. -/

noncomputable section
open scoped Classical InnerProductSpace
namespace QG.Scalar.Records
open ScalarModel RecordTape Witness Recognition Canonical.BodyLaunch

variable {P : Tape} {d : Marginals P} {B : P.Part} {H K L : Hilbert}

theorem isometry_refl (T : Op H) :
    isometry (LinearIsometryEquiv.refl ℂ H.E).toLinearIsometry T = T := by
  apply operatorDiag
  intro x
  exact sandwichEntry (H := H) (K := H) _ _ _ _

def canonicalCutRead (P : Tape) : CutRead P (canonicalMarginals P) where
  layout _ := LinearIsometryEquiv.refl ℂ _
  action B A u v := by
    erw [isometry_refl (H := Register (CutString B)) A]
    exact read_entry P B A u v

def labelInclusion (s : Finset (CutString B)) :
    Iso (Register ↥s) (Register (CutString B)) :=
  labelIso ⟨Subtype.val, Subtype.val_injective⟩

theorem labelInclusion_projector (s : Finset (CutString B)) :
    projector (labelInclusion s) = occupiedProjection s := by
  let V := labelInclusion s
  let b := EuclideanSpace.basisFun ↥s ℂ
  have hk (i : ↥s) : V (b i) = ket i.val :=
    labelIso_ket ⟨Subtype.val, Subtype.val_injective⟩ i
  apply ContinuousLinearMap.ext
  intro x
  change V (V.toContinuousLinearMap.adjoint x) = _
  rw [← b.sum_repr' (V.toContinuousLinearMap.adjoint x), map_sum,
    occupiedProjection, ← Finset.sum_attach s, sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, ContinuousLinearMap.adjoint_inner_right]
  change ⟪V (b i),x⟫_ℂ • V (b i) = ⟪ket i.val,x⟫_ℂ • ket i.val
  rw [hk]

theorem projector_transport (U : Unitary K L) (V : Iso H K) :
    projector (U.toLinearIsometry.comp V) =
      isometry U.symm.toLinearIsometry (projector V) := by
  change (U.toLinearIsometry.toContinuousLinearMap.comp V.toContinuousLinearMap).comp
      (U.toLinearIsometry.toContinuousLinearMap.comp V.toContinuousLinearMap).adjoint =
    U.symm.toLinearIsometry.toContinuousLinearMap.adjoint.comp
      ((projector V).comp U.symm.toLinearIsometry.toContinuousLinearMap)
  have hu : U.toLinearIsometry.toContinuousLinearMap.adjoint =
      U.symm.toLinearIsometry.toContinuousLinearMap := U.adjoint_eq_symm
  have hv : U.symm.toLinearIsometry.toContinuousLinearMap.adjoint =
      U.toLinearIsometry.toContinuousLinearMap := U.symm.adjoint_eq_symm
  rw [ContinuousLinearMap.adjoint_comp, hu, hv]
  rfl

def occupiedIso (C : CutRead P d) (s : Finset (CutString B)) :
    Iso (Register ↥s) (d.H B) :=
  (C.layout B).toLinearIsometry.comp (labelInclusion s)

theorem occupiedEffect_eq (C : CutRead P d) (s : Finset (CutString B)) :
    occupiedEffect C B s = d.read B (projector (occupiedIso C s)) := by
  rw [occupiedIso, projector_transport, labelInclusion_projector]
  rfl

/-- No full-rank assumption on either state, and no assumption that a
successful string and a failed string carry different labels. -/
theorem occupied_compress (C : CutRead P d) (s : Finset (CutString B))
    {ρ : State P.H} (h : ρ.read (occupiedEffect C B s) = 1)
    {σ : State (d.H B)} (hσ : Reduced (d.read B) ρ σ) :
    ∃ v : State (Register ↥s), Reduced (isometry (occupiedIso C s)) v σ := by
  apply compressedState_of_read_projector
  rw [hσ, ← occupiedEffect_eq, h]

theorem occupied_size (C : CutRead P d) (s : Finset (CutString B))
    {ρ : State P.H} (h : ρ.read (occupiedEffect C B s) = 1) :
    ∃ t, d.size ρ B t ∧ t ≤ Real.log s.card := by
  obtain ⟨σ,hσ⟩ := channelState (d.split B).left ρ
  have hr : Reduced (d.read B) ρ σ := fun T => (hσ T).symm
  obtain ⟨v,hv⟩ := occupied_compress C s h hr
  have hread := finiteEntropy v
  refine ⟨_, ⟨σ,hr,(EntropyRead_isometry _ hv _).mpr hread⟩, ?_⟩
  have hu := entropy_le_log_rank hread
  change entropy v ≤ Real.log (Module.finrank ℂ (EuclideanSpace ℂ ↥s)) at hu
  rwa [finrank_euclideanSpace, Fintype.card_coe] at hu

theorem occupied_continuity (C : CutRead P d) (s : Finset (CutString B))
    {ρ τ : State P.H} (hρ : ρ.read (occupiedEffect C B s) = 1)
    (hτ : τ.read (occupiedEffect C B s) = 1)
    {u v δ : ℝ} (hu : d.size ρ B u) (hv : d.size τ B v)
    (hd : predual ρ τ ≤ δ) (hδ : δ ≤ 1) :
    |u-v| ≤ δ * (2 + Real.log s.card - Real.log δ) := by
  obtain ⟨a,ha,hua⟩ := hu
  obtain ⟨b,hb,hvb⟩ := hv
  obtain ⟨x,hx⟩ := occupied_compress C s hρ ha
  obtain ⟨y,hy⟩ := occupied_compress C s hτ hb
  have hxy := (predual_all_cuts d B ha hb).trans hd
  rw [predual_isometry _ hx hy] at hxy
  have he := entropy_continuity ((EntropyRead_isometry _ hx _).mp hua)
    ((EntropyRead_isometry _ hy _).mp hvb) hxy hδ
  change |u-v| ≤ δ * (2 + Real.log (Module.finrank ℂ (EuclideanSpace ℂ ↥s)) -
    Real.log δ) at he
  rwa [finrank_euclideanSpace, Fintype.card_coe] at he

end QG.Scalar.Records
