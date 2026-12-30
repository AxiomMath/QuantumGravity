import QG.Scalar.Scattering.Transport.FieldAction
import QG.Scalar.Scattering.LateTime.Waves.FieldMany
import QG.Scalar.Scattering.Transport.FieldSectorPhase
import QG.Scalar.Scattering.Products.FieldPhaseSum

/-! A symmetric phase selecting among the finitely many positive group
energies acts directly on the physical Fock sector. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {c : Constants} {x : Realized c} {k : ℕ}

/-- One symmetric branch of a phase with a split and two or more groups. -/
structure FieldEnergy (c : Constants) (k : ℕ) where
  g : ℕ
  two : 2 ≤ g
  split : g < k
  value : Shell k → ℝ
  measurable : Measurable value
  symm : ∀ (σ : Equiv.Perm (Fin k)) q, value (q ∘ σ) = value q
  select : ∀ q, ∃ π, FieldBlocks g π ∧ value q = signedPhaseEnergy c π q

def FieldEnergy.family (x : Realized c) (e : FieldEnergy c k) (v : x.H.E) (t : ℝ) : x.H.E :=
  fieldSectorPhase x e.measurable t v

def fieldFamilies (x : Realized c) : Submodule ℂ (ℝ → x.H.E) :=
  Submodule.span ℂ {u | ∃ (k : ℕ) (e : FieldEnergy c k) (v : x.H.E), u = e.family x v}

theorem FieldEnergy.mem (e : FieldEnergy c k) (x : Realized c) (v : x.H.E) :
    e.family x v ∈ fieldFamilies x := Submodule.subset_span ⟨k,e,v,rfl⟩

theorem FieldAction.families {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {out : Bool} {Q : Submodule ℂ (ℝ → F)} {T : x.H.E →L[ℂ] F}
    (h : ∀ k (e : FieldEnergy c k) (v : x.H.E),
      (fun t => T (e.family x v t)) ∈ fieldClose out Q) :
    FieldAction out (fieldFamilies x) Q T := by
  apply FieldAction.span
  rintro _ ⟨k,e,v,rfl⟩
  exact h k e v

theorem FieldEnergy.other (e : FieldEnergy c k) (x : Realized c) (v : x.H.E) (t : ℝ)
    {n : ℕ} (hne : n ≠ k) : x.F.wave n (e.family x v t) =ᵐ[volume] 0 :=
  (fieldSectorPhase_wave x e.measurable e.symm t v).2 n hne

theorem FieldEnergy.phase (e : FieldEnergy c k) (x : Realized c) (v : x.H.E) (n : ℕ) :
    FieldPhaseOn c FieldMany (fun t => x.F.wave n (e.family x v t)) := by
  by_cases hn : n = k
  · subst n
    obtain ⟨f,hf,hs,hw⟩ := fieldSectorPhase_group x e.measurable e.symm e.select v
    exact ⟨f,hf,fun π h => hs π (fun hp => h ⟨e.g,hp,e.two,e.split⟩),hw⟩
  · exact (FieldPhaseOn.zero c _).congr fun t => (e.other x v t hn).symm

theorem fieldFamilies_wave {u : ℝ → x.H.E} (h : u ∈ fieldFamilies x) :
    (∃ N : ℕ, ∀ n, N < n → ∀ t, x.F.wave n (u t) =ᵐ[volume] 0) ∧
    ∀ n, FieldPhaseOn c FieldMany (fun t => x.F.wave n (u t)) := by
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  unfold fieldFamilies at h
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k,e,v,rfl⟩ := hu
    exact ⟨⟨k,fun _ hn t => e.other x v t hn.ne'⟩,e.phase x v⟩
  | zero =>
    exact ⟨⟨0, fun n _ _ => Fields.wave_zero S n⟩, fun n =>
      (FieldPhaseOn.zero c _).congr fun _ => (Fields.wave_zero S n).symm⟩
  | add u v _ _ hu hv =>
    obtain ⟨⟨N,hN⟩,hu⟩ := hu
    obtain ⟨⟨M,hM⟩,hv⟩ := hv
    refine ⟨⟨max N M, ?_⟩,fun n => ((hu n).add (hv n)).congr fun t =>
      (S.wave_add n (u t) (v t)).symm⟩
    intro n hn t
    refine (S.wave_add n (u t) (v t)).trans ?_
    simpa only [add_zero] using (hN n ((le_max_left _ _).trans_lt hn) t).add
      (hM n ((le_max_right _ _).trans_lt hn) t)
  | smul z u _ hu =>
    obtain ⟨⟨N,hN⟩,hu⟩ := hu
    refine ⟨⟨N,?_⟩,fun n => ((hu n).smul z).congr fun t => (S.wave_smul n z (u t)).symm⟩
    intro n hn t
    refine (S.wave_smul n z (u t)).trans ?_
    filter_upwards [hN n hn t] with q hq
    rw [Pi.smul_apply, show S.wave n (u t) q = 0 from hq, smul_zero]
    rfl

theorem fieldFamilies_split {u : ℝ → x.H.E} (h : u ∈ fieldFamilies x) :
    SplitOutput x (fun t => x.F.free (-t) (u t)) := by
  obtain ⟨⟨N,hN⟩,hw⟩ := fieldFamilies_wave h
  refine splitOutput_of_signed x u N hN fun n => ?_
  obtain ⟨f,hf,hs,hv⟩ := hw n
  exact ⟨f,⟨hf,fun π hπ => hs π (fun hp => hπ hp.split)⟩,hv⟩

end QG.Scalar.Scattering
