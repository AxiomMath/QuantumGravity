import QG.Scalar.Scattering.UpperClock.Operators.FieldTrialCartesianFibre
import QG.Scalar.Scattering.Transport.FieldPacketAdjoint
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegMomentum
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveSpin

/-! Phase identities on the literal Fock coordinates used by the changed-leg row. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private ae_trialAnnularAppend trialAnnularInput_ae_all
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularFockInput
open private spectatorChart spectatorChart_preserving annularSpectator_restrict
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier
open private changedLegAppend changedLegAppend_preserving changedLegChart changedLegChart_preserving
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegCarrier
open private trialAnnularChangedLegMap from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegRow
open private trialFieldMomentum from QG.Scalar.Scattering.UpperClock.Operators.FieldTrialCartesianFibre

def fieldTrialPackets {X : Type*} [MeasurableSpace X] (μ : Measure X) (c : Constants)
    {k : ℕ} {q : X → Shell k} (hq : Measurable q) : Submodule ℂ (ℝ → Lp ℂ 2 μ) :=
  Submodule.span ℂ {u | ∃ π : SignedPhasePartition k, FieldMany π ∧
    ∃ a : Lp ℂ 2 μ, u = fun t => fieldPacketPhase μ c hq π t a}

theorem fieldTrialPackets_mem {X : Type*} [MeasurableSpace X] (μ : Measure X) (c : Constants)
    {k : ℕ} {q : X → Shell k} (hq : Measurable q) {π : SignedPhasePartition k}
    (hp : FieldMany π) (a : Lp ℂ 2 μ) :
    (fun t => fieldPacketPhase μ c hq π t a) ∈ fieldTrialPackets μ c hq :=
  Submodule.subset_span ⟨π,hp,a,rfl⟩

section ScalarPhase
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : Constants}
  (x : Realized c) {k : ℕ} {q : X → Shell k} (hq : Measurable q)
  (T : x.H.E →L[ℂ] Lp ℂ 2 μ)
  (hT : ∀ {E : Shell k → ℝ} (hm : Measurable E)
    (_he : ∀ (σ : Equiv.Perm (Fin k)) z, E (z ∘ σ) = E z) t v,
    ⇑(T (fieldSectorPhase x hm t v)) =ᵐ[μ] fun z =>
      cis (-(t / c.hbar) * E (q z)) * T v z)

include hq hT in
private theorem fieldTrialScalarInput (e : FieldEnergy c k) (v : x.H.E) :
    ∃ a : SignedPhasePartition k → Lp ℂ 2 μ,
      (∀ π, ¬ FieldMany π → a π = 0) ∧ ∀ t, T (e.family x v t) =
        ∑ π, fieldPacketPhase μ c hq π t (a π) := by
  classical
  obtain ⟨B, hB, hphase, hpartition⟩ := fieldSectorPhase_cells c e.measurable e.select
  let C (p : SignedPhasePartition k) := q ⁻¹' B p
  have ha (p : SignedPhasePartition k) : MemLp ((C p).indicator (T v)) 2 μ :=
    (Lp.memLp (T v)).indicator ((hB p).preimage hq).nullMeasurableSet
  let a (p : SignedPhasePartition k) := (ha p).toLp _
  refine ⟨a, ?_, ?_⟩
  · intro p hp
    have he : C p = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz =>
      hp ⟨e.g, (hphase p (q z) hz).1, e.two, e.split⟩
    apply Lp.ext
    exact (ha p).coeFn_toLp.trans (by
      rw [he, Set.indicator_empty]
      exact (Lp.coeFn_zero ℂ 2 μ).symm)
  · intro t
    have hterm (p : SignedPhasePartition k) :
        ⇑(fieldPacketPhase μ c hq p t (a p)) =ᵐ[μ]
          fun z => signedPhaseFactor c p t (q z) * (C p).indicator (T v) z :=
      (fieldPacketPhase_ae μ c hq p t (a p)).trans
        ((ha p).coeFn_toLp.mono fun z hz => congrArg (_ * ·) hz)
    apply Lp.ext
    filter_upwards [hT e.measurable e.symm t v, ae_all_iff.mpr hterm,
      Lp.coeFn_fun_finsetSum Finset.univ (fun p => fieldPacketPhase μ c hq p t (a p))]
      with z h₁ h₂ h₃
    change T (fieldSectorPhase x e.measurable t v) z = _
    rw [h₁, h₃]
    obtain ⟨p, hp, huniq⟩ := hpartition (q z)
    rw [Finset.sum_eq_single p]
    · rw [h₂, indicator_of_mem (show z ∈ C p from hp), (hphase p (q z) hp).2]
      rfl
    · intro j _ hj
      rw [h₂, indicator_of_notMem (show z ∉ C j from fun h => hj (huniq j h)), mul_zero]
    · simp

include hq in
private theorem fieldTrialPort_actions {l : ℕ} (e : Fin l ≃ Fin k) (out : Bool)
    (hT' : ∀ {E : Shell l → ℝ} (hm : Measurable E)
      (_he : ∀ (σ : Equiv.Perm (Fin l)) z, E (z ∘ σ) = E z) t v,
      ⇑(T (fieldSectorPhase x hm t v)) =ᵐ[μ] fun z =>
        cis (-(t / c.hbar) * E (q z ∘ e)) * T v z)
    (hzero : ∀ n, n ≠ l → ∀ e : FieldEnergy c n, ∀ v t, T (e.family x v t) = 0) :
    FieldAction out (fieldFamilies x) (fieldTrialPackets μ c hq) T ∧
      FieldAction out (fieldTrialPackets μ c hq) (fieldFamilies x) T.adjoint := by
  classical
  have h : l = k := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst l
  have hphase {E : Shell k → ℝ} (hm : Measurable E)
      (he : ∀ (σ : Equiv.Perm (Fin k)) z, E (z ∘ σ) = E z) (t : ℝ) (v : x.H.E) :
      ⇑(T (fieldSectorPhase x hm t v)) =ᵐ[μ] fun z =>
        cis (-(t / c.hbar) * E (q z)) * T v z := by
    simpa only [he e] using hT' hm he t v
  constructor
  · apply FieldAction.families
    intro n f v
    by_cases hn : n = k
    · subst n
      obtain ⟨a,ha,he⟩ := fieldTrialScalarInput x hq T @hphase f v
      apply fieldClose_base
      rw [show (fun t => T (f.family x v t)) =
          ∑ π, fun t => fieldPacketPhase μ c hq π t (a π) from funext fun t => by
        rw [Finset.sum_apply]
        exact he t]
      apply (fieldTrialPackets μ c hq).sum_mem
      intro π _
      by_cases hp : FieldMany π
      · exact fieldTrialPackets_mem μ c hq hp _
      · rw [ha π hp]
        change (fun t => fieldPacketPhase μ c hq π t 0) ∈ _
        rw [show (fun t => fieldPacketPhase μ c hq π t 0) = 0 from funext (fun _ => map_zero _)]
        exact (fieldTrialPackets μ c hq).zero_mem
    · rw [show (fun t => T (f.family x v t)) = 0 from funext (hzero n hn f v)]
      exact (fieldClose out (fieldTrialPackets μ c hq)).zero_mem
  · apply FieldAction.span
    rintro _ ⟨π,hp,a,rfl⟩
    exact fieldClose_base out (fieldPacketAdjoint x hq T @hphase hp a)

end ScalarPhase

section CartesianPort

abbrev TrialFieldSpectators (s d : ℕ) := ((Shell d × Spins d) × Shell s) × Spins s

def trialFieldSpectatorMomentum {s d : ℕ} (z : TrialFieldSpectators s d) : Shell (s+d) :=
  Fin.append z.1.2 z.1.1.1

theorem trialFieldSpectatorMomentum_measurable (s d : ℕ) :
    Measurable (trialFieldSpectatorMomentum (s := s) (d := d)) :=
  (fin_append_volume_preserving (V := Space3) s d).measurable.comp
    (measurable_fst.snd.prodMk measurable_fst.fst.fst)

private def trialFieldOrderedMomentum {s d j : ℕ} (z : TrialFieldSpectators s d × Shell j) :
    Shell (j+(s+d)) := Fin.append z.2 (trialFieldSpectatorMomentum z.1)

private theorem trialFieldOrderedMomentum_measurable (s d j : ℕ) :
    Measurable (trialFieldOrderedMomentum (s := s) (d := d) (j := j)) :=
  (fin_append_volume_preserving (V := Space3) j (s+d)).measurable.comp
    (measurable_snd.prodMk ((trialFieldSpectatorMomentum_measurable s d).comp measurable_fst))

private def trialFieldActualMomentum {s d j : ℕ} (z : TrialFieldSpectators s d × Shell j) :
    Shell (s+j+d) := Fin.append (Fin.append z.1.1.2 z.2) z.1.1.1.1

private def trialFieldReorder (j s d : ℕ) : Fin (s+j+d) ≃ Fin (j+(s+d)) :=
  finSumFinEquiv.symm.trans
    (((finAddFlip (m := s) (n := j)).sumCongr (Equiv.refl (Fin d))).trans finSumFinEquiv) |>.trans
      (finCongr (Nat.add_assoc j s d))

private theorem trialFieldActualMomentum_reorder {s d j : ℕ} (z : TrialFieldSpectators s d × Shell j) :
    trialFieldActualMomentum z =
      trialFieldOrderedMomentum z ∘ trialFieldReorder j s d := by
  funext i
  simp only [trialFieldActualMomentum, Function.comp_apply]
  cases i using Fin.addCases with
  | left i =>
    cases i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      rw [show trialFieldReorder j s d ((i.castAdd j).castAdd d) = (i.castAdd d).natAdd j by
        apply Fin.ext
        simp [trialFieldReorder]]
      simp [trialFieldOrderedMomentum, trialFieldSpectatorMomentum]
    | right i =>
      simp only [Fin.append_left, Fin.append_right]
      rw [show trialFieldReorder j s d ((i.natAdd s).castAdd d) = i.castAdd (s+d) by
        apply Fin.ext
        simp [trialFieldReorder]]
      simp [trialFieldOrderedMomentum]
  | right i =>
    simp only [Fin.append_right]
    rw [show trialFieldReorder j s d (i.natAdd (s+j)) = (i.natAdd s).natAdd j by
      apply Fin.ext
      simp [trialFieldReorder]
      omega]
    simp [trialFieldOrderedMomentum, trialFieldSpectatorMomentum]

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)

private theorem trialFieldAnnularPhase (p d : ℕ) (v u : x.H.E) (α : Shell (p+d) → ℂ)
    (h : x.F.wave (p+d) u =ᵐ[volume] fun q => α q • x.F.wave (p+d) v q) :
    ∀ᵐ z ∂(trialAnnularSpectators V d).prod (volume : Measure (Shell p)), ∀ i,
      trialAnnularCarrier hV p d (trialAnnularFockLabelledInput x.F hV p d u) z i =
        α (Fin.append z.2 z.1.1) *
          trialAnnularCarrier hV p d (trialAnnularFockLabelledInput x.F hV p d v) z i := by
  let A : Set ((Shell d × Spins d) × Shell p) := Prod.snd ⁻¹' trialLegSet V p
  have hA : MeasurableSet A := measurable_snd (trialLegSet_measurable hV p)
  let U := trialAnnularFockLabelledInput x.F hV p d u
  let F := trialAnnularFockLabelledInput x.F hV p d v
  have hlabel : ∀ᵐ z ∂trialAnnularMeasure V p d, ∀ i,
      U z i = α (Fin.append z.1 z.2) * F z i := by
    simp only [U, F, trialAnnularFockLabelledInput_apply]
    filter_upwards [trialAnnularInput_ae_all (V := V) x.F p d u,
      trialAnnularInput_ae_all (V := V) x.F p d v, ae_trialAnnularAppend hV p d h]
      with z hu hv hz i
    rw [hu, hv]
    change x.F.wave (p+d) u (Fin.append z.1 z.2) = _ at hz
    simp only [trialAnnularRestrict, hz, Pi.smul_apply, smul_eq_mul]
    ac_rfl
  have he := ((quasiMeasurePreserving_fst (ν := (count : Measure (Spins d)))).comp
      (spectatorChart_preserving V p d).quasiMeasurePreserving).ae hlabel
  have he' : ∀ᵐ z ∂((trialAnnularSpectators V d).prod (volume : Measure (Shell p))).restrict A,
      ∀ i : Spins p, U (z.2,z.1.1) (i,z.1.2) =
        α (Fin.append z.2 z.1.1) * F (z.2,z.1.1) (i,z.1.2) := by
    dsimp only [A]
    rw [annularSpectator_restrict V p d]
    filter_upwards [he] with z hz i
    exact hz (i,z.1.2)
  filter_upwards [trialAnnularCarrier_ae_eq hV p d U, trialAnnularCarrier_ae_eq hV p d F,
    (ae_restrict_iff' hA).mp he'] with z hu hv hz i
  rw [hu i, hv i]
  by_cases hzA : z ∈ A
  · rw [indicator_of_mem hzA, indicator_of_mem hzA]
    exact hz hzA i
  · rw [indicator_of_notMem hzA, indicator_of_notMem hzA, mul_zero]

local notation "τ[" s "," d "]" => trialChangedLegSpectators (trialAnnularSpectators V d) s
local notation "μ[" s "," d "," j "]" => Measure.prod τ[s,d] (volume : Measure (Shell j))

private def trialFieldSpinPort (s d j : ℕ) (i : Spins j) : x.H.E →L[ℂ] Lp ℂ 2 μ[s,d,j] :=
  (PiLp.proj 2 _ i).comp ((trialSpinComponentEquiv μ[s,d,j]).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((trialAnnularChangedLegMap s d hV j).comp (trialAnnularFockLabelledInput x.F hV (s+j) d)))

private theorem trialFieldPort_phase (s d j : ℕ) (i : Spins j) (v u : x.H.E) (α : Shell (s+j+d) → ℂ)
    (h : x.F.wave (s+j+d) u =ᵐ[volume] fun q => α q • x.F.wave (s+j+d) v q) :
    ⇑(trialFieldSpinPort x hV s d j i u) =ᵐ[μ[s,d,j]]
      fun z => α (trialFieldActualMomentum z) * trialFieldSpinPort x hV s d j i v z := by
  let τ := trialAnnularSpectators V d
  let f := fun w : x.H.E => trialAnnularCarrier hV (s+j) d (trialAnnularFockLabelledInput x.F hV (s+j) d w)
  let a := changedLegAppend (S := Shell d × Spins d) s j
  let b := changedLegChart (S := Shell d × Spins d) s j
  have ha := (changedLegAppend_preserving τ s j).quasiMeasurePreserving
  have hb := (changedLegChart_preserving τ s j).quasiMeasurePreserving
  have hfst := quasiMeasurePreserving_fst
    (μ := τ.prod ((volume : Measure (Shell s)).prod (volume : Measure (Shell j))))
    (ν := (count : Measure (Spins s)))
  have he := (ha.comp (hfst.comp hb)).ae (trialFieldAnnularPhase x hV (s+j) d v u α h)
  have hcomp (w : x.H.E) : ⇑(trialFieldSpinPort x hV s d j i w) =ᵐ[μ[s,d,j]]
      fun z => trialChangedLegCarrier τ s j (f w) z i :=
    trialSpinComponentEquiv_ae_eq _ _ _
  filter_upwards [trialChangedLegCarrier_ae_eq τ s j (f u),
    trialChangedLegCarrier_ae_eq τ s j (f v), hcomp u, hcomp v, he] with z hu hv hou hov hz
  rw [hou, hov, hu, hv]
  have heq := hz (Fin.append z.1.2 i)
  change f u (z.1.1.1, trialAnnularAppend s j (z.1.1.2,z.2)) (Fin.append z.1.2 i) =
    α (Fin.append (trialAnnularAppend s j (z.1.1.2,z.2)) z.1.1.1.1) *
      f v (z.1.1.1, trialAnnularAppend s j (z.1.1.2,z.2)) (Fin.append z.1.2 i) at heq
  simpa only [trialAnnularAppend_apply, trialFieldActualMomentum] using heq

theorem fieldTrialSpinPort_actions (s d j : ℕ) (i : Spins j) (out : Bool) :
    FieldAction out (fieldFamilies x)
        (fieldTrialPackets μ[s,d,j] c (trialFieldOrderedMomentum_measurable s d j))
        (trialFieldSpinPort x hV s d j i) ∧
      FieldAction out
        (fieldTrialPackets μ[s,d,j] c (trialFieldOrderedMomentum_measurable s d j))
        (fieldFamilies x) (trialFieldSpinPort x hV s d j i).adjoint := by
  apply fieldTrialPort_actions x _ _ (trialFieldReorder j s d) out
  · intro E hm he t v
    have h := trialFieldPort_phase x hV s d j i v (fieldSectorPhase x hm t v)
      (fun q => cis (-(t / c.hbar) * E q)) (fieldSectorPhase_wave x hm he t v).1
    simpa only [trialFieldActualMomentum_reorder] using h
  · intro n hn e v t
    have h := trialFieldPort_phase x hV s d j i (0 : x.H.E) (e.family x v t) (fun _ => 1)
      ((e.other x v t hn.symm).trans (by
        filter_upwards [Fields.wave_zero
          (⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩ : Boson.Sectors x.H) (s+j+d)] with z hz
        rw [hz, one_smul]))
    apply Lp.ext
    simpa only [map_zero, one_mul] using h

end CartesianPort

end QG.Scalar.Scattering
