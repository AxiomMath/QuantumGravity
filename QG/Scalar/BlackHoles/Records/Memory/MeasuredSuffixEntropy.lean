import QG.Scalar.BlackHoles.Records.OpticalTransport.GuardedTrainEntropy
import QG.Scalar.BlackHoles.Records.Memory.FinalCutReachedEntropy

/-! Subadditivity on the installed admission and literal suffix cuts. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch
open QG.Canonical.BH.Page (curve)

variable {P : Tape} {D : Marginals P}

private theorem installed_read_coordinates (K : CutRead P D) (S : P.Part)
    (T : Op (Register (CutString S))) :
    D.read S (isometry (K.layout S).symm.toLinearIsometry T) = (canonicalMarginals P).read S T := by
  apply op_ext_ket
  intro u v
  rw [K.action, read_entry]
  rfl

private theorem canonical_read_suffix {A B : P.Part} (h : A ⊆ B)
    (T : Op (Register (Digits P (B \ A)))) :
    (canonicalMarginals P).read (B \ A) T =
      (canonicalMarginals P).read B ((registerSplit (subCut h)).right.pull T) := by
  apply op_ext_ket
  intro u v
  let e := subCut h
  let J := registerSplit e
  have hentry (a b : Digits P B) :
      ⟪ket a, J.right.pull T (ket b)⟫_ℂ =
        if (e a).1 = (e b).1 then ⟪ket (e a).2, T (ket (e b).2)⟫_ℂ else 0 := by
    rw [← registerSplit_ket e a, ← registerSplit_ket e b, J.second, J.inner, ket_inner,
      ite_mul, one_mul, zero_mul]
    split_ifs <;> rfl
  rw [read_entry, read_entry]
  change _ = if identical P Bᶜ u v then
      ⟪ket (restrictTo P B u), J.right.pull T (ket (restrictTo P B v))⟫_ℂ else 0
  rw [hentry]
  change (if identical P (B \ A)ᶜ u v then
      ⟪ket (restrictTo P (B \ A) u), T (ket (restrictTo P (B \ A) v))⟫_ℂ else 0) =
    if identical P Bᶜ u v then
      if restrictTo P A u = restrictTo P A v then
        ⟪ket (restrictTo P (B \ A) u), T (ket (restrictTo P (B \ A) v))⟫_ℂ else 0
    else 0
  have hparts : identical P (B \ A)ᶜ u v ↔ identical P Bᶜ u v ∧ identical P A u v := by
    constructor
    · intro hcomp
      refine ⟨fun j hj => hcomp j (Finset.mem_compl.mpr ?_),
        fun j hj => hcomp j (Finset.mem_compl.mpr ?_)⟩
      · exact fun hs => (Finset.mem_compl.mp hj) (Finset.mem_sdiff.mp hs).1
      · exact fun hs => (Finset.mem_sdiff.mp hs).2 hj
    · rintro ⟨hout, hin⟩ j hj
      by_cases hb : j ∈ B
      · apply hin
        by_contra hn
        exact (Finset.mem_compl.mp hj) (Finset.mem_sdiff.mpr ⟨hb, hn⟩)
      · exact hout j (Finset.mem_compl.mpr hb)
  simp only [hparts, restrictTo_eq_iff]
  split_ifs <;> simp_all

/-- On the installed digit layouts, the right marginal of the split of a
larger cut is the actual readout on its literal difference from the prefix. -/
theorem installed_read_suffix (K : CutRead P D) {A B : P.Part} (h : A ⊆ B)
    (T : Op (Register (CutString (B \ A)))) :
    D.read (B \ A) (isometry (K.layout (B \ A)).symm.toLinearIsometry T) =
      D.read B (isometry (K.layout B).symm.toLinearIsometry
        ((registerSplit (subCut h)).right.pull T)) := by
  rw [installed_read_coordinates K, installed_read_coordinates K, canonical_read_suffix h]

/-- Subadditivity on one physical record and its installed digit layouts.
The suffix is the literal difference of the two finite parts. -/
theorem installedSize_subadditive (K : CutRead P D) {A B : P.Part} (h : A ⊆ B)
    (ν : State P.H) {whole suffix : ℝ}
    (hwhole : D.size ν B whole) (hsuffix : D.size ν (B \ A) suffix) :
    ∃ pre, D.size ν A pre ∧ whole ≤ pre + suffix := by
  obtain ⟨β, hβ, hwhole⟩ := hwhole
  obtain ⟨γ, hγ, hsuffix⟩ := hsuffix
  obtain ⟨α, hα₀⟩ := channelState (D.split A).left ν
  have hα : Reduced (D.read A) ν α := fun T => (hα₀ T).symm
  let L (S : P.Part) := inclusionChannel (K.layout S).symm.toLinearIsometry
  obtain ⟨a, ha₀⟩ := channelState (L A) α
  obtain ⟨b, hb₀⟩ := channelState (L B) β
  obtain ⟨c, hc₀⟩ := channelState (L (B \ A)) γ
  have ha : Reduced (isometry (K.layout A).symm.toLinearIsometry) α a :=
    fun T => by simpa only [L, inclusion_pull] using (ha₀ T).symm
  have hb : Reduced (isometry (K.layout B).symm.toLinearIsometry) β b :=
    fun T => by simpa only [L, inclusion_pull] using (hb₀ T).symm
  have hc : Reduced (isometry (K.layout (B \ A)).symm.toLinearIsometry) γ c :=
    fun T => by simpa only [L, inclusion_pull] using (hc₀ T).symm
  let J := registerSplit (subCut h)
  have haJ : Reduced J.left.pull b a := by
    intro T
    rw [ha, hα, hb, hβ, installed_read_coordinates K, installed_read_coordinates K]
    exact congrArg ν.read (read_restriction h T)
  have hcJ : Reduced J.right.pull b c := by
    intro T
    rw [hc, hγ, hb, hβ]
    exact congrArg ν.read (installed_read_suffix K h T)
  exact ⟨entropy a, ⟨α, hα, (EntropyRead_isometry _ ha _).mp (finiteEntropy a)⟩,
    entropy_subadditive J haJ hcJ (finiteEntropy a)
      ((EntropyRead_isometry _ hc _).mpr hsuffix)
      ((EntropyRead_isometry _ hb _).mpr hwhole)⟩

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- An admission lower reading and an upper reading on the unreceived
old suffix imply a lower reading at every pre-admission prefix on the
same record. An existing upper comparison makes it a two-sided bound. -/
theorem centralEarlyEntropyProfile_of_admission_suffix (V : Run Q r) (ρ : State Letters)
    {admissionError suffixError tol : ℝ} (hR : 0 < R)
    (hbudget : admissionError + suffixError ≤ tol)
    (hupper : CentralEarlyEntropyUpper V ρ tol)
    (hadm : ∀ (ν : State Q.tape.H), Reduced V.read.record.pull ρ ν →
      ∃ H, V.read.d.size ν (Q.tape.through 120) H ∧
        curve B.pair F i 120 - admissionError ≤ H / R ^ 2)
    (hsuffix : ∀ (ν : State Q.tape.H), Reduced V.read.record.pull ρ ν →
      ∀ y ∈ Ico 0 120, y ≤ V.read.last →
        ∃ T, V.read.d.size ν (Q.tape.through 120 \ Q.tape.through y) T ∧
          T / R ^ 2 ≤ curve B.pair F i 120 - curve B.pair F i y + suffixError) :
    CentralEarlyEntropyProfile V ρ tol := by
  intro ν hν y hy hlast
  obtain ⟨H, hH, hlow⟩ := hadm ν hν
  obtain ⟨T, hT, hTup⟩ := hsuffix ν hν y hy hlast
  obtain ⟨S, hS, hsum⟩ := installedSize_subadditive V.occupiedRead.coords (nested Q.tape hy.2.le)
    ν hH hT
  obtain ⟨P, hP, hup⟩ := hupper ν hν y hy hlast
  rw [measuredSize_unique V.read.d hP hS] at hup
  have hscaled := div_le_div_of_nonneg_right hsum (sq_pos_of_pos hR).le
  rw [add_div] at hscaled
  exact ⟨S, hS, abs_le.mpr ⟨by linarith only [hlow, hTup, hscaled, hbudget],
      by linarith only [hup]⟩⟩

end QG.Scalar.Records
