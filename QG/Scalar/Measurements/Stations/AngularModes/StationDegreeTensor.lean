import QG.Scalar.Measurements.Stations.AngularModes.StationDegreeList
import QG.Scalar.Measurements.Stations.Writing.StationWriterAngular
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore
import QG.ScalarModel.BlackHoles.Cover

/-! From single-mode spherical covariance on smooth odd data to the
literal finite tensor sums in StationSources.angularTail. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open QG.Canonical.StationPlacement QG.Canonical.StationSources
open scoped ContDiff Classical

namespace QG.Scalar.Measurements.Stations

open private bandApproximation from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularGram
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b C η : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z} {H : Harmonics}
  {I : Band} {V : Canonical.Null.Inverse H D true C}

private abbrev StationBandIndex (A : Annulus) := (l : ↥A.band) × Fin (2*l.val+1)

private def stationBandMode (A : Annulus) (q : StationBandIndex A) : ModeIndex :=
  ⟨.odd,q.1.val,q.2,fun _ => A.degrees.1.trans (Finset.mem_Icc.mp q.1.property).1⟩

private theorem stationBandMode_injective (A : Annulus) :
    Function.Injective (stationBandMode A) := by
  rintro ⟨⟨l,hl⟩,i⟩ ⟨⟨k,hk⟩,j⟩ h
  simp only [stationBandMode,ModeIndex.mk.injEq] at h
  obtain ⟨_,rfl,hij⟩ := h
  cases eq_of_heq hij
  rfl

/-- A single odd harmonic has a radial coefficient in momentum coordinates. This condition
on the physical inverse concerns smooth affine data. -/
def stationOddSpherical (V : Canonical.Null.Inverse H D true C) (I : Band) : Prop :=
  ∀ j : ModeIndex, j.type = .odd → ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ I.range →
    energyDomain true D.B (fun m => if m = j then g else 0) →
    ∃ r : ℝ → ℂ, V.f (fun m => if m = j then g else 0) =ᵐ[volume] fun p i =>
      r ‖p‖ * (BH.angularFiber H j (direction p) i : ℂ)

private theorem stationModeEnergy {F : Profile} (hB : 0 < D.B)
    (h : energyDomain true D.B F) (j : ModeIndex) :
    energyDomain true D.B (fun m => if m = j then F j else 0) := by
  apply faceEnergyDomain_of_finite hB
  · intro m
    by_cases hm : m = j
    · rw [ite_eq_left hm]
      exact h.1.1 j
    · rw [ite_eq_right hm]
      exact ⟨measurable_const,fun _ _ => rfl⟩
  · intro m
    by_cases hm : m = j
    · rw [ite_eq_left hm]
      exact h.2.1 j
    · rw [ite_eq_right hm]
      simpa only [sub_self] using (h.2.1 j).sub (h.2.1 j)
  · apply lt_of_le_of_lt _ h.2.2
    unfold energyForm
    apply ENNReal.tsum_le_tsum
    intro m
    by_cases hm : m = j <;> simp [hm]

theorem stationOddSpherical.synthesize (h : stationOddSpherical V I)
    (A : Annulus) {F : Profile} (hd : energyDomain true D.B F)
    (hs : ∀ m, ContDiff ℝ ∞ (F m) ∧ tsupport (F m) ⊆ I.range)
    (ho : ∀ m, m.type ≠ .odd ∨ m.degree ∉ A.band → F m = 0) :
    angularTail H 0 A (V.f F) := by
  let J := stationBandMode A
  let Y (q : StationBandIndex A) : Profile := fun m => if m = J q then F (J q) else 0
  have hF : (∑ q, Y q) = F := by
    funext m
    rw [Finset.sum_apply]
    by_cases hm : m.type = .odd ∧ m.degree ∈ A.band
    · let q : StationBandIndex A := ⟨⟨m.degree,hm.2⟩,m.component⟩
      have hq : J q = m := by
        obtain ⟨s,l,i,hl⟩ := m
        have he : s = .odd := hm.1
        subst s
        rfl
      rw [Finset.sum_eq_single q]
      · simp [Y,hq]
      · intro t _ ht
        exact ite_eq_right fun he => ht (stationBandMode_injective A (he.symm.trans hq.symm))
      · simp
    · have h₀ : F m = 0 := ho m (not_and_or.mp hm)
      rw [h₀]
      exact Finset.sum_eq_zero fun q _ => ite_eq_right fun he : m = J q =>
        hm (he.symm ▸ (show (J q).type = .odd ∧ (J q).degree ∈ A.band from ⟨rfl,q.1.property⟩))
  have hB : 0 < D.B := D.regular.2.2.2.2.2.2.1
  have hY (q) : energyDomain true D.B (Y q) := stationModeEnergy hB hd (J q)
  choose r hr using fun q => h (J q) rfl (F (J q)) (hs _).1 (hs _).2 (hY q)
  let coeff (l : ℕ) (i : Fin (2*l+1)) : ℝ → ℂ :=
    if hl : l ∈ A.band then r ⟨⟨l,hl⟩,i⟩ else 0
  have hSum : V.f F =ᵐ[volume] ∑ q, V.f (Y q) := by
    have hh := (stationAxes_sum V (fun q _ => Y q) (fun q _ => (hY q).1)
      (fun _ s => if s then 0 else 1)).2
    simpa only [Fintype.sum_bool,reduceCtorEq,ite_true,ite_false,zero_smul,one_smul,
      zero_add,hF] using hh
  have he : V.f F =ᵐ[volume] bandApproximation H A coeff := by
    filter_upwards [hSum,ae_all_iff.mpr hr] with p hp hrp
    rw [hp]
    funext i
    rw [Finset.sum_apply,Finset.sum_apply]
    simp_rw [show ∀ q, V.f (Y q) p = _ from hrp]
    rw [Fintype.sum_sigma]
    cases i with
    | inl ij =>
      change _ = ∑ l ∈ A.band.attach, ∑ i : Fin (2*l.val+1), coeff l.val i ‖p‖ *
        (tensorHarmonic H (J ⟨l,i⟩) (direction p) ij.1 ij.2 : ℂ)
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
        simp [BH.angularFiber,J,stationBandMode,coeff,l.property]
    | inr _ => simp [BH.angularFiber,J,stationBandMode,bandApproximation]
  have h0 : V.f F - bandApproximation H A coeff =ᵐ[volume] (0:Amp) := by
    simpa only [sub_self] using he.sub (EventuallyEq.rfl (f := bandApproximation H A coeff))
  refine ⟨coeff,amplitude_of_ae_eq (V.norm F hd.1).1 he,amplitude_of_ae_eq zero_amplitude h0.symm,?_⟩
  change normAmp (V.f F - bandApproximation H A coeff) ≤ 0
  rw [normAmp_ae_eq h0,← ampLp_norm zero_amplitude,ampLp_zero,norm_zero]

theorem stationDegreeList.angular {A : Annulus} {ι : Type} [Fintype ι] {f : ι → Bool → Amp}
    (h : stationDegreeList V I A.band η f) (hs : stationOddSpherical V I)
    (hf : ∀ i s, Amplitude (f i s)) (i : ι) (s : Bool) :
    angularTail H η A (f i s) := by
  obtain ⟨F,hd,hsm,ho,hamp,he⟩ := h.axis i s
  exact stationAngularTail_change (hs.synthesize A hd hsm ho) (hf i s) hamp he.2.1
    (zero_add η).le

end QG.Scalar.Measurements.Stations
