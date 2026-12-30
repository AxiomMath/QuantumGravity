import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthImage
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalReturn

/-! Orthogonal projection of equatorial columns after an equivariant real map. -/

noncomputable section

open Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)
open Canonical.Null Canonical.StationSources
open Geometry.DifferenceProof (mapValid mapSub normCongr)

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Harmonics} {q : Finset ℕ} {K η : ℝ}

/-- The representative of the complex projection is again an amplitude. -/
theorem StationAzimuthBasis.projected (A : StationAzimuthBasis H) (q : Finset ℕ)
    (D : Set ℝ) (v : RealFrameAmbient) :
    let w := (A.space q D).starProjection v
    Amplitude (frameRep w) ∧ ampLp (frameRep w) = w := by
  intro w
  have hw : w ∈ Geometry.amplitudeSpace :=
    A.space_screen q D (Submodule.starProjection_apply_mem _ _)
  have ha : Amplitude (frameRep w) := ⟨fun i =>
    (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i).comp_memLp w,hw⟩
  exact ⟨ha,frameRep_ext (frameRep_ampLp ha)⟩

theorem StationAzimuthBasis.distance (A : StationAzimuthBasis H) {D : Set ℝ}
    {f g : Amp} (hg : Amplitude g) (hd : Amplitude (f-g)) (hm : ampLp g ∈ A.space q D) :
    ‖ampLp f - (A.space q D).starProjection (ampLp f)‖ ≤ normAmp (f-g) := by
  have hf : Amplitude f := by simpa only [sub_add_cancel] using amplitude_add hd hg
  rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist, ← ampLp_norm hd,
    ampLp_sub hf hg, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hm

theorem StationRotationMap.difference {T : Amp → Amp} (hT : StationRotationMap T)
    (hK : 0 ≤ K) (hBound : ∀ a, Amplitude a → normAmp (T a) ≤ K * normAmp a)
    {f g : Amp} (hg : Amplitude g) (hd : Amplitude (f-g)) (he : normAmp (f-g) ≤ η) :
    Amplitude (T f - T g) ∧ normAmp (T f - T g) ≤ K * η := by
  have hf : Amplitude f := by simpa only [sub_add_cancel] using amplitude_add hd hg
  refine ⟨amplitude_sub (mapValid hT.1 hf) (mapValid hT.1 hg),?_⟩
  rw [← normCongr (mapSub hT.1 hf hg)]
  exact (hBound _ hd).trans (mul_le_mul_of_nonneg_left he hK)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b C : ℝ} {I : Band} {ι : Type} [Fintype ι] {D : ι → Set ℝ} {f : ι → Bool → Amp}

theorem stationAzimuthList.axis {z : Label} {E : Diamond e b z} {V : Inverse H E true C}
    {A : StationAzimuthBasis H} (h : stationAzimuthList V I A q D η f) (i : ι) (s : Bool) :
    ∃ (v : ModeIndex → ℝ) (g : ℝ → ℝ), A.retain (D i) v = v ∧
      (∀ m, m.type ≠ .odd ∨ m.degree ∉ q → v m = 0) ∧ ContDiff ℝ ∞ g ∧ tsupport g ⊆ I.range ∧
      energyDomain true E.B (stationColumnProfile v g) ∧
      Amplitude (V.f (stationColumnProfile v g)) ∧
      axisError b 1 η (f i s) (V.f (stationColumnProfile v g)) := by
  classical
  obtain ⟨v,g,hv,ho,hg,hY⟩ := h
  refine ⟨v i,g i s,hv i,ho i,(hg i s).1,(hg i s).2,?_⟩
  let a := fun (j : ι) (t : Bool) => if j = i ∧ t = s then (1:ℝ) else 0
  have he : (∑ j, ∑ t, a j t • f j t) = f i s := by simp [a,ite_smul,ite_and]
  have hq : (∑ j, ∑ t, (a j t)^2) = 1 := by simp [a,ite_and]
  have hF : (∑ j, ∑ t, a j t • stationColumnProfile (v j) (g j t)) =
      stationColumnProfile (v i) (g i s) := by simp [a,ite_smul,ite_and]
  simpa only [hF,hq,Real.sqrt_one,mul_one] using hY a (f i s) (he ▸ Filter.EventuallyEq.rfl)

variable {χ : Test} {hχ : Completion χ} {τ cap : ℝ} {p : Param}
  {B : SeedBox e hχ b τ p} {θ : Param}

/-- Neither the angular subspace nor the approximating column depends on the
map. The same estimate applies throughout the switch. -/
theorem StationProbeBox.project (R : StationProbeBox B cap) (hτ : 0 < τ)
    (hs : cap ≤ stationSphericalCap e hτ) (hθ : θ ∈ closedBall p B.r)
    {V : Inverse modes (B.D θ) true C} (hV : StationWaveReading V (stationProbeFace (B.D θ)))
    (hI : I.B ≤ (B.D θ).B) {A : StationAzimuthBasis modes}
    (h : stationAzimuthList V I A q D η f)
    {T : Amp → Amp} (hT : StationRotationMap T) (hK : 0 ≤ K)
    (hBound : ∀ a, Amplitude a → normAmp (T a) ≤ K * normAmp a) (i : ι) (s : Bool) :
    let u := ampLp (T (f i s))
    ‖u - (A.space q (D i)).starProjection u‖ ≤ K*η := by
  obtain ⟨v,g,hv,ho,hg,ht,_,ha,he⟩ := h.axis i s
  have hMem := R.azimuth_image hτ hs hθ V hV A hv ho hg
    (ht.trans (Ioo_subset_Ioo (sub_nonneg.mpr I.inside.2.le) hI)) hT
  obtain ⟨hd,hb⟩ := hT.difference hK hBound ha he.1 he.2.1
  exact (A.distance (mapValid hT.1 ha) hd hMem).trans hb

end QG.Scalar.Measurements.Stations
