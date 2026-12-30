import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePricedCubes

/-! The exact tagged-site carrier data required by the existing ordinary
Fock passive-split theorem. Cube labels remain part of every selected site. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness

structure OneDateFourierSite (ι : Type) where
  tag : ι × Fin 3
  position : Space3

def oneDateFourierWave {ι : Type} (side : ι → ℝ) (site : OneDateFourierSite ι) (k : Space3) : ℂ :=
  (side site.tag.1 ^ (-3/2 : ℝ) : ℝ) * Complex.exp (-Complex.I * (⟪k, site.position⟫_ℝ : ℝ))

theorem oneDateFourierWave_memLp {ι : Type} (C : TaggedCubes ι) (side : ι → ℝ)
    (site : OneDateFourierSite ι) (hfinite : volume (C.cube site.tag.1) < ∞) :
    MemLp (oneDateFourierWave side site) 2 ((volume : Measure Space3).restrict (C.cube site.tag.1)) := by
  let μ := (volume : Measure Space3).restrict (C.cube site.tag.1)
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hfinite⟩
  have hm : Measurable (oneDateFourierWave side site) := by
    unfold oneDateFourierWave
    fun_prop
  refine (memLp_const (μ := μ) (‖((side site.tag.1 ^ (-3/2 : ℝ) : ℝ) : ℂ)‖)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun k => ?_)
  unfold oneDateFourierWave
  rw [norm_mul, show -Complex.I * (⟪k, site.position⟫_ℝ : ℝ) =
    ((-⟪k, site.position⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem ordinaryExp_injective_ae {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (h : F.expVec f = F.expVec g) :
    f =ᵐ[volume] g := by
  have h₁ : exponentialSector f 1 =ᵐ[volume] exponentialSector g 1 := by
    have he := F.exponential f hf 1
    rw [h] at he
    exact he.symm.trans (F.exponential g hg 1)
  have hm := (volume_preserving_piUnique (fun _ : Fin 1 => Space3)).symm
  filter_upwards [hm.quasiMeasurePreserving.ae h₁] with k hk
  funext i
  have hi := congrFun hk (fun _ => i)
  simpa [exponentialSector, Fin.prod_univ_one, MeasurableEquiv.piUnique_symm_apply] using hi

private theorem wave_separates {x y : ℝ} (h : ∀ t : ℚ, wave t x = wave t y) : x = y := by
  have hc (x : ℝ) : Continuous (fun t => wave t x) := by unfold wave; fun_prop
  have ht : ∀ t : ℝ, wave t x = wave t y :=
    fun t => congrFun (Rat.denseRange_cast.equalizer (hc x) (hc y) (funext h)) t
  have hm : Measure.dirac x = Measure.dirac y := by
    apply waveDetermines _ _
    intro t
    rw [integral_dirac, integral_dirac]
    exact ht t
  by_contra hne
  have hs := congrArg (fun m : Measure ℝ => m {x}) hm
  simp [Measure.dirac_apply', Ne.symm hne] at hs

/-- A one-body phase eigenvalue for every phase pins the actual
Cartesian mode to the corresponding step level almost everywhere. -/
theorem oneDate_mode_support_of_phase {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {a : Space3 → ℝ} (ha : Measurable a) {f : Amp} (hf : Amplitude f) (e : ℝ)
    (h : ∀ t, (faceStepEnergy F ha).bounded (wave t) (F.expVec f) =
      F.expVec (wave t e • f)) :
    ∀ᵐ k ∂volume, a k ≠ e → f k = 0 := by
  have hall : ∀ᵐ k ∂volume, ∀ t : ℚ, faceStepPhase a t f k = (wave t e • f) k := by
    refine ae_all_iff.mpr fun t => ordinaryExp_injective_ae F
      (faceStepPhase_valid ha t hf) (amplitude_smul _ hf) ?_
    rw [← faceStepEnergy_exp F ha t hf]
    exact h t
  filter_upwards [hall] with k hk hne
  by_contra hz
  obtain ⟨j, hj⟩ : ∃ j, f k j ≠ 0 := by
    by_contra! hn
    exact hz (funext hn)
  apply hne
  apply wave_separates
  intro t
  apply mul_right_cancel₀ hj
  exact congrFun (hk t) j

section SitePhase

variable {ι : Type} (C : TaggedCubes ι) [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

def oneDateTaggedSiteExp (side : ι → ℝ) (site : OneDateFourierSite ι)
    (hfinite : volume (C.cube site.tag.1) < ∞) (z : ℂ) : C.fock.E :=
  TaggedFock.coherent C.momentumMeasure (C.modeWave_memLp
    (fun _ : Unit => site.tag) (fun _ => oneDateFourierWave side site)
    (fun _ => oneDateFourierWave_memLp C side site hfinite) (fun _ => z))

theorem oneDateTaggedSiteExp_phase (side : ι → ℝ) (site : OneDateFourierSite ι)
    (hfinite : volume (C.cube site.tag.1) < ∞) (q : ι → ℝ) (t : ℝ) (z : ℂ) :
    (C.cubeSpectrum q).bounded (wave t) (oneDateTaggedSiteExp C side site hfinite z) =
      oneDateTaggedSiteExp C side site hfinite (wave t (q site.tag.1) * z) :=
  C.modeWave_coherent_phase (fun _ : Unit => site.tag) (fun _ => oneDateFourierWave side site)
    (fun _ => oneDateFourierWave_memLp C side site hfinite) q t (fun _ => z)

end SitePhase

/-- The exact additional laws needed to use the ordinary passive
consumer. The tagged Fourier site and its membership in the actual
physical list are inputs to the law, as is the supplied target Fock chart. -/
structure OneDateTaggedSiteChart
    {G : OneDateOrdinaryGuard} (W : OneDateDyadWindow G)
    {ι α : Type} {C : TaggedCubes ι} (P : OneDateCubeFloor C W.price)
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) (u : α → Amp) (s : Finset α)
    (side : ι → ℝ) (Xplus : Set (OneDateFourierSite ι)) where
  carrier : Iso C.fock H
  sites : s → OneDateFourierSite ι
  sites_mem : ∀ i, sites i ∈ Xplus
  siteVolume : ∀ i, volume (C.cube (sites i).tag.1) < ∞
  readsSite : ∀ i (z : ℂ),
    carrier (oneDateTaggedSiteExp C side (sites i) (siteVolume i) z) = F.expVec (z • u i)
  priceSymbol : Space3 → ℝ
  exceptionSymbol : Space3 → ℝ
  measurablePrice : Measurable priceSymbol
  measurableException : Measurable exceptionSymbol
  nonnegativePrice : ∀ k, 0 ≤ priceSymbol k
  nonnegativeException : ∀ k, 0 ≤ exceptionSymbol k
  pricePhase : ∀ t v,
    (faceStepEnergy F measurablePrice).bounded (wave t) (carrier v) =
      carrier ((C.cubeSpectrum P.price).bounded (wave t) v)
  exceptionPhase : ∀ t v,
    (faceStepEnergy F measurableException).bounded (wave t) (carrier v) =
      carrier ((C.cubeSpectrum (P.exception W.cheapCutoff)).bounded (wave t) v)

namespace OneDateTaggedSiteChart

variable {G : OneDateOrdinaryGuard} {W : OneDateDyadWindow G}
  {ι α : Type} {C : TaggedCubes ι} {P : OneDateCubeFloor C W.price}
  [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {H : Hilbert} {hbar : ℝ} {F : Fock H hbar} {u : α → Amp} {s : Finset α}
  {side : ι → ℝ} {Xplus : Set (OneDateFourierSite ι)}
  (J : OneDateTaggedSiteChart W P F u s side Xplus)

theorem price_mode (i : s) (hi : Amplitude (u i)) :
    ∀ᵐ k ∂volume, J.priceSymbol k ≠ P.price (J.sites i).tag.1 → u i k = 0 := by
  apply oneDate_mode_support_of_phase F J.measurablePrice hi
  intro t
  have h := J.readsSite i 1
  rw [one_smul] at h
  rw [← h, J.pricePhase, oneDateTaggedSiteExp_phase, mul_one, J.readsSite]

theorem exception_mode (i : s) (hi : Amplitude (u i)) :
    ∀ᵐ k ∂volume, J.exceptionSymbol k ≠ P.exception W.cheapCutoff (J.sites i).tag.1 → u i k = 0 := by
  apply oneDate_mode_support_of_phase F J.measurableException hi
  intro t
  have h := J.readsSite i 1
  rw [one_smul] at h
  rw [← h, J.exceptionPhase, oneDateTaggedSiteExp_phase, mul_one, J.readsSite]

end OneDateTaggedSiteChart
end QG.Scalar.Laboratory
