import QG.Scalar.Measurements.Stations.Writing.StationWriterPrefixes
import QG.Scalar.Measurements.Stations.Writing.StationWriterEndpoint
import QG.Scalar.Measurements.Stations.Writing.StationAppliedWriterWork
import QG.Scalar.Measurements.Stations.Writing.StationAppliedWriterRapid

/-! The simultaneous writer and its applied work on the true initial column. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000

open Filter Set
open QG.ScalarModel.Stations (groupAt)
open MeasureTheory QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Canonical
open QG.Canonical.Stations QG.Canonical.StationFlags QG.Boson
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open scoped Classical InnerProductSpace Interval
variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

/-- A single tolerance for all layouts, pulses and installed bands. The
ordinary equation is the full sum at the common clock, with arbitrary
idle. The error applies before the mask is chosen. -/
theorem stationWriterSwitched (P : Prior e χ b H) (w : Field x)
    {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) {ρ M₀ : ℝ}
    (hb : 0 < b) (hρ : 0 < ρ) (hM₀ : 1 ≤ M₀)
    {n : ℕ} (hn : 14 ≤ n) {m : ℝ} (hm : 0 ≤ m) (h₁ : 1 ≤ Real.sqrt 2*m) :
    let M' := Real.sqrt 2*m
    ∃ L₀ ≥ M', ∃ K ≥ (1:ℝ), ∀ C : ℝ, L₀+1 ≤ C →
    ∀ {M : ℝ}, 0 < M → ∀ {η : ℕ → ℝ}, (∀ N, 0 < η N) → rapid atTop (fun N : ℕ => (N:ℝ)) η →
    ∃ ξ : ℕ → ℝ, (∀ N, 0 < ξ N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ξ ∧
    ∀ᶠ N : ℕ in atTop,
    ∀ {k : Scale N} (A : Slots P k),
    (A.layout.rows:ℝ) ≤ ρ*N → (k.cols:ℝ)*k.s ≤ ρ*(N:ℝ)^2 →
    ∀ {L : ℝ} {C₅ : Encoder} {E : Code k C₅} {T : PilotPlan w P N L C}
      {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
      {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)
      {ι : Type} {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)]
      (_copies : StationCopies x Z) (row : Fin k.s → ι), Function.Injective row →
    StationPulseBounds (W β).h (W β).σ M₀ →
    (∀ i, ∀ s ∈ Icc (-(W β).σ) (W β).σ, StationBandFrame (Z (row i)) N M (η N)
      (returnedGroup w S (P.z β.val) L (2*(W β).σ) (W β).T (groupAt k i none) s)) →
    ∀ V : ℝ → Unitary Y Y, StationSolution (fun t => ∑ i, B.writeDrive sh sectors basis hx i t) 0 V →
    k.level = n →
    let σ := (W β).σ
    let d := (5*k.rows*k.cols:ℝ)
    (∀ i, B.drop i = stationBeforeMean ((W β).quadratic i) - stationAfterMean ((W β).quadratic i)) →
    (∀ i, σ*|B.drop i| ≤ M₀) →
    ∀ {ω ε : ℝ}, 0 ≤ ω → 0 ≤ ε → ε ≤ 1 → 1 ≤ d*ε^2 →
    σ*ω*d ≤ M' → L₀*(ω*σ) ≤ 1 → 8*L₀^3*(L₀*(ω*σ)) ≤ 1/2 →
    (∀ i, StationPulseTaylor
      (returnedGroup w S (P.z β.val) L (2*σ) (W β).T (groupAt k i none)) σ ω m) →
    ∃ q : ℂ, ‖q‖ = 1 ∧ ∀ v ∈ B.inputs,
      ‖V (3*σ) v - q • B.written v‖ ≤ k.s*(K*ε^3) + ξ N ∧
      σ*‖B.writerDefect sh sectors basis hx V v‖ ≤
        Real.sqrt k.s * (K*ε) + k.s*(K*ε^2) + ξ N := by
  intro M'
  obtain ⟨L₁,hL₁,K₁,hK₁,hRows⟩ := stationAppliedWriterRows hn hm hM₀ h₁
  obtain ⟨L₂,hL₂,K₂,hK₂,hCut⟩ := stationWriterCentralCut hn hm h₁
  let L₀ := max L₁ L₂
  have hL : M' ≤ L₀ := hL₁.trans (le_max_left _ _)
  refine ⟨L₀,hL,K₁+2*K₂,by linarith only [hK₁,hK₂],?_⟩
  intro C hC M hM η hη hr
  have hC₀ : 0 < C := by linarith only [hC,hL,h₁]
  obtain ⟨R,hR,δ,ζ,hpos,hd,hz,hPre⟩ :=
    stationWriterPrefixes P w hΦ sh sectors basis hx hb hC₀ hρ hM hM₀ hη hr
  obtain ⟨ξ,hξ,hrξ,hEr⟩ := stationAppliedWriterRapid hM₀ hρ hR hpos hd hz
  refine ⟨ξ,hξ,hrξ,?_⟩
  filter_upwards [hPre,hEr] with N hPreN hErN
  intro k A hrows hcols L C₅ E T D W β Y B ι Z _ copies row hinj hp hf V hv
    hLevel σ d hGap hDrop ω ε hω hε hSmall hSize hScale hρ₀ hClose hTaylor
  have hs : (k.s:ℝ) ≤ ρ*(N:ℝ)^2 :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.mpr k.usable.2.2.2)).trans hcols
  obtain ⟨hFinal,hWork⟩ := hErN k.s hs
  obtain ⟨ha,hb',hc,hm',U,hu,hprefix⟩ := hPreN A hrows hcols B copies row hinj hp hf V hv
  have hσ : 0 < σ := (W β).length.2.2.1.1
  have h₀ : 0 ≤ M' := zero_le_one.trans h₁
  have hAux (l : ℝ) (h₁ : M' ≤ l) (h₂ : l ≤ L₀) :
      l+1 ≤ C ∧ l*(ω*σ) ≤ 1 ∧ 8*l^3*(l*(ω*σ)) ≤ 1/2 := by
    have hl := h₀.trans h₁
    have hL₀ := hl.trans h₂
    refine ⟨(add_le_add_left h₂ 1).trans hC,?_,?_⟩
    · exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans hρ₀
    · exact le_trans (by gcongr) hClose
  obtain ⟨hC₁,hρ₁,hClose₁⟩ := hAux L₁ hL₁ (le_max_left _ _)
  obtain ⟨hC₂,hρ₂,hClose₂⟩ := hAux L₂ hL₂ (le_max_right _ _)
  obtain ⟨hRows₁,hRows₂⟩ := hRows B hLevel sh sectors basis hx hΦ hGap hC₁ hω hε
    hSmall hSize hScale hρ₁ hClose₁ hTaylor hp hDrop U hu
  have hCut₀ := hCut B hLevel sh sectors basis hx hGap hC₂ hω hε hSmall hSize hScale hρ₂ hClose₂ hTaylor
  have hR₀ : 0 ≤ R*(N:ℝ)^16 := by positivity
  have hMove : 0 ≤ 4*ζ N*(2+R*(N:ℝ)^16) :=
    mul_nonneg (mul_nonneg (by norm_num) (hpos N).2.le) (add_nonneg zero_le_two hR₀)
  have ht : 3*σ ∈ Icc (0:ℝ) (3*σ) := ⟨by positivity,le_rfl⟩
  obtain ⟨q,hq,hEnd⟩ := B.writerEndpoint sh sectors basis hx copies row hinj U hu V
    hR₀ hMove ha hb' (hprefix _ ht).2 hc hRows₁ hCut₀
  refine ⟨q,hq,?_⟩
  intro v hv₀
  refine ⟨(hEnd v hv₀).trans ?_,?_⟩
  · linarith only [hFinal]
  · have hDefect := B.writerWork sh sectors basis hx hΦ copies row hinj U hu V hv
      hM₀ hR₀ hMove hp hDrop ha hb' hprefix hm' v hv₀ (hRows₂ copies row hinj v hv₀)
    refine hDefect.trans (add_le_add ?_ hWork)
    have : K₁ ≤ K₁+2*K₂ := by linarith only [hK₂]
    gcongr

end QG.Scalar.Measurements.Stations
