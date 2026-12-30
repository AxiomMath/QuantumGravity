import QG.Scalar.Measurements.Stations.Writing.StationAppliedGain
import QG.Scalar.Measurements.Stations.Writing.StationWriterScale
import QG.Scalar.Measurements.Stations.Writing.StationWriterSwitched
import QG.Scalar.Measurements.Stations.Writing.StationWriterTaylor
import QG.Scalar.Measurements.Stations.Writing.StationCopyAxes

/-! The common ordinary writer at the prescribed duration and letter level. -/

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

/-- One simultaneous phase for the whole bare space and the applied
gain at the physical scale. The constants precede the final cap and
the angular comparison error. -/
theorem stationWriterOccupied (w : Field x)
    {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) :
    ∃ δ > (0:ℝ), ∀ {χ : Test} {b : ℝ} (P : Prior e χ b Barriers.modes),
    ∀ {ρ γ M₀ : ℝ}, 0 < b → 0 < ρ → 0 < γ → 1 ≤ M₀ →
    ∀ {n : ℕ}, 14 ≤ n → ∀ {m : ℝ}, 1 ≤ m →
    ∃ C₀ ≥ (1:ℝ), ∃ K ≥ (1:ℝ), ∃ R ≥ (1:ℝ),
    ∀ C ≥ C₀, ∀ {M : ℝ}, 0 < M → ∀ {η : ℕ → ℝ},
    (∀ N, 0 < η N) → rapid atTop (fun N : ℕ => (N:ℝ)) η →
    ∀ᶠ N : ℕ in atTop, ∀ {k : Scale N} (A : Slots P k),
    k.level = n → ρ*N ≤ (k.rows:ℝ) →
    (A.layout.rows:ℝ) ≤ γ*N → (k.cols:ℝ)*k.s ≤ γ*(N:ℝ)^2 →
    ∀ {L : ℝ} {C₅ : Encoder} {E : Code k C₅} {T : PilotPlan w P N L C}
      {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
      {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)
      (Z : StationAzimuthBasis Barriers.modes) {q : Finset ℕ}, (∀ i, Disjoint q (T.bands i).band) →
    ∀ {u : ℝ}, 0 < u → xNorm 6 (energyData c (P.z β.val)) ≤ δ →
    Nonempty (StationEquatorFamily (P.D β.val)) →
    let σ := (W β).σ
    σ = stationWriterWidth k b/2 → StationPulseBounds (W β).h σ M₀ →
    (W β).approximationError ≤ 1 →
    let g := fun j : AxisIndex k.Ports =>
      dilate L⁻¹ (A.layout.selected (fun p => ((W β).sources p j.2).axis) j.1)
    let ω := (N:ℝ)/b
    stationSynthesisBound g m →
    (∀ a : AxisIndex k.Ports → ℝ, let z := toEnergy c (∑ j, a j • g j)
      ∀ l : ℕ, l ≤ 3 → xNorm l z ≤ m*ω^l*Real.sqrt ω*Real.sqrt (∑ j, (a j)^2)) →
    (∀ i, B.drop i = stationBeforeMean ((W β).quadratic i) - stationAfterMean ((W β).quadratic i)) →
    (∀ i, |B.drop i| ≤ M₀*N*k.m/(k.s*b)) →
    (∀ i, ∀ s ∈ Icc (-σ) σ, StationBandFrame (Z.space q (stationAzimuthWindow N u i))
      N M (η N) (returnedGroup w S (P.z β.val) L (2*σ) (W β).T (groupAt k i none) s)) →
    ∀ V : ℝ → Unitary Y Y, StationSolution (fun t => ∑ i, B.writeDrive sh sectors basis hx i t) 0 V →
    let ε := (Real.sqrt (5*k.rows*k.cols:ℝ))⁻¹
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ v ∈ B.inputs,
      ‖V (3*σ) v - a • B.written v‖ ≤ k.s*(K*ε^3) ∧
      ‖B.writerDefect sh sectors basis hx V v‖ ≤ R*N*Real.sqrt k.m/b := by
  obtain ⟨δ,hδ,U,hU,hTaylor⟩ := stationWriterTaylor hΦ
  refine ⟨δ,hδ,?_⟩
  intro χ b P ρ γ M₀ hb hρ hγ hM₀ n hn m hm
  have h₁ : 1 ≤ Real.sqrt 2 * (U*m) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by norm_num))
      (one_le_mul_of_one_le_of_one_le hU hm)
  obtain ⟨L₀,hL₀,K,hK,hSwitch⟩ :=
    stationWriterSwitched P w hΦ sh sectors basis hx hb hγ hM₀ hn
      (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hU hm)) h₁
  obtain ⟨R,hR,hGain⟩ := stationAppliedGain hK (by norm_num : (0:ℝ) < 2) hρ hγ
  have hL := h₁.trans hL₀
  refine ⟨L₀+1,by linarith only [hL],K+1,by linarith only [hK],R,hR,?_⟩
  intro C hC M hM η hη hr
  obtain ⟨ξ,_,hξ,hSwitchN⟩ := hSwitch C hC hM hη hr
  filter_upwards [hSwitchN,hGain hξ,stationWriterScale hρ hγ hb hL hξ]
    with N hS hG hScale
  intro k A hLevel hRows hFull hCols L C₅ E T D W β Y B Z q hq u hu hβ hE σ hWidth hp hErr
    g ω hNorm hEnergy hGap hDrop hBands V hV ε
  have hUpper := (Nat.cast_le.mpr A.layout.larger.le).trans hFull
  have hScale' := hScale k hRows hUpper hCols
  rw [← hWidth] at hScale'
  obtain ⟨hTime,hε,hd,hSize,hAngle,hClose,hPrice⟩ := hScale'
  obtain ⟨hRapid,hCost⟩ := hPrice
  have hω : 0 ≤ ω := div_nonneg (Nat.cast_nonneg _) hb.le
  have hT := hTaylor β hβ hE (W β) B.scale hω (zero_le_one.trans hm) hErr hNorm hEnergy
  obtain ⟨copies⟩ := Z.copies T hq hu k.s basis
  obtain ⟨a,ha,hTrial⟩ := hS A hFull hCols B copies Sum.inl Sum.inl_injective
    hp hBands V hV hLevel hGap (fun i => hCost (zero_le_one.trans hM₀) (hDrop i))
    hω (inv_nonneg.mpr (Real.sqrt_nonneg _)) hε hd
    (hSize.trans_le (le_trans (by norm_num) h₁)) hAngle hClose hT
  refine ⟨a,ha,?_⟩
  intro v hv
  obtain ⟨hEnd,hWork⟩ := hTrial v hv
  refine ⟨hEnd.trans ?_, hG k hRows hUpper hCols hb hTime.ge hWork⟩
  exact (add_le_add le_rfl hRapid).trans_eq (by ring)

end QG.Scalar.Measurements.Stations
