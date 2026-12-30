import QG.Scalar.Measurements.Stations.Recovery.StationBandFrames
import QG.Scalar.Measurements.Stations.Writing.StationMoveFrames
import QG.Scalar.Measurements.Stations.Writing.StationMoveLines
import QG.Scalar.Measurements.Stations.Writing.StationMoveBudget
import QG.Scalar.Measurements.Stations.Writing.StationMoveSplit

/-! A single rapid tolerance for changing all returned frames on the first number form. -/

noncomputable section

open Filter QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open Canonical.StationFlags Canonical.CompactModes

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c}

/-- Both directions act on the original field. The spectator may include
all equipment and any idle reference. -/
def StationLiftBound (x : Realized c) (U : Unitary x.H x.H) (δ : ℝ) : Prop :=
  ∀ {H Y : Hilbert} (J₀ : Split x.H H Y) (v : Y.E) {K : ℝ},
    StationSplitNumberBound x J₀ v K →
    let V := QG.Scalar.Integration.splitUnitary J₀ U (LinearIsometryEquiv.refl ℂ _)
    ‖V v - v‖ ≤ δ*K ∧ ‖V.symm v - v‖ ≤ δ*K

theorem stationMoveLift (x : Realized c) (U : Unitary x.H x.H)
    {ε : ℝ} (hε : 0 < ε) (hOne : ε ≤ 1)
    (hGraph : ∀ v G, numberGraph x v G → ‖U v - v‖ ≤ ε^3*G) :
    StationLiftBound x U (4*ε) := by
  intro H Y J₀ v K hv V
  have he : J₀.left.pull (unitaryOp U) = unitaryOp V := by
    apply onTotal (pairTotal J₀)
    rintro ⟨a,b⟩
    rw [J₀.first]
    exact (QG.Scalar.Integration.splitUnitary_pair J₀ U (LinearIsometryEquiv.refl ℂ _) a b).symm
  have h := stationMoveSplit x J₀ (unitaryOp U - 1) (show 0 ≤ 4*ε by positivity)
    (fun u _ hu => (stationMoveNumber x U hε hOne hGraph u hu).1) v hv
  rw [map_sub, J₀.left.total, he] at h
  exact ⟨h, (QG.Scalar.Evaporation.TerminalCompactControl.symm_sub_norm V v).le.trans h⟩

/-- Uniform before the choice of band, code, true mark, record or date.
The image is one genuine skew frame in the specified complex space. -/
theorem StationBandFrame.move (x : Realized c) {B : ℝ} (hB : 0 < B)
    {η : ℕ → ℝ} (hη : ∀ N, 0 < η N)
    (hr : rapid atTop (fun N : ℕ => (N:ℝ)) η) :
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧
      ∀ᶠ N : ℕ in atTop, ∀ {ι : Type} [Fintype ι] {V : Submodule ℂ RealFrameAmbient}
        {f : AxisIndex ι → Amp}, StationBandFrame V N B (η N) f →
      ∃ (g : AxisIndex ι → Amp) (U : Unitary x.H x.H),
        Shift (fun i => g (i,false)) (fun i => g (i,true)) ∧
        (∀ j, ampLp (g j) ∈ V ∧ normAmp (g j - f j) ≤ η N) ∧
        (∀ j (t : ℝ) v, U (x.F.D (t • f j) v) = x.F.D (t • g j) (U v)) ∧
        StationLiftBound x U (4*ε N) := by
  obtain ⟨ε,hε,he,hN⟩ := stationMoveBudget QG.Scalar.Laboratory.faceOneDate_metaplecticFactor_nonneg
    hB.le hB hη hr
  refine ⟨ε,hε,he,?_⟩
  filter_upwards [hN] with N h
  intro ι _ V f hF
  obtain ⟨hSize,hNorm,hShift,g,hg,hDiff⟩ := hF
  obtain ⟨hSmall,hLog,hCost⟩ := h.2 _ (Nat.cast_nonneg _) hSize
  obtain ⟨U,hU,hGraph⟩ := stationMoveFrames x _ _ _ _ hShift hg hB.le (hη N).le
    (fun i => ⟨hNorm _,hNorm _⟩) (fun i => ⟨(hDiff _).2,(hDiff _).2⟩) hSmall hLog
  refine ⟨g,U,hg,hDiff,stationMoveLines f g U hU,stationMoveLift x U (hε N) h.1 ?_⟩
  exact fun v G hv => (hGraph v G hv).1.trans (mul_le_mul_of_nonneg_right hCost hv.1)

/-- Change every matrix and every explicit derivative by the same
identification. Only the two incoming number forms are charged. -/
theorem StationLiftBound.onReturn {ι : Type} [Fintype ι]
    {w : Field x} {lab : Apparatus x} {T : OscFrame w ι} {I : Finset ι}
    {f g : ℝ → AxisIndex ↥I → Amp} {U : Unitary x.H x.H} {δ : ℝ}
    (hU : StationLiftBound x U δ) (R : Return lab T I f)
    (h : ∀ j (t : ℝ) v, U (x.F.D (t • f 0 j) v) = x.F.D (t • g 0 j) (U v)) :
    ∃ Q : Return lab T I g, ∀ (A : Op lab.H) (v : lab.H.E) {K M : ℝ},
      StationSplitNumberBound x lab.split v K →
      StationSplitNumberBound x lab.split (pullOp R.identify A v) M →
      ‖pullOp Q.identify A v - pullOp R.identify A v‖ ≤ δ * (‖A‖*K + M) := by
  obtain ⟨Q,hQ⟩ := stationMoveReturn (g := g) R U h
  refine ⟨Q,?_⟩
  intro A v K M hv hw
  let V := QG.Scalar.Integration.splitUnitary lab.split U (LinearIsometryEquiv.refl ℂ _)
  let Z := pullOp R.identify A
  have hZ (z : lab.H.E) : ‖Z z‖ ≤ ‖A‖ * ‖z‖ := by
    change ‖R.identify.symm (A (R.identify z))‖ ≤ _
    rw [R.identify.symm.norm_map]
    exact (A.le_opNorm _).trans_eq (by rw [R.identify.norm_map])
  rw [hQ]
  change ‖V (Z (V.symm v)) - Z v‖ ≤ _
  calc
    _ ≤ ‖V (Z (V.symm v)) - V (Z v)‖ + ‖V (Z v) - Z v‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖A‖ * (δ * K) + δ * M := by
      rw [← map_sub, V.norm_map, ← map_sub]
      exact add_le_add ((hZ _).trans (mul_le_mul_of_nonneg_left
        (hU lab.split _ hv).2 (norm_nonneg _))) (hU lab.split _ hw).1
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
