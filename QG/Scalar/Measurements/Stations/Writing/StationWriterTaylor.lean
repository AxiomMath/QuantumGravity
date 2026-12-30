import QG.Scalar.Measurements.Stations.Pulses.StationCorrectedSynthesis
import QG.Scalar.Measurements.Stations.StationPriorGroupTaylor

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson QG.Canonical.Stations QG.Canonical.StationFlags Set
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.ScalarModel.Stations (groupAt)
open private stationColumn_sum from QG.Scalar.Measurements.Stations.Cells.StationColumnRegular

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 3072

private theorem stationWriter_sum_extend {α β R : Type} [Fintype α] [Fintype β] [AddCommMonoid R]
    (e : α ↪ β) (a : α → ℝ) (f : β → ℝ → R) (hzero : ∀ j, f j 0 = 0) :
    (∑ j, f j (Function.extend e a 0 j)) = ∑ i, f (e i) (a i) := by
  classical
  let I := (Finset.univ : Finset α).map e
  calc
    (∑ j, f j (Function.extend e a 0 j)) = ∑ j ∈ I, f j (Function.extend e a 0 j) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ I)
      intro j _ hj
      have hoff : ¬ ∃ i, e i = j := by
        rintro ⟨i, rfl⟩
        exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      rw [Function.extend_apply' _ _ _ hoff, Pi.zero_apply, hzero]
    _ = ∑ i, f (e i) (a i) := by
      rw [show I = Finset.univ.map e from rfl, Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ => by rw [e.injective.extend_apply]

/-- The corrected writer group inherits the Taylor estimate with the
same constant for every group of the installed frame. -/
theorem stationWriterTaylor {c : Constants} {x : Realized c} {F : EinsteinFlow c}
    {e : Canonical.Background x} {S : History → Tangent} (hF : QG.Scalar.Integration.PilotBounds F e S) :
    ∃ δ > 0, ∃ K ≥ (1:ℝ), ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H}
      (θ : P.box), xNorm 6 (energyData c (P.z θ.val)) ≤ δ →
    Nonempty (StationEquatorFamily (P.D θ.val)) →
    ∀ {w : Field x} {N : ℕ} {k : Scale N} {C₅ : Encoder} {L C : ℝ}
      {A : Slots P k} {E : Code k C₅} (W : Writer w S P A E θ L C)
      {ω m : ℝ}, 0 < L → 0 ≤ ω → 0 ≤ m → W.approximationError ≤ 1 →
      let g := fun j : AxisIndex k.Ports =>
        dilate L⁻¹ (A.layout.selected (fun p => (W.sources p j.2).axis) j.1)
      stationSynthesisBound g m →
      (∀ a : AxisIndex k.Ports → ℝ, let q := toEnergy c (∑ j, a j • g j)
        ∀ n : ℕ, n ≤ 3 → xNorm n q ≤ m*ω^n*Real.sqrt ω*Real.sqrt (∑ j, (a j)^2)) →
      ∀ i, StationPulseTaylor
        (returnedGroup w S (P.z θ.val) L (2*W.σ) W.T (groupAt k i none)) W.σ ω (K*m) := by
  classical
  obtain ⟨δ, hδ, K, hK, hTaylor⟩ := stationPrior_groupTaylor hF
  refine ⟨δ, hδ, K*2, by linarith only [hK], ?_⟩
  intro χ b H P θ hSmall hU w N k C₅ L C A E W ω m hL hω hm hε g hNorm hEnergy i
  have hσ : 0 < W.σ := W.length.2.2.1.1
  have hEnd : 3*W.σ < P.time := W.length.2.2.2
  have hInterior (s : ℝ) (hs : s ∈ Icc (-W.σ) W.σ) : 2*W.σ+s ∈ Ioo 0 P.time :=
    ⟨by linarith only [hs.1, hσ], by linarith only [hs.2, hEnd]⟩
  have hCenter : 2*W.σ ∈ Icc 0 P.time :=
    Ioo_subset_Icc_self (by simpa only [add_zero] using hInterior 0 ⟨by linarith, hσ.le⟩)
  have hRaw (j : AxisIndex k.Ports) : SmoothEnergy (toEnergy c (g j)) :=
    stationColumn_sum _ _ (fun p =>
      stationCompactAxis_regular hF θ hU hL hCenter (W.sources ((p,j.1.1.2),j.1.2) j.2))
  obtain ⟨hInstalledS, hInstalledNorm, _, hInstalledMoment⟩ :=
    stationCorrected_synthesisGraph c hL hm hω (installed := axis W.T) W.installed hε hRaw hNorm hEnergy
  let I := groupAt k i none
  let emb : AxisIndex ↥I ↪ AxisIndex k.Ports :=
    { toFun := fun j => (j.1.val,j.2)
      inj' := by
        intro j l he
        change (j.1.val,j.2) = (l.1.val,l.2) at he
        exact Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Prod.mk.inj he).2 }
  let u (j : AxisIndex k.Ports) := dilate L⁻¹ (axis W.T j)
  have hSum (a : AxisIndex ↥I → ℝ) :
      (∑ j, Function.extend emb a 0 j • u j) = ∑ j, a j • u (emb j) :=
    stationWriter_sum_extend emb a (fun j r => r • u j) (fun _ => zero_smul _ _)
  have hSquares (a : AxisIndex ↥I → ℝ) :
      (∑ j, (Function.extend emb a 0 j)^2) = ∑ j, (a j)^2 :=
    stationWriter_sum_extend emb a (fun _ r => r^2) (fun _ => by norm_num)
  have hGroupNorm : stationSynthesisBound (fun j : AxisIndex ↥I => u (emb j)) (2*m) := by
    intro a
    have hs := hInstalledNorm (Function.extend emb a 0)
    change normAmp (∑ j, Function.extend emb a 0 j • u j) ≤ _ at hs
    rwa [hSum a, hSquares a] at hs
  have hGroupMoment (a : AxisIndex ↥I → ℝ) (n : ℕ) (hn : n ≤ 2) :
      let q := toEnergy c (∑ j, a j • u (emb j))
      xNorm n q * xNorm (n+1) q ≤ (2*m*ω^(n+1))^2 * (∑ j, (a j)^2) := by
    have hs := hInstalledMoment (Function.extend emb a 0) n hn
    let v := toEnergy c (∑ j, Function.extend emb a 0 j • u j)
    change xNorm n v * xNorm (n+1) v ≤ _ at hs
    dsimp only [v] at hs
    rwa [hSum a, hSquares a] at hs
  have hNonneg : 0 ≤ 2*m := by positivity
  have hResult := hTaylor θ hSmall W.T I hL hσ hω hNonneg hInterior
    (fun j => hInstalledS (emb j)) hGroupNorm hGroupMoment
  simpa only [mul_assoc] using hResult

end QG.Scalar.Measurements.Stations
