import QG.Scalar.Measurements.Stations.Optics.StationLaunchGraph
import QG.Scalar.Measurements.Stations.Optics.SeedPrior
import QG.Scalar.Measurements.Stations.Readout.StationHeldMix

/-! Common launch bounds for the writer and every reader group. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Stations QG.Canonical.StationFlags QG.Canonical.StationSources
open QG.Canonical.BH.RegularFlow

set_option autoImplicit false

open QG.Scalar.Geometry.DifferenceProof (mapValid)

set_option maxHeartbeats 2400000

private theorem stationLaunchBounds_mono {c : Constants} {ε ε' : ℝ} {g f : Amp}
    (h : StationLaunchGraph c ε g f) (hε : ε ≤ ε') : StationLaunchGraph c ε' g f :=
  ⟨h.1, h.2.1.trans hε, h.2.2.1, h.2.2.2.trans hε⟩

theorem stationLaunchBounds {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ d > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {b : ℝ} {p : Param}
      (B : SeedBox e hχ b τ p), (∀ θ ∈ Metric.closedBall p B.r, xNorm 6 (energyData c (B.z θ)) < d) →
    ∀ {H : Harmonics} {Cinv : ℝ} (V : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true Cinv)
      (I : Band) (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    ∀ G > (0:ℝ), ∃ m ≥ (1:ℝ), ∀ {N : ℕ}, 1 ≤ (N:ℝ)/b → 0 < N →
    ∀ {k : Scale N} (A : Slots P k),
    (∀ θ, stationBoundedAxesOn N b G (fun i s => (P.right θ.val θ.property).f (A.rowSample θ i s))) →
    (∀ θ, stationBoundedAxesOn N b G (fun i s => (P.right θ.val θ.property).f (A.sample θ i s))) →
    ∀ η > (0:ℝ), ∃ ξ > (0:ℝ), ∀ (θ : P.box) (t : ℝ), t ∈ Set.Icc 0 (τ/2) →
    ∀ {L : ℝ}, 0 < L → ∀ (g : A.layout.Ports → Bool → Amp),
    (∀ i s, StationLaunchGraph c ξ (g i s) ((P.right θ.val θ.property).f (A.rowSample θ i s))) →
    let ω := (N:ℝ)/b
    let ax := fun i s => dilate L ((S [(P.z θ.val,t)]).direct (g i s))
    (∀ (raw : AxisIndex k.Ports → Amp),
      (∀ i, raw i = A.layout.selected (fun j => ax j i.2) i.1) →
      let u := fun j => dilate L⁻¹ (raw j)
      (∀ i, axisError b L η (raw i) (held S P θ L t (A.sample θ i.1 i.2))) ∧
      stationSynthesisBound u m ∧
        ∀ v : AxisIndex k.Ports → ℝ, let q := toEnergy c (∑ i, v i • u i)
          ∀ l : ℕ, l ≤ 3 → xNorm l q ≤ m*ω^l*Real.sqrt ω*Real.sqrt (∑ i, (v i)^2)) ∧
    ∀ i (raw : AxisIndex ↥(A.layout.group i) → Amp),
      (∀ j, raw j = ax j.1.val j.2) →
      let u := fun j => dilate L⁻¹ (raw j)
      (∀ j, axisError b L η (raw j) (held S P θ L t (A.rowSample θ j.1 j.2))) ∧
      stationSynthesisBound u m ∧
        ∀ v : AxisIndex ↥(A.layout.group i) → ℝ, let q := toEnergy c (∑ j, v j • u j)
          ∀ l : ℕ, l ≤ 3 → xNorm l q ≤ m*ω^l*Real.sqrt ω*Real.sqrt (∑ j, (v j)^2) := by
  classical
  obtain ⟨dRaw, hdRaw, hRaw⟩ := stationRawGraph hF hτ
  obtain ⟨dFlow, hdFlow, hFlow⟩ := stationLaunchGraph_transport hF hτ
  refine ⟨min dRaw dFlow, lt_min hdRaw hdFlow, ?_⟩
  intro χ hχ b p B hSmall H Cinv V I hI P G hG
  have hSmallRaw (θ : Param) (hθ : θ ∈ Metric.closedBall p B.r) :
      xNorm 6 (energyData c (B.z θ)) < dRaw := (hSmall θ hθ).trans_le (min_le_left _ _)
  have hSmallFlow (θ : Param) (hθ : θ ∈ Metric.closedBall p B.r) :
      xNorm 6 (energyData c (B.z θ)) < dFlow := (hSmall θ hθ).trans_le (min_le_right _ _)
  obtain ⟨m, hm, hSynthesis⟩ := hRaw B hSmallRaw G hG
  refine ⟨m, hm, ?_⟩
  intro N hω hN k A hReader hWriter η hη
  let K := 1 + (Fintype.card (AxisIndex k.Ports) : ℝ) + (Fintype.card (AxisIndex A.layout.Ports) : ℝ)
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨δ, hδ, hAxis⟩ := stationLaunchGraph_axis (c := c) B.spans.1 η hη
  let α := min δ (1/K)
  have hα : 0 < α := lt_min hδ (one_div_pos.mpr hK)
  have hBudget {ι : Type} [Fintype ι] (hCard : (Fintype.card ι : ℝ) ≤ K) :
      (Fintype.card ι : ℝ)*α ≤ 1 := by
    exact (mul_le_mul hCard (min_le_right δ (1/K)) hα.le hK.le).trans_eq
      (mul_div_cancel₀ 1 hK.ne')
  obtain ⟨β, hβ, hMix⟩ := stationLaunchGraph_mix (c := c) A.layout α hα
  obtain ⟨ξ, hξ, hTransport⟩ := hFlow B hSmallFlow (min α β) (lt_min hα hβ)
  refine ⟨ξ, hξ, ?_⟩
  intro θ t ht L hL g hg ω ax
  let T := S [(P.z θ.val,t)]
  let f (i : A.layout.Ports) (s : Bool) := (P.right θ.val θ.property).f (A.rowSample θ i s)
  let fWrite (i : k.Ports) (s : Bool) := (P.right θ.val θ.property).f (A.sample θ i s)
  let y (i : k.Ports) (s : Bool) := held S P θ L t (A.sample θ i s)
  let z (i : A.layout.Ports) (s : Bool) := held S P θ L t (A.rowSample θ i s)
  have hf (i : A.layout.Ports) (s : Bool) : Amplitude (f i s) :=
    ((P.right θ.val θ.property).norm _ (A.rowShape θ i s).1.1).1
  have hfWrite (i : k.Ports) (s : Bool) : Amplitude (fWrite i s) :=
    ((P.right θ.val θ.property).norm _ (A.shape θ i s).1.1).1
  have hUndo (v : Amp) : dilate L⁻¹ (dilate L v) = v := by
    simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) v
  have hAx (i : A.layout.Ports) (s : Bool) :
      StationLaunchGraph c (min α β) (dilate L⁻¹ (ax i s)) (dilate L⁻¹ (z i s)) := by
    change StationLaunchGraph c (min α β) (dilate L⁻¹ (dilate L (T.direct (g i s))))
      (dilate L⁻¹ (dilate L (T.direct (f i s))))
    rw [hUndo, hUndo]
    exact hTransport θ.val θ.property t ht (f i s) (g i s) (hf i s) (hg i s)
  have hz (i : A.layout.Ports) (s : Bool) : Amplitude (z i s) :=
    dilate_valid hL (mapValid T.continuous.1 (hf i s))
  have hy (i : k.Ports) (s : Bool) : Amplitude (y i s) :=
    dilate_valid hL (mapValid T.continuous.1 (hfWrite i s))
  have hLiftAxis {a u : Amp} (hu : Amplitude u)
      (h : StationLaunchGraph c α (dilate L⁻¹ a) (dilate L⁻¹ u)) : axisError b L η a u :=
    hAxis hL u a hu (stationLaunchBounds_mono h (min_le_left _ _))
  constructor
  · intro raw hEq u
    have hGraph (i : AxisIndex k.Ports) :
        StationLaunchGraph c α (u i) (dilate L⁻¹ (y i.1 i.2)) := by
      change StationLaunchGraph c α (dilate L⁻¹ (raw i)) (dilate L⁻¹ (y i.1 i.2))
      rw [hEq i]
      exact hMix hL (fun j => z j i.2) (fun j => ax j i.2)
        (fun j => ⟨hz j i.2, stationLaunchBounds_mono (hAx j i.2) (min_le_right _ _)⟩)
        i.1 (y i.1 i.2) (writer_held_selectedAxes (S := S) A θ hL t i.1 i.2)
    refine ⟨fun i => hLiftAxis (hy i.1 i.2) (hGraph i), ?_⟩
    have hWriterCard : (Fintype.card (AxisIndex k.Ports) : ℝ) ≤ K :=
      (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    refine hSynthesis hω hN θ.val θ.property t ht fWrite (hWriter θ)
      (id : k.Ports → k.Ports) Function.injective_id u hα.le (hBudget hWriterCard) ?_
    intro i
    have h := hGraph i
    change StationLaunchGraph c α (u i) (dilate L⁻¹ (dilate L (T.direct (fWrite i.1 i.2)))) at h
    rw [hUndo] at h
    exact h
  · intro i raw hEq u
    have hGraph (j : AxisIndex ↥(A.layout.group i)) :
        StationLaunchGraph c α (u j) (dilate L⁻¹ (z j.1.val j.2)) := by
      change StationLaunchGraph c α (dilate L⁻¹ (raw j)) (dilate L⁻¹ (z j.1.val j.2))
      rw [hEq j]
      exact stationLaunchBounds_mono (hAx j.1.val j.2) (min_le_left _ _)
    refine ⟨fun j => hLiftAxis (hz j.1.val j.2) (hGraph j), ?_⟩
    let embed (j : AxisIndex ↥(A.layout.group i)) : AxisIndex A.layout.Ports := (j.1.val,j.2)
    have hEmbed : Function.Injective embed := fun _ _ hj =>
      Prod.ext (Subtype.val_injective (congrArg Prod.fst hj))
        (congrArg (fun j : AxisIndex A.layout.Ports => j.2) hj)
    have hFullCard : (Fintype.card (AxisIndex A.layout.Ports) : ℝ) ≤ K := by
      exact le_add_of_nonneg_left (by positivity : 0 ≤ 1 + (Fintype.card (AxisIndex k.Ports) : ℝ))
    have hReaderCard : (Fintype.card (AxisIndex ↥(A.layout.group i)) : ℝ) ≤ K :=
      (Nat.cast_le.mpr (Fintype.card_le_of_injective embed hEmbed)).trans hFullCard
    refine hSynthesis hω hN θ.val θ.property t ht f (hReader θ)
      (Subtype.val : ↥(A.layout.group i) → A.layout.Ports) Subtype.val_injective u hα.le
      (hBudget hReaderCard) ?_
    intro j
    have h := hGraph j
    change StationLaunchGraph c α (u j) (dilate L⁻¹ (dilate L (T.direct (f j.1.val j.2)))) at h
    rw [hUndo] at h
    exact h

end QG.Scalar.Measurements.Stations
