import QG.Scalar.Measurements.Stations.Recovery.StationBandCount
import QG.Scalar.Measurements.Stations.Recovery.StationBandData
import QG.Scalar.Measurements.Stations.Recovery.StationBandProjected
import QG.Scalar.Measurements.Stations.Recovery.StationBandSpaces
import QG.Scalar.Measurements.Stations.Recovery.StationBandUniform

/-! Skew frames in the joint orthogonal bands at every actual switch date. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)
open Canonical Canonical.Null Canonical.Stations Canonical.StationFlags Canonical.StationSources
open ScalarModel.Stations (groupAt Record)
open QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096

/-- The size and cardinality estimates are for the incoming frame. The
second shift is a physical list in the prescribed complex subspace. -/
def StationBandFrame {ι : Type} [Fintype ι] (V : Submodule ℂ RealFrameAmbient)
    (N : ℕ) (B ε : ℝ) (f : AxisIndex ι → Amp) : Prop :=
  (Fintype.card ι:ℝ) ≤ B*(N:ℝ)^3 ∧ (∀ j, normAmp (f j) ≤ B) ∧
  Shift (fun j => f (j,false)) (fun j => f (j,true)) ∧
  ∃ g : AxisIndex ι → Amp, Shift (fun j => g (j,false)) (fun j => g (j,true)) ∧
    ∀ j, ampLp (g j) ∈ V ∧ normAmp (g j - f j) ≤ ε

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {S : History → Tangent} {χ : Test} {hχ : Completion χ} {p : Param}
  {b τ C₀ C K ρ d G cap : ℝ} {B : SeedBox e hχ b τ p}

/-- The same error and size work before the scale, code, mark, dilation,
mask and pilot records. The reader includes the unused rows. The two
dates in a data return are the prediction date and the actual switch date. -/
theorem StationProbeBox.returnedFrames (R : StationProbeBox B cap)
    (hτ : 0 < τ) (hs : cap ≤ stationSphericalCap e hτ)
    (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C₀)
    (hV : ∀ θ hθ, StationWaveReading (V θ hθ) (stationProbeFace (B.D θ)))
    (I : Band) (hI : I.B ≤ 7*b/8)
    (hK : 1 ≤ K) (hρ : 0 < ρ) (hd : 0 < d) (hC : 0 < C) (hG : 0 ≤ G)
    (costs : PilotGrazingInstalledCosts) {η ζ : ℕ → ℝ}
    (hη : ∀ N, 0 < η N) (hζ : ∀ N, 0 < ζ N)
    (hr : rapid atTop (fun N : ℕ => (N:ℝ)) η)
    (ht : rapid atTop (fun N : ℕ => (N:ℝ)) ζ) :
    let P := B.prior hτ V I hI
    StationAngularTransport S P K →
    ∃ H > (0:ℝ), ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧
      ∀ᶠ N : ℕ in atTop, ∀ (k : Scale N), (k.rows:ℝ) ≤ ρ*N →
        (k.cols:ℝ)*k.s ≤ d*(N:ℝ)^2 →
        ∀ (A : Slots P k) (Z : StationAzimuthBasis modes) (a : ℝ), 0 < a →
        ∀ q : Finset ℕ, (∀ θ : P.box,
          let J := P.right θ.val θ.property
          let y := fun i s => J.f (A.rowSample θ i s)
          let z := fun i s => J.f (A.sample θ i s)
          stationBoundedAxesOn N b G y ∧ ScalarModel.Stations.boundedAxes k b G z ∧
          stationAzimuthList J P.layer Z q (fun i => stationAzimuthWindow N a i.2.1) (η N) y ∧
          stationAzimuthList J P.layer Z q (fun i => stationAzimuthWindow N a i.2.1) (η N) z) →
        ∀ L : ℝ, 0 < L →
        let Y := fun i : Fin k.s => Z.space q (stationAzimuthWindow N a i)
        (∀ {C₅ : Encoder} {E : Code k C₅} {θ : P.box} (W : Writer w S P A E θ L C),
          W.approximationError ≤ η N → ∀ (i : Fin k.s) (β : P.box), ∀ s ∈ Icc (-W.σ) W.σ,
            StationBandFrame (Y i) N H (ε N)
              (returnedGroup w S (P.z β.val) L (2*W.σ) W.T (groupAt k i none) s)) ∧
        ∀ T : PilotPlan w P N L C, (∀ i, Disjoint q (T.bands i).band) →
          let X := fun i => Z.space (T.bands i).band univ
          let U := Sum.elim Y X
          (Pairwise fun i j => U i ⟂ U j) ∧
          (∀ D : Reader w S A T, D.approximationError ≤ η N →
            ∀ r ∈ T.records, ∀ (i : StationRows.Group k A.layout.rows) (β : P.box),
            ∀ s ∈ Icc (-D.σ) D.σ, StationBandFrame (Y i.1) N H (ε N)
              (returnedGroup w S (P.z β.val) L (D.date r i) (D.frame r i) (A.layout.group i) s)) ∧
          (T.localizationError ≤ ζ N → ∀ (i : Fin 6) (r : Record) (β : P.box),
            returnedBand S T i r β →
            let v := fun t => ampLp (returnedAxis S P (T.arms i r) β.val t)
            (∀ f y p, T.sites i r = .rim f y p → ∀ t ∈ tsupport (T.arms i r).h,
              ‖v t - (X i).starProjection (v t)‖ ≤ ζ N) ∧
            ∀ y p u date E, T.sites i r = .grazing y p u date E →
              ∀ side t, t ∈ bumpDates u (date side) →
              ‖v t - (X i).starProjection (v t)‖ ≤ ζ N ∧
              (GrazingTensorHigh (E side) (T.K i) costs.high →
                GrazingTensorInfrared (E side) (T.K i) costs.infrared →
                StationBandFrame (X i) N H (ε N)
                  (pilotBandAxes (S [(P.z β.val,t)]) (E side) (T.K i)))) := by
  intro P hT
  obtain ⟨M,hM,hPilot⟩ := hT.pilotFrames (w := w) costs
  obtain ⟨B₀,hB₀,hCount⟩ := stationBandCount ρ d C hρ hd hC
  obtain ⟨ε,hε,he,hBudget⟩ := stationBandUniform hK hG hM hB₀ hη hζ hr ht
  let H := max B₀ (K + K*K*G + K*M)
  have hBH : B₀ ≤ H := le_max_left _ _
  refine ⟨H,hB₀.trans_le hBH,ε,hε,he,?_⟩
  have hK₀ := zero_lt_one.trans_le hK
  have hk (θ : P.box) (t : ℝ) (ht : t ∈ Icc 0 P.time) := (hT θ t ht).1
  obtain ⟨D,_,hDecay⟩ := hr 1 zero_lt_one
  have hLarge : ∀ᶠ N : ℕ in atTop, D ≤ (N:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hBudget,hDecay,hLarge,eventually_gt_atTop 0] with N hCorr hN hD hn
  have hη₁ : η N ≤ 1 := by
    rw [abs_of_pos (hη N),Real.rpow_neg_one,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))] at hN
    exact hN.trans (by rw [← div_eq_mul_inv]; exact (div_le_one (by positivity)).mpr hD)
  let J := K*η N + K*K*G + K*M
  let δ := K*η N + K*K*η N + ζ N
  have hJ : J ≤ H := by
    apply le_trans _ (le_max_right _ _)
    exact add_le_add (add_le_add (mul_le_of_le_one_right hK₀.le hη₁) le_rfl) le_rfl
  have hJ₀ : 0 ≤ J := by dsimp only [J]; positivity [hη N]
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity [hη N,hζ N]
  obtain ⟨hData,hEnd⟩ := hCount hn
  intro k hRows hCols A Z a ha q hLists L hL Y
  obtain ⟨hW,hR⟩ := hData k hRows hCols
  have correct {ι : Type} [Fintype ι] (l : Finset ℕ) (D : Set ℝ) (f : AxisIndex ι → Amp)
      (hCard : (Fintype.card (AxisIndex ι):ℝ) ≤ B₀*(N:ℝ)^3)
      (hShift : Shift (fun j => f (j,false)) (fun j => f (j,true)))
      (hSize : ∀ j, normAmp (f j) ≤ J)
      (hTail : ∀ j, ‖ampLp (f j) - (Z.space l D).starProjection (ampLp (f j))‖ ≤ δ) :
      StationBandFrame (Z.space l D) N H (ε N) f := by
    refine ⟨?_,fun j => (hSize j).trans hJ,hShift,
      Z.correct l D f hJ₀ hδ (hε N) hShift hSize hTail (hCorr ι hCard)⟩
    apply le_trans _ (hCard.trans (mul_le_mul_of_nonneg_right hBH (by positivity)))
    simp only [AxisIndex,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by norm_num)
  have size {e : ℝ} (h : e ≤ η N) : K*e + K*K*G ≤ J :=
    (add_le_add (mul_le_mul_of_nonneg_left h hK₀.le) le_rfl).trans
      (le_add_of_nonneg_right (by positivity))
  have tail {e : ℝ} (h : e ≤ η N) : K*e + K*K*η N ≤ δ :=
    (add_le_add (mul_le_mul_of_nonneg_left h hK₀.le) le_rfl).trans
      (le_add_of_nonneg_right (hζ N).le)
  constructor
  · intro C₅ E θ W hApprox i β s hσ
    obtain ⟨hu,hShift,hNear⟩ := stationWriterGroup_near W hL β hσ hk (hLists θ).2.1 i
    refine correct q (stationAzimuthWindow N a i) _ (hW i) hShift
      (fun j => (hNear j).2.1.trans (size hApprox)) ?_
    intro j
    obtain ⟨hj,_,hg,hΔ⟩ := hNear j
    have h := R.projectReturn hτ hs V hV I hI hT θ (hLists θ).2.2.2 β _ _
      (Ioo_subset_Icc_self (stationWriter_inside W)) hu j.1.val j.2
    dsimp only at h
    rw [hj] at h
    exact (stationBandDistance _ (stationAxis_valid hShift j) hg).trans
      ((add_le_add hΔ h).trans (tail hApprox))
  intro T hApart X U
  refine ⟨Z.separated T hApart ha k.s,?_,?_⟩
  · intro D hApprox r hrec i β s hσ
    let θ := T.estimate r
    obtain ⟨hu,hShift,hNear⟩ := stationReaderGroup_near D hL r hrec i β hσ hk (hLists θ).1
    refine correct q (stationAzimuthWindow N a i.1) _ (hR A.layout i) hShift
      (fun j => (hNear j).2.1.trans (size hApprox)) ?_
    intro j
    obtain ⟨hj,_,hg,hΔ⟩ := hNear j
    have h := R.projectReturn hτ hs V hV I hI hT θ (hLists θ).2.2.1 β _ _
      (Ioo_subset_Icc_self (stationReader_inside D r hrec i)) hu j.1.val j.2
    dsimp only at h
    rw [hj] at h
    exact (stationBandDistance _ (stationAxis_valid hShift j) hg).trans
      ((add_le_add hΔ h).trans (tail hApprox))
  intro hLoc i r β hBand v
  obtain ⟨hRim,hBump⟩ := hPilot T hL Z i r β hBand
  refine ⟨fun f y p hSite t htm => (hRim f y p hSite t htm).trans hLoc,?_⟩
  intro y p u date E hSite side t htm
  obtain ⟨hv,hn',hBank⟩ := hBump y p u date E hSite side t htm
  refine ⟨hv.trans hLoc,?_⟩
  intro hHi hLo
  obtain ⟨hShift,hFrame⟩ := hBank hHi hLo
  exact correct _ _ _ (hEnd _ hn') hShift
    (fun j => (hFrame j).1.trans (le_add_of_nonneg_left (by positivity [hη N])))
    (fun j => (hFrame j).2.trans (hLoc.trans (le_add_of_nonneg_left (by positivity [hη N]))))

end QG.Scalar.Measurements.Stations
