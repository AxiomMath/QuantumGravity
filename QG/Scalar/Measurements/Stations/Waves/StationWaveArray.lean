import QG.Scalar.Measurements.Stations.Waves.StationLocalizedArray
import QG.Scalar.Measurements.Stations.AngularModes.StationPhysicalAzimuth
import QG.Scalar.Measurements.Stations.Waves.StationWaveAxes
import QG.Scalar.Measurements.Stations.Waves.StationWaveSigned
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! One physical menu for the initial momentum graphs and the two degree tails. -/

noncomputable section

open Filter MeasureTheory Set Metric QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private stationDegreeAperture from QG.Scalar.Measurements.Stations.Waves.StationLocalizedArray

set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ C y : ℝ} {u : Param} {I : Band}
  {Z : StationCellCore} {U : Set StationCellPoint} {F : StationCellBasis 55}

private theorem stationWaveRise {l : ℝ} (hl : 0 < l) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo 0 l ∧
      (∫ s in (0:ℝ)..l, g s) = 1 := by
  let f : ContDiffBump (l/2) := ⟨l/8,l/4,by positivity,by linarith⟩
  have hs : tsupport (f.normed volume) ⊆ Ioo 0 l := by
    rw [f.tsupport_normed_eq,Real.closedBall_eq_Icc]
    intro x hx
    change l/2-l/4 ≤ x ∧ x ≤ l/2+l/4 at hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  refine ⟨f.normed volume,f.contDiff_normed,?_,hs,?_⟩
  · rw [HasCompactSupport,f.tsupport_normed_eq]
    exact isCompact_closedBall _ _
  · rw [intervalIntegral.integral_of_le hl.le,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun s h => image_eq_zero_of_notMem_tsupport fun h' => h (Ioo_subset_Ioc_self (hs h')))]
    exact f.integral_normed

/-- Bound the graphs of the physical array on a supplied Fourier period and early switch. -/
theorem SeedBox.station_graphs_on (B : SeedBox e hχ b τ u) (hτ : 0 < τ) (hTime : 4*b < τ)
    (V : ∀ θ ∈ closedBall u B.r, Canonical.Null.Inverse Barriers.modes (B.D θ) true C)
    (hI : StationCellPatch b y B.r I)
    (T : StationCellChoice (stationCellMatrix 9 Z.wave F) U c.G b u y B.r)
    (hZ : Z.Analytic U) {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    {d₀ l : ℝ} (hd₀ : 0 < d₀) (hdl : d₀ ≤ l) (hl : 0 < l)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ Ioo 0 d₀) (hOne : (∫ s in (0:ℝ)..d₀, g s) = 1) :
    let P := B.prior hτ V I hI.top
    let f := fun (θ : (B.prior hτ V I hI.top).box) cell s => T.placed F s (stationCellCoord b θ.val cell)
    ∀ {R₀ R A L δ : ℝ}, 1 ≤ R₀ → 0 < R → 0 ≤ A → 0 ≤ L → 0 < δ →
    ∃ m > (0:ℝ), ∃ w ∈ Ioo (0:ℝ) m, ∃ p : ℕ, ∃ Z₀ : ∀ j, StationAngularCutoff (P.disks j) p,
      ∃ v ∈ Ioo (0:ℝ) D, ∃ d > (0:ℝ), ∃ E > (0:ℝ), ∃ K > (0:ℝ), ∃ W : ℕ → ℝ,
        (∀ r, 0 ≤ W r) ∧ ∃ ε η : ℕ → ℝ, (∀ N, 0 < ε N ∧ 0 < η N) ∧
        rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧ rapid atTop (fun N : ℕ => (N:ℝ)) η ∧
        ∃ G > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ (k : Scale N), (k.rows:ℝ) ≤ ρ*N →
          (k.cols:ℝ)*k.s ≤ d*(N:ℝ)^2 →
          ∃ (M : StationAngularMenu Z₀ v v v v K W (ε N) k)
            (S : StationPhysicalArray P f m w E M.menu),
            ∀ θ : (B.prior hτ V I hI.top).box, let J := P.right θ.val θ.property
              let Y := fun i s => J.f (S.slots.rowSample θ i s)
              let H := fun i s => J.f (S.slots.sample θ i s)
              let X := Z.conformal c.G b θ.val
              let p₀ := stationCellParam c.G b (θ.val,0,0)
              (∀ q : Finset ℕ, (∀ j : ℕ, v/2*N ≤ (j:ℝ) → (j:ℝ) ≤ D*N → j ∈ q) →
                (stationDegreeList J P.layer q (η N) Y ∧ stationDegreeList J P.layer q (η N) H) ∧
                ∀ A : StationAzimuthBasis Barriers.modes,
                  stationAzimuthList J P.layer A q (fun i => stationAzimuthWindow N v i.2.1) (η N) Y ∧
                  stationAzimuthList J P.layer A q (fun i => stationAzimuthWindow N v i.2.1) (η N) H) ∧
              ∀ {t₀ t r : ℝ} {u₀ v₀ : ℝ × ℝ → ℝ},
                StationWaveChart Z p₀ I X b t₀ t r R₀ u₀ v₀ → d₀ < b-r →
                ∀ (Q : StationWaveProbes I X b t 0 l u₀ v₀ g) (T₀ : Tangent) (K₀ : StationWaveColumns),
                  StationWaveFrame b R T₀ → StationWaveOffTime b l A δ K₀ →
                  StationWaveSigned L K₀ → Q.tests c T₀ hl K₀ → StationOddReading J I Q.trace →
                  stationBoundedAxesOn N b G Y ∧ QG.ScalarModel.Stations.boundedAxes k b G H := by
  intro P f R₀ R A L δ hR₀ hR hA hL hδ
  obtain ⟨m,hm,w,hw,p,Z₀,hArray⟩ := B.station_arrays hτ hTime V hI T F hρ
  obtain ⟨X₁,hX₁,hBands⟩ := B.station_azimuth hτ V hI T F hw.1 Z₀
  obtain ⟨A₀⟩ := stationAzimuth_basis Barriers.modes
  obtain ⟨X₂,hX₂,hSwitch⟩ := B.station_switched hτ V hI T hZ hw.1 Z₀
  obtain ⟨v,hv,hlo,hhi⟩ := stationDegreeAperture (le_max_of_le_left hX₁ : 1 ≤ max X₁ X₂) hD
  have hMax (x : ℝ) (hx : x ≤ max X₁ X₂) : x*(v+v)^2 < D^2 :=
    (mul_le_mul_of_nonneg_right hx (sq_nonneg _)).trans_lt hhi
  obtain ⟨d,hd,E,hE,K,hK,W,hW,ε,hε,hRapid,hN⟩ := hArray hv.1 hv.1 hv.1 hv.1
  obtain ⟨η,hη,hTail,hDg⟩ := hBands hv.1 hD (hMax _ (le_max_left _ _)) hd.le hK.le hε hRapid
  obtain ⟨C₁,hC₁,hSw⟩ := hSwitch (add_pos hv.1 hv.1) hv.1 (half_pos hv.1) hD hlo
    (hMax _ (le_max_right _ _)) hd.le hK.le hR₀ hg hc W
  obtain ⟨G,hG,hGraph⟩ := stationWaveAxesOn hE hR hA hL hδ hC₁.le
  refine ⟨m,hm,w,hw,p,Z₀,v,hv,d,hd,E,hE,K,hK,W,hW,ε,η,fun n => ⟨hε n,hη n⟩,
    hRapid,hTail,G,hG,?_⟩
  filter_upwards [hN,hDg] with N hn htail
  intro k hk hcols
  obtain ⟨M,⟨S⟩⟩ := hn k hk hcols
  refine ⟨M,S,?_⟩
  intro θ J Y H X p₀
  refine ⟨?_,?_⟩
  · intro q hq
    have h := htail M hcols q hq S θ
    exact ⟨⟨(h A₀).1.degree,(h A₀).2.degree⟩,h⟩
  intro t₀ t r u₀ v₀ hChart hEnd Q T₀ K₀ hFrame hOff hSign hTest hRead
  have ht := hChart.times.2.1
  have hStrip : Icc 0 d₀ ⊆ Ioo t (b-r) :=
    fun _ hs => ⟨ht.trans_le hs.1,hs.2.trans_lt hEnd⟩
  have hOff' : StationWaveOffTime b (l-0) A δ K₀ := by simpa using hOff
  obtain ⟨hX,hdX⟩ := hZ.wave_coordinate T.inside hI θ.property
  have hRaw := (hSw M le_rfl le_rfl le_rfl hcols S θ hChart
    (hs.trans (Ioo_subset_Icc_self.trans hStrip))).1
  suffices h : stationBoundedAxesOn N b G Y from ⟨h,stationArray_boundedAxes S.slots θ h⟩
  refine hGraph J hl hd₀ hdl hStrip hChart.times.2.2.1 hg hc hs hOne hX hdX
    ((inv_pos.mpr (zero_lt_one.trans_le hR₀)).trans_le hChart.layer.1) hChart.layer.2 T₀ K₀ Q hFrame hOff' hSign
    hTest hRead M.grid.scale (S.slots.rowSample θ) (fun i s => (S.slots.rowShape θ i s).1.1)
    (fun i s => (S.slots.rowShape θ i s).2) (S.energy θ).1 ?_
  intro z
  refine ⟨fun j => ?_,hRaw z⟩
  have h := T.radial_width F hI θ.property (B.rim_lower (B.covers θ.property))
    S.cell S.inside S.midpoint S.width (stationCellOrder_disjoint S.ordered)
    (M.menu.radialCoeff S.slots.layout z j)
  rw [S.raw θ,M.menu.placed_components S.slots.layout z T F θ.val S.cell j]
  exact ⟨h.1,h.2.1⟩

/-- A single choice of aperture and density serves the degree cut and
the switch. A larger cone provides the two Dirichlet traces, the common
probe and the signed estimate on the fixed strip. -/
theorem SeedBox.station_graphs (B : SeedBox e hχ b τ u) (hτ : 0 < τ) (hTime : 4*b < τ)
    (V : ∀ θ ∈ closedBall u B.r, Canonical.Null.Inverse Barriers.modes (B.D θ) true C)
    (hI : StationCellPatch b y B.r I)
    (T : StationCellChoice (stationCellMatrix 9 Z.wave F) U c.G b u y B.r)
    (hZ : Z.Analytic U) {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    {l b₁ : ℝ} (hl : 0 < l) (hb : b < b₁) :
    let P := B.prior hτ V I hI.top
    let f := fun (θ : (B.prior hτ V I hI.top).box) cell s => T.placed F s (stationCellCoord b θ.val cell)
    ∃ (g : ℝ → ℝ) (χ₀ : ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo 0 l ∧ (∫ s in (0:ℝ)..l, g s) = 1 ∧
      StationWaveWindow 0 l b₁ χ₀ ∧
      (∀ p : ℝ × ℝ, p.1 ∈ tsupport g → 0 ≤ p.2 → p.1+p.2 ≤ b →
        χ₀ =ᶠ[𝓝 p] (fun _ => 1)) ∧
    ∀ {R A δ : ℝ}, 1 ≤ R → 0 ≤ A → 0 < δ →
    ∃ m > (0:ℝ), ∃ w ∈ Ioo (0:ℝ) m, ∃ p : ℕ, ∃ Z₀ : ∀ j, StationAngularCutoff (P.disks j) p,
      ∃ v ∈ Ioo (0:ℝ) D, ∃ d > (0:ℝ), ∃ E > (0:ℝ), ∃ K > (0:ℝ), ∃ W : ℕ → ℝ,
        (∀ r, 0 ≤ W r) ∧ ∃ ε η : ℕ → ℝ, (∀ N, 0 < ε N ∧ 0 < η N) ∧
        rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧ rapid atTop (fun N : ℕ => (N:ℝ)) η ∧
        ∃ G > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ (k : Scale N), (k.rows:ℝ) ≤ ρ*N →
          (k.cols:ℝ)*k.s ≤ d*(N:ℝ)^2 →
          ∃ (M : StationAngularMenu Z₀ v v v v K W (ε N) k)
            (S : StationPhysicalArray P f m w E M.menu),
            ∀ θ : (B.prior hτ V I hI.top).box, let J := P.right θ.val θ.property
              let Y := fun i s => J.f (S.slots.rowSample θ i s)
              let H := fun i s => J.f (S.slots.sample θ i s)
              let X := Z.conformal c.G b θ.val
              let p₀ := stationCellParam c.G b (θ.val,0,0)
              (∀ q : Finset ℕ, (∀ j : ℕ, v/2*N ≤ (j:ℝ) → (j:ℝ) ≤ D*N → j ∈ q) →
                (stationDegreeList J P.layer q (η N) Y ∧ stationDegreeList J P.layer q (η N) H) ∧
                ∀ A : StationAzimuthBasis Barriers.modes,
                  stationAzimuthList J P.layer A q (fun i => stationAzimuthWindow N v i.2.1) (η N) Y ∧
                  stationAzimuthList J P.layer A q (fun i => stationAzimuthWindow N v i.2.1) (η N) H) ∧
              ∀ {t₀ t r : ℝ} {u₀ v₀ : ℝ × ℝ → ℝ},
                StationWaveChart Z p₀ I X b t₀ t r R u₀ v₀ → l < b-r →
                ∀ {W₀ : Label → ModeIndex → ℝ × ℝ → ℝ}, StationWaveWard b₁ t u₀ v₀ W₀ →
                ∃ Q : StationWaveProbes I X b t 0 l u₀ v₀ g,
                  Q.trace = stationWaveFace b X W₀ ∧
                  (∀ (p : Label) (m : ModeIndex), m.type = .odd → ∀ s, ⇑(Q.path p m s) =ᵐ[volume]
                    fun r => stationWaveLoad χ₀ (W₀ p m) (s,r)) ∧
                  ∀ {q C₁ : ℝ} {D₁ : Canonical.Null.Diamond e q (B.z θ.val)}
                    (J₁ : Canonical.Null.Inverse Barriers.modes D₁ true C₁) {X₁ : ℝ → ℝ},
                    StationWaveCone 0 b₁ D₁.B X₁ u₀ v₀ → StationWaveControl b₁ 0 R 0 u₀ v₀ →
                    StationWaveReading J₁ (stationWaveFace b₁ X₁ W₀) →
                    StationOddReading J I (stationWaveFace b X W₀) →
                    ∀ (T₀ : Tangent) (K₀ : StationWaveColumns),
                      StationWaveFrame b R T₀ → StationWaveOffTime b l A δ K₀ →
                      Q.tests c T₀ hl K₀ →
                      stationBoundedAxesOn N b G Y ∧ QG.ScalarModel.Stations.boundedAxes k b G H := by
  obtain ⟨g,hg,hc,hs,hOne⟩ := stationWaveRise hl
  obtain ⟨χ₀,hχ₀,hWindow⟩ := stationWaveWindow hb hc hs
  intro P f
  refine ⟨g,χ₀,hg,hc,hs,hOne,hχ₀,hWindow,?_⟩
  intro R A δ hR hA hδ
  obtain ⟨L,hL,hSigned⟩ := stationWaveSigned_of_ward hR
  obtain ⟨m,hm,w,hw,p,Z₀,v,hv,d,hd,E,hE,K,hK,W,hW,ε,η,hεη,hRapid,hTail,G,hG,hGraphs⟩ :=
    B.station_graphs_on hτ hTime V hI T hZ hρ hD hl le_rfl hl hg hc hs hOne
      hR (zero_lt_one.trans_le hR) hA hL.le hδ
  refine ⟨m,hm,w,hw,p,Z₀,v,hv,d,hd,E,hE,K,hK,W,hW,ε,η,hεη,hRapid,hTail,G,hG,?_⟩
  filter_upwards [hGraphs] with N hN
  intro k hk hcols
  obtain ⟨M,S,hAll⟩ := hN k hk hcols
  refine ⟨M,S,?_⟩
  intro θ J Y H X p₀
  obtain ⟨hLists,hGraph⟩ := hAll θ
  refine ⟨hLists,?_⟩
  intro t₀ t r u₀ v₀ hChart hEnd W₀ hW₀
  have ht := hChart.times.2.1
  have hl₁ := (hEnd.trans_le (sub_le_self _ hChart.times.2.2.1)).trans hb
  obtain ⟨Q,hTrace,hPath⟩ := hW₀.probes hb.le ht.le hl₁ hχ₀ X I hWindow
  refine ⟨Q,hTrace,hPath,?_⟩
  intro q C' D₁ J₁ X' hCone hControl hR₁ hR₂ T₀ K₀ hFrame hOff hTest
  have hSign := hSigned J₁ hl hl₁ hCone hControl hχ₀ (hW₀.restrict le_rfl ht.le)
    hR₁ T₀ K₀ Q hTest hPath
  have hRead : StationOddReading J I Q.trace := by
    rw [hTrace]
    exact hR₂
  exact hGraph hChart hEnd Q T₀ K₀ hFrame hOff hSign hTest hRead

end QG.Scalar.Measurements.Stations
