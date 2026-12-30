import QG.Scalar.Measurements.Stations.Optics.StationOpticalReadings
import QG.Scalar.Measurements.Stations.Optics.StationOpticalUniform
import QG.Scalar.Measurements.Stations.Optics.StationOpticalChart
import QG.Scalar.Measurements.Stations.Optics.StationOpticalRange
import QG.Scalar.Measurements.Stations.Waves.StationWaveArray

/-! Optical charts and radial probes for the selected physical array. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel.Shares MeasureTheory Canonical.Stations Canonical.Null
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b d τ ε : ℝ} {p θ : Param}
  {B : SeedBox e hχ b τ p} {C cap : ℝ} {O : Set Param} {F : Param × QuotientPoint → QuotientPoint}

/-- Full small cone of the same Ward probes as the band readings. The
clock agrees with the actual optical radius on the closed ray. -/
def StationOpticalFace {z : Label} {D : Diamond e b z} {H : Harmonics}
    (V : Inverse H D true C) (F : QuotientPoint → QuotientPoint)
    (u v : QuotientPoint → ℝ) (W : Label → ModeIndex → QuotientPoint → ℝ) : Prop :=
  ∃ X, StationWaveCone 0 b D.B X u v ∧ StationWaveReading V (stationWaveFace b X W) ∧
    ∀ s ∈ Icc 0 b, X (D.affine (stationOpticalRadius e z F (b-s,s))) = s

/-- Choose the inverses once at the common cap, retaining the representatives
of the original sources on the closed ball. -/
theorem StationProbeBox.install (R : StationProbeBox B cap) (hC : B.C ≤ C)
    (h : ∀ θ hθ, (R.family θ hθ).comparison C) :
    ∃ V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C,
      ∀ θ hθ, let J := V θ hθ
        let Y := R.family θ hθ
        J.read = Y.read modes ∧
        (∀ i : StationCompactSource (B.D θ), J.f (J.read i.val) =ᵐ[volume] Y.incident i) ∧
        (∀ f, ¬completed (B.D θ).B f → J.f f = 0) ∧
        StationWaveReading J (stationProbeFace (B.D θ)) := by
  choose V hV using fun θ hθ => R.comparison θ hθ C hC (h θ hθ)
  exact ⟨V,hV⟩

private theorem opticalTests {l : ℝ} {g X : ℝ → ℝ} {u v χ₀ : QuotientPoint → ℝ}
    {I : Band} {W : Label → ModeIndex → QuotientPoint → ℝ}
    {Q Q' : StationWaveProbes I X b (-b) 0 l u v g}
    (h : ∀ w m, m.type = .odd → ∀ s,
      ⇑(Q.path w m s) =ᵐ[volume] fun r => stationWaveLoad χ₀ (W w m) (s,r))
    (h' : ∀ w m, m.type = .odd → ∀ s,
      ⇑(Q'.path w m s) =ᵐ[volume] fun r => stationWaveLoad χ₀ (W w m) (s,r))
    {T : Tangent} {hl : 0 < l} {K : StationWaveColumns} :
    Q.tests c T hl K → Q'.tests c T hl K := by
  have he : Q.path = Q'.path := by
    funext w m
    by_cases hm : m.type = .odd
    · funext s
      exact Lp.ext ((h w m hm s).trans (h' w m hm s).symm)
    · rw [Q.odd _ _ hm,Q'.odd _ _ hm]
  unfold StationWaveProbes.tests
  rw [he]
  exact id

/-- One strip and one localized physical variation at each mark, before
the array scale and before the shared monochromatic estimates. The wider
cone uses the same seed and cap. Its inverse supplies the signed estimate. -/
theorem StationOpticalPair.graphs (A : StationOpticalPair B d ε cap O F)
    (hτ : 0 < τ) (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C)
    (V₁ : ∀ θ ∈ closedBall p A.large.r, Inverse modes (A.large.D θ) true C)
    (hV : ∀ θ hθ, StationWaveReading (V θ hθ) (stationProbeFace (B.D θ)))
    (hV₁ : ∀ θ hθ, StationWaveReading (V₁ θ hθ) (stationProbeFace (A.large.D θ)))
    {I : Band} {y : ℝ} (patch : StationCellPatch b y B.r I)
    {Z : StationCellCore} {U : Set StationCellPoint} {f₀ : StationCellBasis 55}
    (T : StationCellChoice (stationCellMatrix 9 Z.wave f₀) U c.G b p y B.r)
    (hZ : Z.Analytic U) (hMatch : Z.optical B I F)
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D) :
    let P := B.prior hτ V I patch.top
    let f := fun (θ : P.box) cell s => T.placed f₀ s (stationCellCoord b θ.val cell)
    ∃ (l : ℝ) (hl : 0 < l) (r : ℝ), r ∈ Ico 0 b ∧ l < b-r ∧
    ∃ R₀ ≥ (1:ℝ), ∃ (g : ℝ → ℝ) (χ₀ : QuotientPoint → ℝ),
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo 0 l ∧ (∫ s in (0:ℝ)..l, g s) = 1 ∧
      StationWaveWindow 0 l d χ₀ ∧
      (∀ p : QuotientPoint, p.1 ∈ tsupport g → 0 ≤ p.2 → p.1+p.2 ≤ b →
        χ₀ =ᶠ[𝓝 p] (fun _ => 1)) ∧
    ∃ (u v : Param × QuotientPoint → ℝ)
      (W : P.box → Label → ModeIndex → QuotientPoint → ℝ)
      (Q : ∀ θ : P.box, StationWaveProbes I (Z.conformal c.G b θ.val) b (-b) 0 l
        (fun s => u (θ.val,s)) (fun s => v (θ.val,s)) g),
      ContDiffOn ℝ ∞ u ((O ∩ B.V) ×ˢ stationOpticalSquare ε) ∧
      ContDiffOn ℝ ∞ v ((O ∩ B.V) ×ˢ stationOpticalSquare ε) ∧
      (∀ θ : P.box, let X := Z.conformal c.G b θ.val
        let u₀ := fun s => u (θ.val,s)
        let v₀ := fun s => v (θ.val,s)
        StationWaveChart Z (stationCellParam c.G b (θ.val,0,0)) I X b (-d) (-b) r R₀ u₀ v₀ ∧
        StationWaveWard d (-b) u₀ v₀ (W θ) ∧
        StationOpticalWard e hχ θ.val (B.z θ.val) τ d (-b) (fun s => F (θ.val,s)) u₀ v₀ (W θ) ∧
        (Q θ).trace = stationWaveFace b X (W θ) ∧
        StationOddReading (V θ.val θ.property) I (Q θ).trace ∧
        (∀ w m, m.type = .odd → ∀ s, ⇑((Q θ).path w m s) =ᵐ[volume] fun r =>
          stationWaveLoad χ₀ (W θ w m) (s,r)) ∧
        StationOpticalFace (V θ.val θ.property) (fun a => F (θ.val,a)) u₀ v₀ (W θ)) ∧
    ∀ {R L δ : ℝ}, R₀ ≤ R → 0 ≤ L → 0 < δ →
    ∃ m > (0:ℝ), ∃ w ∈ Ioo (0:ℝ) m, ∃ j : ℕ, ∃ Z₀ : ∀ i, StationAngularCutoff (P.disks i) j,
      ∃ a ∈ Ioo (0:ℝ) D, ∃ D' > (0:ℝ), ∃ E > (0:ℝ), ∃ K > (0:ℝ), ∃ H : ℕ → ℝ,
        (∀ q, 0 ≤ H q) ∧ ∃ ζ η : ℕ → ℝ, (∀ N, 0 < ζ N ∧ 0 < η N) ∧
        rapid atTop (fun N : ℕ => (N:ℝ)) ζ ∧ rapid atTop (fun N : ℕ => (N:ℝ)) η ∧
        ∃ G > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ (k : Scale N), (k.rows:ℝ) ≤ ρ*N →
          (k.cols:ℝ)*k.s ≤ D'*(N:ℝ)^2 →
          ∃ (M : StationAngularMenu Z₀ a a a a K H (ζ N) k)
            (S : StationPhysicalArray P f m w E M.menu),
            ∀ θ : P.box, let J := P.right θ.val θ.property
              let Y := fun i s => J.f (S.slots.rowSample θ i s)
              let X := fun i s => J.f (S.slots.sample θ i s)
              (∀ q : Finset ℕ, (∀ i : ℕ, a/2*N ≤ (i:ℝ) → (i:ℝ) ≤ D*N → i ∈ q) →
                (stationDegreeList J P.layer q (η N) Y ∧ stationDegreeList J P.layer q (η N) X) ∧
                ∀ A : StationAzimuthBasis modes,
                  stationAzimuthList J P.layer A q (fun i => stationAzimuthWindow N a i.2.1) (η N) Y ∧
                  stationAzimuthList J P.layer A q (fun i => stationAzimuthWindow N a i.2.1) (η N) X) ∧
              ∀ (T₀ : Tangent) (K₀ : StationWaveColumns),
                StationWaveFrame b R T₀ → StationWaveOffTime b l L δ K₀ →
                (Q θ).tests c T₀ hl K₀ →
                stationBoundedAxesOn N b G Y ∧ ScalarModel.Stations.boundedAxes k b G X := by
  intro P f
  obtain ⟨u,v,R₁,hR₁,hu,hv,hPair⟩ := A.coefficients
  obtain ⟨l,hl,r,hr,hEnd,R₂,_,hRange⟩ := hZ.opticalRange T.inside patch
    (fun θ hθ s hs => ((hMatch θ hθ).1 s hs).1)
  let R₀ := max R₁ R₂
  have hR₀ : 1 ≤ R₀ := hR₁.trans (le_max_left _ _)
  have hd : l < d := (hEnd.trans_le (sub_le_self _ hr.1)).trans A.lengths.1
  obtain ⟨g,χ₀,hg,hgc,hgs,hOne,hWindow,hCut,hGraph⟩ :=
    B.station_graphs hτ A.time V patch T hZ hρ hD hl A.lengths.1
  have hMark (θ : P.box) :
      let u₀ := fun s => u (θ.val,s)
      let v₀ := fun s => v (θ.val,s)
      let X := Z.conformal c.G b θ.val
      ∃ (W : Label → ModeIndex → QuotientPoint → ℝ)
        (Q : StationWaveProbes I X b (-b) 0 l u₀ v₀ g),
        StationWaveWard d (-b) u₀ v₀ W ∧
        StationOpticalWard e hχ θ.val (B.z θ.val) τ d (-b) (fun s => F (θ.val,s)) u₀ v₀ W ∧
        Q.trace = stationWaveFace b X W ∧
        (∀ w m, m.type = .odd → ∀ s, ⇑(Q.path w m s) =ᵐ[volume] fun r =>
          stationWaveLoad χ₀ (W w m) (s,r)) ∧
        StationOddReading (V θ.val θ.property) I (stationWaveFace b X W) ∧
        (∀ R ≥ R₀, StationWaveChart Z (stationCellParam c.G b (θ.val,0,0))
          I X b (-d) (-b) r R u₀ v₀ ∧ StationWaveControl d 0 R 0 u₀ v₀) ∧
        StationOpticalFace (V θ.val θ.property) (fun a => F (θ.val,a)) u₀ v₀ W ∧
        ∃ (D₁ : Diamond e d (B.z θ.val)) (J : Inverse modes D₁ true C) (X₁ : ℝ → ℝ),
          StationWaveCone 0 d D₁.B X₁ u₀ v₀ ∧ StationWaveReading J (stationWaveFace d X₁ W) := by
    intro u₀ v₀ X
    have hθ : θ.val ∈ closedBall p B.r := θ.property
    have hθ₁ : θ.val ∈ closedBall p A.large.r := by rw [A.same]; exact hθ
    obtain ⟨hu₀,hv₀,hUV,hControl⟩ := hPair θ.val hθ
    obtain ⟨W,X₀,X₁,D₁,J,_,_,hW,hCurl,hSmall,hCone,hRead,hOuter,hBack⟩ :=
      A.readings hθ (V θ.val hθ) (V₁ θ.val hθ₁) (hV _ _) (hV₁ _ _) hu₀ hv₀ hUV
    obtain ⟨Q,hTrace,hPath⟩ := hW.probes A.lengths.1.le (neg_nonpos.mpr patch.positive.le)
      hd hWindow X I hCut
    have hChart (R : ℝ) (hR : R₀ ≤ R) := by
      have hBounds := hRange R ((le_max_right _ _).trans hR) θ.val hθ
      obtain ⟨hInner,hLarge⟩ := hControl R ((le_max_left _ _).trans hR)
      exact And.intro (A.chart hθ patch hMatch hu₀ hv₀ hUV hInner hr (V _ hθ)
        hRead hBack hBounds.1 hBounds.2) hLarge
    exact ⟨W,Q,hW,hCurl,hTrace,hPath,(hChart R₀ le_rfl).1.2,
      fun R hR => ⟨(hChart R hR).1.1,(hChart R hR).2⟩,
      ⟨X₀,hSmall,hRead,hBack⟩,D₁,J,X₁,hCone,hOuter⟩
  choose W Q hW using hMark
  refine ⟨l,hl,r,hr,hEnd,R₀,hR₀,g,χ₀,hg,hgc,hgs,hOne,hWindow,hCut,u,v,W,Q,hu,hv,?_,?_⟩
  · intro θ X u₀ v₀
    obtain ⟨hWard,hCurl,hTrace,hPath,hRead,hChart,hFace,_⟩ := hW θ
    exact ⟨(hChart R₀ le_rfl).1,hWard,hCurl,hTrace,hTrace.symm ▸ hRead,hPath,hFace⟩
  intro R L δ hR hL hδ
  obtain ⟨m,hm,w,hw,j,Z₀,a,ha,D',hD',E,hE,K,hK,H,hH,ζ,η,hPos,hζ,hη,G,hG,hN⟩ :=
    hGraph (hR₀.trans hR) hL hδ
  refine ⟨m,hm,w,hw,j,Z₀,a,ha,D',hD',E,hE,K,hK,H,hH,ζ,η,hPos,hζ,hη,G,hG,?_⟩
  filter_upwards [hN] with N hn
  intro k hk hs
  obtain ⟨M,S,hS⟩ := hn k hk hs
  refine ⟨M,S,?_⟩
  intro θ J Y X
  refine ⟨(hS θ).1,?_⟩
  obtain ⟨hWard,_,_,hPath,hRead,hChart,_,D₁,J₁,X₁,hCone,hOuter⟩ := hW θ
  obtain ⟨hChart',hControl⟩ := hChart R hR
  obtain ⟨Q',_,hPath',hBound⟩ := (hS θ).2 hChart' hEnd hWard
  intro T₀ K₀ hFrame hOff hTest
  exact hBound J₁ hCone hControl hOuter hRead T₀ K₀ hFrame hOff (opticalTests hPath hPath' hTest)

end QG.Scalar.Measurements.Stations
