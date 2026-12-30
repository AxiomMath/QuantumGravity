import QG.Scalar.Measurements.Stations.AngularModes.StationAngularRapid
import QG.Scalar.Measurements.Stations.AngularModes.StationDegreeList
import QG.Scalar.Measurements.Stations.AngularModes.StationDegreeScale
import QG.Scalar.Measurements.Stations.Optics.StationInverseDegree
import QG.Scalar.Measurements.Stations.AngularModes.StationOddTailEnergy
import QG.Scalar.Measurements.Stations.Pulses.StationPhysicalArray

/-! Restrict the actual joined lists to finite odd degrees on the face.
The same estimate in amplitude and restored energy holds for both lists. -/

noncomputable section

open Filter MeasureTheory Set Metric QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations QG.Canonical.StationPlacement QG.Canonical.StationSources
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ C y : ℝ} {u : Param} {I : Band}
  {ι : Type} {n : ℕ} {H : StationCellPoint → Matrix ι (Fin n × Bool) ℝ}
  {U : Set StationCellPoint}

/-- Choose one angular symbol bound for the given windows. For each
aperture and degree annulus satisfying the two strict gaps, one rapid
bound works at all marked members and on both full and selected lists.
The retained inverse uses the original harmonics and affine layer. -/
theorem SeedBox.station_degree (B : SeedBox e hχ b τ u) (hτ : 0 < τ)
    (V : ∀ θ ∈ closedBall u B.r, Canonical.Null.Inverse Barriers.modes (B.D θ) true C)
    (hI : StationCellPatch b y B.r I) (T : StationCellChoice H U c.G b u y B.r)
    (F : StationCellBasis n) {w : ℝ} (hw : 0 < w) :
    let P := B.prior hτ V I hI.top
    let f := fun (θ : P.box) cell s => T.placed F s (stationCellCoord b θ.val cell)
    ∀ {p : ℕ} (Z : ∀ j, StationAngularCutoff (P.disks j) p),
    ∃ X ≥ (1:ℝ), ∀ {a v d D δ K : ℝ}, 0 < a → 0 < v → 0 < d → 0 < D →
      2*d^2 < v^2 → X*a^2 < D^2 → 0 ≤ δ → 0 ≤ K →
      ∃ η : ℕ → ℝ, (∀ N, 0 < η N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) η ∧
      ∀ᶠ N : ℕ in atTop, ∀ {l A t Δ ε m E : ℝ} {W : ℕ → ℝ} {k : Scale N}
        (M : StationAngularMenu Z l A t Δ K W ε k),
        l+A ≤ a → t+Δ ≤ a → v ≤ t → (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
        ∀ (S : Finset ℕ), (∀ j : ℕ, d*N ≤ (j:ℝ) → (j:ℝ) ≤ D*N → j ∈ S) →
        ∀ (R : StationPhysicalArray P f m w E M.menu) (θ : P.box),
          let J := P.right θ.val θ.property
          stationDegreeList J P.layer S (η N) (fun i s => J.f (R.slots.rowSample θ i s)) ∧
          stationDegreeList J P.layer S (η N) (fun i s => J.f (R.slots.sample θ i s)) := by
  intro P f p Z
  obtain ⟨X,hX,hTail⟩ := stationAngularRapid Z
  obtain ⟨_,_,_,_,hFull⟩ := F.odd_estimates
  obtain ⟨L,hL,hOmit⟩ := F.odd_tail
  have hC : 0 < C := zero_lt_one.trans_le P.lower
  obtain ⟨R,hR,hScale⟩ := stationDegreeScale I hI.positive hw hL hC
  refine ⟨X,hX,?_⟩
  intro a v d D δ K ha hv hd hD hlo hhi hδ hK
  obtain ⟨η,hη,hr,hRate⟩ := hTail ha hv hd hD hlo hhi hδ hK
  refine ⟨fun N => R*η N,fun N => mul_pos hR (hη N),?_,?_⟩
  · intro r h
    obtain ⟨Y,hY,hb⟩ := hr r h
    refine ⟨R*Y,by positivity,?_⟩
    filter_upwards [hb] with N hN
    rw [abs_mul,abs_of_pos hR,mul_assoc]
    exact mul_le_mul_of_nonneg_left hN hR.le
  filter_upwards [hRate] with N hN
  intro l A t Δ ε m E W k M hl ht hvt hc S hS Q θ J
  have hn : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr M.grid.scale
  have hwidth := mul_pos hw (div_pos hI.positive (zero_lt_one.trans_le hn))
  have hSep := stationCellOrder_disjoint Q.ordered
  have hB := B.rim_lower (B.covers θ.property)
  suffices h : stationDegreeList J P.layer S (R*η N)
      (fun i s => J.f (Q.slots.rowSample θ i s)) from ⟨h,h.selected Q.slots θ⟩
  intro z g hg
  have hsum := (stationAxes_sum J (Q.slots.rowSample θ)
    (fun i s => (Q.slots.rowShape θ i s).1.1) z).2.trans hg
  rw [Q.raw θ] at hsum
  let Y := ∑ i, ∑ s, z i s • M.menu.row (A := Q.slots.layout) (fun i => f θ (Q.cell i)) i s
  let Y₀ : Profile := fun j => if j.degree ∈ S then Y j else 0
  have hY : energyDomain true (P.D θ.val).B Y :=
    (hFull T hI θ.property hB hwidth M.menu P.apart Q.slots.layout Q.cell Q.inside Q.midpoint
      Q.width hSep z).1
  obtain ⟨hs,hq,hs',hZ⟩ := hN M hl ht hvt hc S hS Q.slots.layout z
  obtain ⟨hO,hHalf,hEnergy⟩ := hOmit T hI θ.property hB hwidth M.menu Q.slots.layout Q.cell
    Q.inside Q.midpoint Q.width hSep z S hs hs'
  obtain ⟨h₀,hamp,hu,hNorm,hv',hNorm'⟩ := stationInverseDegree J S hY hO hsum
  refine ⟨Y₀,h₀,?_,?_,hamp,?_⟩
  · intro j
    by_cases hj : j.degree ∈ S
    · have he : Y₀ j = T.radial F θ.val Q.cell (M.menu.radialCoeff Q.slots.layout z j) :=
        (ite_eq_left hj).trans (M.menu.placed_components Q.slots.layout z T F θ.val Q.cell j)
      rw [he]
      have h := T.radial_width F hI θ.property hB Q.cell Q.inside Q.midpoint Q.width hSep
        (M.menu.radialCoeff Q.slots.layout z j)
      exact ⟨h.1,h.2.1⟩
    · simp [Y₀,hj,Pi.zero_def,contDiff_const]
  · intro j hj
    rcases hj with h | h
    · have hy : Y j = 0 := by
        funext x
        simp [Y,StationOddMenu.row,stationColumnProfile,StationOddMenu.column,stationOddColumn,h]
      simp only [Y₀,hy,ite_self]
    · exact ite_eq_right h
  · have hz : 0 ≤ ∑ i, ∑ s, (z i s)^2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    obtain ⟨h₁,h₂⟩ := hScale hn hz (hη N).le hq hZ hHalf hEnergy hNorm hNorm'
    simpa only [axisError,mul_one] using And.intro hu (And.intro h₁ (And.intro hv' h₂))

end QG.Scalar.Measurements.Stations
