import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthRapid
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthEnergy
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthInverse
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthResidual
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthList
import QG.Scalar.Measurements.Stations.Pulses.StationPhysicalArray

/-! Simultaneous degree and azimuthal estimates on the physical slots. -/

noncomputable section

open Filter MeasureTheory Set Metric QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations QG.Canonical.StationPlacement
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ C y : ℝ} {u : Param} {I : Band}
  {ι : Type} {n : ℕ} {H : StationCellPoint → Matrix ι (Fin n × Bool) ℝ}
  {U : Set StationCellPoint}

/-- The joint projection on each corrected angular column has rapid
error in both equatorial norms on the entire synthesis. One rate works
for every mark, every covering degree list and every azimuthal basis. -/
theorem SeedBox.station_azimuth (B : SeedBox e hχ b τ u) (hτ : 0 < τ)
    (V : ∀ θ ∈ closedBall u B.r, Canonical.Null.Inverse modes (B.D θ) true C)
    (hI : StationCellPatch b y B.r I) (T : StationCellChoice H U c.G b u y B.r)
    (F : StationCellBasis n) {w : ℝ} (hw : 0 < w) :
    let P := B.prior hτ V I hI.top
    let f := fun (θ : P.box) cell s => T.placed F s (stationCellCoord b θ.val cell)
    ∀ {p : ℕ} (Z : ∀ j, StationAngularCutoff (P.disks j) p),
    ∃ X ≥ (1:ℝ), ∀ {a D δ K : ℝ}, 0 < a → 0 < D → X*(a+a)^2 < D^2 → 0 ≤ δ → 0 ≤ K →
      ∀ {ε : ℕ → ℝ}, (∀ N, 0 < ε N) → rapid atTop (fun n : ℕ => (n:ℝ)) ε →
      ∃ η : ℕ → ℝ, (∀ N, 0 < η N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) η ∧
      ∀ᶠ N : ℕ in atTop, ∀ {m E : ℝ} {W : ℕ → ℝ} {k : Scale N}
        (M : StationAngularMenu Z a a a a K W (ε N) k),
        (k.cols:ℝ)*k.s ≤ δ*(N:ℝ)^2 →
        ∀ (q : Finset ℕ), (∀ l : ℕ, a/2*N ≤ (l:ℝ) → (l:ℝ) ≤ D*N → l ∈ q) →
        ∀ (Q : StationPhysicalArray P f m w E M.menu) (θ : P.box) (A : StationAzimuthBasis modes),
          let J := P.right θ.val θ.property
          stationAzimuthList J P.layer A q (fun i => stationAzimuthWindow N a i.2.1) (η N)
            (fun i s => J.f (Q.slots.rowSample θ i s)) ∧
          stationAzimuthList J P.layer A q (fun i => stationAzimuthWindow N a i.2.1) (η N)
            (fun i s => J.f (Q.slots.sample θ i s)) := by
  intro P f p Z
  obtain ⟨X,hX,hRate⟩ := stationAzimuth_rapid Z
  obtain ⟨_,_,_,_,hFull⟩ := F.odd_estimates
  obtain ⟨L,hL,hEnergy⟩ := F.azimuth_energy
  have hC : 0 < C := zero_lt_one.trans_le P.lower
  obtain ⟨R,hR,hScale⟩ := stationAzimuth_inverse (e := e) I hI.positive hw hL hC
  refine ⟨X,hX,?_⟩
  intro a D δ K ha hD hHi hδ hK ε hε hr
  obtain ⟨η,hη,hTail,hN⟩ := hRate ha hD hHi hδ hK hε hr
  refine ⟨fun N => R*η N,fun N => mul_pos hR (hη N),?_,?_⟩
  · intro r h
    obtain ⟨Y,hY,hb⟩ := hTail r h
    refine ⟨R*Y,by positivity,?_⟩
    filter_upwards [hb] with N hn
    rw [abs_mul,abs_of_pos hR,mul_assoc]
    exact mul_le_mul_of_nonneg_left hn hR.le
  filter_upwards [hN] with N hn
  intro m E W k M hc q hq Q θ A J
  let S := stationAzimuthWindow (s := k.s) N a
  let v := fun j : Fin k.cols × Fin k.s × Fin 5 => A.cut (S j.2.1) q (M.menu.column j)
  let g := fun i => f θ (Q.cell i)
  have hOdd (j) (i : ModeIndex) (hi : i.type ≠ .odd) : M.menu.column j i = 0 := by
    simp only [StationOddMenu.column,stationOddColumn,ite_eq_right hi]
  have ho (j) (i : ModeIndex) (hi : i.type ≠ .odd ∨ i.degree ∉ q) : v j i = 0 :=
    A.cut_odd _ _ (hOdd j) i hi
  have hB := B.rim_lower (B.covers θ.property)
  have hg (i s) : ContDiff ℝ ∞ (g i s) ∧ tsupport (g i s) ⊆ P.layer.range := by
    have h := (hI.pair T F θ.property (Q.inside i) (Q.midpoint i) hB).1 s
    exact ⟨h.1,h.2.1.trans (Ioo_subset_Icc_self.trans (Q.inside i))⟩
  refine stationAzimuth_lists Q.slots θ S v g (fun _ => A.cut_retain _ _ _) ho hg ?_
  intro z u' hu'
  have hsum := (stationAxes_sum J (Q.slots.rowSample θ)
    (fun i s => (Q.slots.rowShape θ i s).1.1) z).2.trans hu'
  rw [Q.raw θ] at hsum
  have hn' : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr M.grid.scale
  have hwidth := mul_pos hw (div_pos hI.positive (zero_lt_one.trans_le hn'))
  have hSep := stationCellOrder_disjoint Q.ordered
  let d := fun j => M.menu.column j - v j
  let b' := stationAzimuthCoeff Q.slots.layout z d
  have hb' (i : ModeIndex) (hi : i.type ≠ .odd) : b' i = 0 := by
    funext r s
    simp [b',stationAzimuthCoeff,d,hOdd _ i hi,ho _ i (Or.inl hi)]
  obtain ⟨hs,hq',hs',hv⟩ := hn M hc q hq A Q.slots.layout z
  have hY := (hFull T hI θ.property hB hwidth M.menu P.apart Q.slots.layout Q.cell Q.inside
    Q.midpoint Q.width hSep z).1
  obtain ⟨hZ,hHalf,hUpper⟩ := hEnergy T hI θ.property hB hwidth Q.cell Q.inside Q.midpoint
    Q.width hSep b' hb' hs hs'
  have hz : 0 ≤ ∑ i, ∑ s, (z i s)^2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := hScale J hY hZ hsum hn' hz (hη N).le hq' hv hHalf hUpper
  rw [stationAzimuth_residual M.menu Q.slots.layout z v T F θ.val Q.cell] at h
  exact h

end QG.Scalar.Measurements.Stations
