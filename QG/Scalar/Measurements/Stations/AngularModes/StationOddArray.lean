import QG.Scalar.Measurements.Stations.AngularModes.StationAxisEnergy
import QG.Scalar.Measurements.Stations.AngularModes.StationOddEnergy
import QG.Scalar.Measurements.Stations.AngularModes.StationOddGrid

/-! Keep the width, the right inverse and the angular moment bound fixed
before taking any scale, layout, mark, or coefficient vector. -/

noncomputable section

open Set Metric QG.Boson QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations QG.Canonical.StationPlacement QG.Canonical.StationRows
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem stationOddScale (I : Band) {a b C l L R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) (hl : 0 < l) (hL : 0 < L) (hR : 0 ≤ R) :
    ∃ K > (0:ℝ), ∀ {N q z v d E w : ℝ}, 0 < N → 0 ≤ q → z ≤ R*N^2*q →
      w = a*(b/N) → d^2 ≤ 2*L*q → l/w*q ≤ E → E ≤ L/w*q + L*w/I.A^2*z →
      b*E/C ≤ v → v ≤ C*(b*E) →
      C*d ≤ K*Real.sqrt q ∧ N*q/K ≤ v ∧ v ≤ K*N*q := by
  let A := C * Real.sqrt (2*L)
  let D := C*a/l
  let U := C * (L/a + L*a*b^2/I.A^2*R)
  let K := max A (max D U)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hK : D ≤ K := (le_max_left _ U).trans (le_max_right _ _)
  refine ⟨K,hD.trans_le hK,?_⟩
  intro N q z v d E w hN hq hz hw hd he₁ he₂ hv₁ hv₂
  subst w
  refine ⟨?_,?_,?_⟩
  · calc
      C*d ≤ C * Real.sqrt (2*L*q) :=
        mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hd) hC.le
      _ = A * Real.sqrt q := by rw [Real.sqrt_mul (by positivity), ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · calc
      N*q/K ≤ N*q/D := div_le_div_of_nonneg_left (by positivity) hD hK
      _ = b*(l/(a*(b/N))*q)/C := by dsimp only [D]; field_simp
      _ ≤ b*E/C := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he₁ hb.le) hC.le
      _ ≤ v := hv₁
  · have hU : U ≤ K := (le_max_right D _).trans (le_max_right _ _)
    have hI : 0 < I.A := sub_pos.mpr I.inside.2
    calc
      v ≤ C*(b*E) := hv₂
      _ ≤ C*(b*(L/(a*(b/N))*q + L*(a*(b/N))/I.A^2*(R*N^2*q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (he₂.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (by positivity)))) hb.le)
          hC.le
      _ = U*N*q := by dsimp only [U]; field_simp
      _ ≤ K*N*q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU hN.le) hq

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ C y : ℝ} {u : Param} {I : Band}
  {ρ : Type} {n : ℕ} {W : StationCellPoint → Matrix ρ (Fin n × Bool) ℝ}
  {U : Set StationCellPoint}

/-- Actual incident amplitudes for all rows and for the selected writer.
Only the upper energy estimate needs a uniform bound on the angular
moment. The scale and coefficient quantifiers include the unused rows. -/
theorem SeedBox.station_odd_array (B : SeedBox e hχ b τ u)
    (hτ : 0 < τ) (hTime : 4*b < τ)
    (V : ∀ θ ∈ closedBall u B.r, Canonical.Null.Inverse Barriers.modes (B.D θ) true C)
    (hI : StationCellPatch b y B.r I) (T : StationCellChoice W U c.G b u y B.r)
    (F : StationCellBasis n) {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    let P := B.prior hτ V I hI.top
    ∃ K > (0:ℝ), ∀ {N : ℕ} {k : Scale N}, 0 < N →
      ∀ (A : Layout k) (M : StationOddMenu k P.disks) (cell : Fin A.rows → Cell),
        (∀ i, (cell i).range ⊆ I.range) →
        (∀ i, (cell i).lower + (cell i).upper = 2*(cell i).center) →
        (∀ i j, i < j → (cell j).upper < (cell i).lower) →
        (∀ i, (cell i).upper - (cell i).lower = a*(b/N)) →
        (∀ v, (∑' m, angular m * M.modeMass A v m) ≤ R*(N:ℝ)^2 * ∑ i, ∑ s, (v i s)^2) →
        let f := fun (θ : P.box) i s => T.placed F s (stationCellCoord b θ.val (cell i))
        ∃ (hf : ∀ θ i s, ContDiff ℝ ∞ (f θ i s) ∧ tsupport (f θ i s) ⊆ P.layer.range)
          (hit t : Fin A.rows → ℝ) (ht : ∀ i, t i ∈ Ioo 0 P.time) (ho : StrictMono t),
          let S := M.slots (A := A) f hf t ht ho
          (∀ i, StationReservedCentre (P.D P.center) (cell i) (hit i) ∧
            S.date i = date (P.D P.center) (hit i)) ∧
          ∀ θ : P.box,
            let J := P.right θ.val θ.property
            stationAxisEnergy N b K (fun i s => J.f (S.rowSample θ i s)) ∧
            stationAxisEnergy N b K (fun i s => J.f (S.sample θ i s)) := by
  intro P
  have hC : 0 < C := zero_lt_one.trans_le P.lower
  obtain ⟨l,hl,L,hL,hEstimate⟩ := F.odd_estimates
  obtain ⟨K,hK,hScale⟩ := stationOddScale I ha hI.positive hC hl hL hR
  refine ⟨K,hK,?_⟩
  intro N k hN A M cell hIn hMid hOrder hWidth hMoment f
  obtain ⟨hf,hit,t,ht,ho,hh,hShift⟩ := B.station_odd_slots hτ hTime V hI T F A M cell hIn hMid hOrder
  refine ⟨hf,hit,t,ht,ho,hh,?_⟩
  intro θ
  let S := M.slots (A := A) f hf t ht ho
  let J := P.right θ.val θ.property
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hw := mul_pos ha (div_pos hI.positive hN')
  suffices hE : stationAxisEnergy N b K (fun i s => J.f (S.rowSample θ i s)) from
    ⟨hE,hE.selected S θ⟩
  refine ⟨(hShift θ).1,fun v => ?_⟩
  obtain ⟨hD,hHalf,hLow,hHigh⟩ := hEstimate T hI θ.property (B.rim_lower (B.covers θ.property))
    hw M P.apart A cell hIn hMid hWidth (stationCellOrder_disjoint hOrder) v
  obtain ⟨hu,hn,hv,hl',hh'⟩ := stationAxes_transfer J (S.rowSample θ)
    (fun i s => (S.rowShape θ i s).1.1) v hD
  have hq : 0 ≤ ∑ i, ∑ s, (v i s)^2 := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := hScale hN' hq (hMoment v) rfl hHalf hLow hHigh hl' hh'
  exact ⟨hu,hn.trans h.1,hv,h.2⟩

end QG.Scalar.Measurements.Stations
