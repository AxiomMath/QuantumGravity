import QG.Scalar.Measurements.Stations.Pulses.StationPrefixForm
import QG.Scalar.Measurements.Stations.Pulses.StationPortNorm
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionInstall

/-! A common incoming reader level from the joined covariance bound.
The number of axes in the charged group includes unselected ports. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson
open QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Canonical.StationRows (Layout Group)
open QG.ScalarModel.Stations (Record)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {N : ℕ} {k : Scale N}

theorem stationReaderGroup_card (A : Layout k) (i : Group k A.rows) :
    Fintype.card ↥(A.group i) = k.cols := by
  let e : ↥(A.group i) ≃ Fin k.cols := {
    toFun p := p.val.1.2
    invFun j := ⟨((i.2.2,j),i.1,i.2.1), by simp⟩
    left_inv := by
      rintro ⟨⟨⟨r,j⟩,s,d⟩,h⟩
      simp only [Layout.mem_group] at h
      rcases h with ⟨rfl,rfl,rfl⟩
      rfl
    right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : QG.Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent}
  {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
  {T : PilotPlan w P N L C} {R K : ℝ}
  (D : Reader w S A T) (W : ∀ θ, Writer w S P A E θ L C)

local notation "Row" => Group k A.layout.rows

/-- The cost in scaled energy of the entire incoming level of one row. -/
def stationReaderLevel (K R b : ℝ) (k : Scale N) :=
  2*K*R^2*(1+R^2)*((N:ℝ)*k.cols/b)

theorem stationReaderGap_le (hL : 0 < L) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (M : Mask) (r : Record) (hr : r ∈ T.records) (i : Row)
    (hs : stationSynthesisBound (stationPredictionReaderAxes D r i) R)
    (hv : ∀ j, normAmp (stationVelocity (D.quadratic r i) j) ≤ R*((N:ℝ)/b))
    (hB : ∀ l : List Row, l.Nodup → ∀ f h, Amplitude f → Amplitude h →
      |stationPredictionReaderCovariance D (W (T.estimate r)) r l f h| ≤ K * normAmp f * normAmp h) :
    |stationReferenceReaderGap D W M r i| ≤ stationReaderLevel K R b k := by
  let earlier := stationEarlier D M r hr i
  have hn : earlier.Nodup :=
    (stationEarlier_pairwise D M r hr i).imp fun h he => h.ne (congrArg (D.date r) he)
  have ha : (earlier ++ [i]).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨hn, by simp, ?_⟩
    intro j hj p hp
    have hp' : p = i := List.mem_singleton.mp hp
    subst p
    exact fun eq => ((stationEarlier_mem D M r hr i j).mp hj).2.ne (congrArg (D.date r) eq)
  let V := W (T.estimate r)
  have hG := stationReturnedGroup_shift S (P.z (T.estimate r).val) hL (D.date r i)
    (D.frame r i) (A.layout.group i)
  have h (l : List Row) (hl : l.Nodup) :
      |stationPredictionReaderMean D V r i l| ≤ stationReaderLevel K R b k / 2 := by
    refine (stationMeanForm_le (D.quadratic r i) hG (stationPredictionReader_form D V hL r l)
      hK hR (hB l hl) hs hv).trans_eq ?_
    simp only [AxisIndex,Fintype.card_prod,stationReaderGroup_card,Fintype.card_bool,
      Nat.cast_mul,Nat.cast_ofNat,stationReaderLevel]
    ring
  rw [stationReferenceReaderGap_mem D W M r hr]
  exact (abs_sub _ _).trans ((add_le_add (h earlier hn) (h _ ha)).trans_eq (add_halves _))

/-- One choice of incoming charge gives the predicted battery at all
enabled histories and for all masks on the given geometry. -/
theorem stationReader_calibrate (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis) (hL : 0 < L)
    (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hs : ∀ r ∈ T.records, ∀ i, stationSynthesisBound (stationPredictionReaderAxes D r i) R)
    (hv : ∀ r ∈ T.records, ∀ i j, normAmp (stationVelocity (D.quadratic r i) j) ≤ R*((N:ℝ)/b))
    (hB : ∀ r ∈ T.records, ∀ l : List Row, l.Nodup → ∀ f h, Amplitude f → Amplitude h →
      |stationPredictionReaderCovariance D (W (T.estimate r)) r l f h| ≤ K * normAmp f * normAmp h) :
    ∃ D' : Reader w S A T, D'.date = D.date ∧ D'.frame = D.frame ∧ D'.allow = D.allow ∧
      D'.σ = D.σ ∧ D'.h = D.h ∧ D'.cell = D.cell ∧ D'.approximationError = D.approximationError ∧
      HEq D'.sources D.sources ∧ (∀ i, (D'.battery i).incomingEnergy = stationReaderLevel K R b k) ∧
      MeanBound D'.stock D'.lab.A
        (stationCalibratedReaderIncomingCap c A.layout L (stationReaderLevel K R b k)) ∧
      ∀ M r, r ∈ T.records → ∀ i, predictedBattery D' (W (T.estimate r)) M r i := by
  have hb : 0 < b := (P.D (T.estimate 0).val).regular.2.2.2.2.1
  have he : 0 ≤ stationReaderLevel K R b k := by unfold stationReaderLevel; positivity
  have hlevel (M r) (hr : r ∈ T.records) (i : Row) :
      stationReferenceReaderGap D W M r i ≤ stationReaderLevel K R b k :=
    (le_abs_self _).trans (stationReaderGap_le D W hL hR hK M r hr i (hs r hr i)
      (hv r hr i) (hB r hr))
  exact ⟨stationCalibratedReader D W a sectors basis hx hL _ he hlevel, rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,HEq.rfl, fun _ => rfl,
    stationCalibratedReader_stockBound D W a sectors basis hx hL _ he hlevel,
    stationCalibratedReader_predicted D W a sectors basis hx hL _ he hlevel⟩

end QG.Scalar.Measurements.Stations
