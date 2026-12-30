import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPosition

/-! Additive energy-cut transfer from the isolated species band to the full Fock carrier. -/

noncomputable section

open Filter hiding join
open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Records QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Scattering.RadialRegistration (base)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open private impulse_spin_left impulse_housing_eq from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalSpin
open private split left right from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct
open private vacuum_right vac_region from QG.Scalar.Integration.LocalTests.RegisteredBandLift
open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit

variable {c : Constants} {V : Set Space3}

private theorem position_join_left (hV : MeasurableSet V)
    {Y : Type} [MeasurableSpace Y] (A : SpinShellObservable Y) (hA : A.ignoresActive V)
    {F : Set Y} (hF : MeasurableSet F)
    {v w : completedHilbert.E} (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w) :
    let P := (A.spectral completedSectors).P F
    ∃ hv' : InRegion (base c) Vᶜ (P v), P (join hV hv hw) = join hV hv' hw := by
  intro P
  let J := split (x := base c) hV
  have hS := impulse_housing_eq (base c) completedSectors (by rfl)
  obtain ⟨K, hK⟩ := impulse_spin_left hV A hA hF (x := base c)
  change (A.spectral (housingSectors (base c))).P F = J.left.pull K at hK
  have hE := congrArg (fun S : Sectors (base c).H => (A.spectral S).P F) hS
  have hK' : P = J.left.pull K := hE.symm.trans hK
  let z := K (left hV hv)
  have hz : InRegion (base c) Vᶜ (z : (base c).H.E) := inRegion_of_offBand hV z.property
  have hz' : z = left hV hz := by apply Subtype.ext; rfl
  have he {u : completedHilbert.E} (hu : InRegion (base c) V u) :
      P (join hV hv hu) = join hV hz hu := by
    rw [hK']
    change J.left.pull K (J.pair (left hV hv) (right hV hu)) = J.pair (left hV hz) (right hV hu)
    rw [J.first, ← hz']
  have h : P v = (z : (base c).H.E) := by
    exact (congrArg P (vacuum_right hV hv).symm).trans
      ((he (vac_region c V)).trans (vacuum_right hV hz))
  rw [h]
  exact ⟨hz,he hw⟩

private theorem position_join_swap (hV : MeasurableSet V)
    {v w : completedHilbert.E} (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w)
    (hw' : InRegion (base c) Vᶜᶜ w) :
    join hV hv hw = join hV.compl hw' hv := by
  apply eq_of_coherent
  intro f hf
  rw [join_coherent hV hv hw hf, join_coherent hV.compl hw' hv hf, mul_comm]

private theorem position_join_right (hV : MeasurableSet V)
    {Y : Type} [MeasurableSpace Y] (A : SpinShellObservable Y) (hA : A.ignoresActive Vᶜ)
    {F : Set Y} (hF : MeasurableSet F)
    {v w : completedHilbert.E} (hv : InRegion (base c) Vᶜ v) (hw : InRegion (base c) V w) :
    let P := (A.spectral completedSectors).P F
    ∃ hw' : InRegion (base c) V (P w), P (join hV hv hw) = join hV hv hw' := by
  intro P
  have hw' : InRegion (base c) Vᶜᶜ w := by rwa [compl_compl]
  obtain ⟨hPw', hP⟩ := position_join_left hV.compl A hA hF hw' hv
  have hPw : InRegion (base c) V (P w) := by simpa only [compl_compl] using hPw'
  exact ⟨hPw, (congrArg P (position_join_swap hV hv hw hw')).trans
    (hP.trans (position_join_swap hV hv hPw hPw').symm)⟩

/-- Sum of a fixed per-leg energy weight in the original physical sectors. -/
def positionEnergyObs (w : Space3 → ℝ) (hw : Measurable w) : SpinShellObservable ℝ where
  value k _ := ∑ i, w (k i)
  measurable _ := Finset.measurable_sum _ (fun i _ => hw.comp (measurable_pi_apply i))
  perm π k _ := Equiv.sum_comp π fun i => w (k i)
  tt _ _ _ _ _ := rfl

private theorem positionEnergy_ignores {w : Space3 → ℝ} (hw : Measurable w)
    (hZero : ∀ k ∈ V, w k = 0) : (positionEnergyObs w hw).ignoresActive V := by
  intro n a b e k σ _ hIn
  change (∑ i, w (k i)) = ∑ i : Fin a, w (k (e (Sum.inl i)))
  calc
    _ = ∑ j : Fin a ⊕ Fin b, w (k (e j)) := (Equiv.sum_comp e (fun i => w (k i))).symm
    _ = _ := by
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun j _ => hZero _ (hIn j)), add_zero]

/-- The transfer of the isolated operator is tested only on vectors in
its own band. Its tensor lift has the identical width on the total energy. -/
theorem sharp_position_band_transfer (hV : MeasurableSet V) (K : Op (bandSpace c V))
    (w : Space3 → ℝ) (hw : Measurable w) (b : ℝ)
    (hLocal : ∀ t (v : completedHilbert.E), InRegion (base c) V v →
      let E := (positionEnergyObs (V.indicator w) (hw.indicator hV)).spectral completedSectors
      E.P (Iic t) v = v → E.P (Iic (t+b)) (bandLift c hV K v) = bandLift c hV K v) :
    SharpConversionTransfer ((positionEnergyObs w hw).spectral completedSectors) b (bandLift c hV K) := by
  let S := completedSectors
  let O := positionEnergyObs (Vᶜ.indicator w) (hw.indicator hV.compl)
  let A := positionEnergyObs (V.indicator w) (hw.indicator hV)
  let F := positionEnergyObs w hw
  let X := (F.spectral S)
  let P := (A.spectral S).P
  let Q := (O.spectral S).P
  let L := bandLift c hV K
  have hOI : O.ignoresActive V :=
    positionEnergy_ignores _ (fun k hk => indicator_of_notMem (show k ∉ Vᶜ from fun hn => hn hk) _)
  have hAI : A.ignoresActive Vᶜ :=
    positionEnergy_ignores _ (fun _ hk => indicator_of_notMem hk _)
  have hSum {n : ℕ} (k : Shell n) (σ : Spins n) : F.value k σ = O.value k σ + A.value k σ := by
    change (∑ i, w (k i)) = (∑ i, Vᶜ.indicator w (k i)) + ∑ i, V.indicator w (k i)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by by_cases hi : k i ∈ V <;> simp [hi])
  have hAcross (t : ℝ) (u : completedHilbert.E) (hu : P (Iic t) u = u) :
      P (Iic (t+b)) (L u) = L u := by
    have hEq : (P (Iic (t+b))).comp (L.comp (P (Iic t))) = L.comp (P (Iic t)) := by
      apply ContinuousLinearMap.ext_on (join_dense (x := base c) hV)
      rintro _ ⟨v, v', hv, hv', rfl⟩
      obtain ⟨hk,hJoin⟩ := position_join_right hV A hAI measurableSet_Iic hv hv' (F := Iic t)
      obtain ⟨hz,hLift⟩ := bandLift_join hV K hv hk
      obtain ⟨_, hOut⟩ := position_join_right hV A hAI measurableSet_Iic hv hz (F := Iic (t+b))
      have hId : P (Iic t) (P (Iic t) v') = P (Iic t) v' := by
        change ((P (Iic t)) * (P (Iic t))) v' = _
        rw [← (A.spectral S).inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
      have hFix := hLocal t (P (Iic t) v') hk hId
      change P (Iic (t+b)) (L (P (Iic t) (join hV hv hv'))) = L (P (Iic t) (join hV hv hv'))
      rw [hJoin, hLift, hOut]
      congr 1
    have h := DFunLike.congr_fun hEq u
    change P (Iic (t+b)) (L (P (Iic t) u)) = L (P (Iic t) u) at h
    rwa [hu] at h
  intro t v hv
  have hRectangle (q : ℚ) : P (Iic (t-(q:ℝ))) (Q (Ioi (q:ℝ)) v) = Q (Ioi (q:ℝ)) v := by
    apply S.ext
    intro n
    filter_upwards [A.event S _ measurableSet_Iic (Q (Ioi (q:ℝ)) v) n,
      O.event S _ measurableSet_Ioi v n, F.event S (Iic t) measurableSet_Iic v n] with k hP hQ hX
    funext σ
    rw [hP σ]
    by_cases ha : A.value k σ ∈ Iic (t-(q:ℝ))
    · rw [ite_eq_left ha]
    · rw [ite_eq_right ha, hQ σ]
      by_cases ho : O.value k σ ∈ Ioi (q:ℝ)
      · rw [ite_eq_left ho]
        have hTotal : F.value k σ ∉ Iic t := by
          change ¬ F.value k σ ≤ t
          rw [hSum]
          exact not_le.mpr (by
            change ¬ A.value k σ ≤ t - (q : ℝ) at ha
            have ha' := lt_of_not_ge ha
            change (q:ℝ) < O.value k σ at ho
            linarith)
        have hx := hX σ
        rw [show (F.spectral S).P (Iic t) v = v from hv, ite_eq_right hTotal] at hx
        exact hx.symm
      · rw [ite_eq_right ho]
  have hAfter (q : ℚ) :
      P (Iic (t-(q:ℝ)+b)) (Q (Ioi (q:ℝ)) (L v)) = Q (Ioi (q:ℝ)) (L v) := by
    have hc := (sharp_position_band_event hV K O hOI measurableSet_Ioi
      (F := Ioi (q:ℝ))).eq
    have h : Q (Ioi (q:ℝ)) (L v) = L (Q (Ioi (q:ℝ)) v) := DFunLike.congr_fun hc v
    rw [h]
    exact hAcross _ _ (hRectangle q)
  apply S.ext
  intro n
  have hRead (q : ℚ) : ∀ᵐ k ∂volume, ∀ σ,
      S.wave n (P (Iic (t-(q:ℝ)+b)) (Q (Ioi (q:ℝ)) (L v))) k σ =
        if A.value k σ ∈ Iic (t-(q:ℝ)+b) then
          (if O.value k σ ∈ Ioi (q:ℝ) then S.wave n (L v) k σ else 0) else 0 := by
    filter_upwards [A.event S _ measurableSet_Iic (Q (Ioi (q:ℝ)) (L v)) n,
      O.event S _ measurableSet_Ioi (L v) n] with k ha ho σ
    rw [ha σ, ho σ]
    rfl
  filter_upwards [F.event S _ measurableSet_Iic (L v) n, ae_all_iff.mpr hRead,
    ae_all_iff.mpr (fun q : ℚ => O.event S (Ioi (q:ℝ)) measurableSet_Ioi (L v) n)]
    with k hF hRead hQ
  funext σ
  rw [hF σ]
  by_cases hh : F.value k σ ∈ Iic (t+b)
  · rw [ite_eq_left hh]
  · rw [ite_eq_right hh]
    have hlt : t+b-A.value k σ < O.value k σ := by
      change ¬ F.value k σ ≤ t + b at hh
      have h := lt_of_not_ge hh
      rw [hSum] at h
      linarith
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hlt
    have hOutside : O.value k σ ∈ Ioi (q:ℝ) := hq'
    have hActive : A.value k σ ∉ Iic (t-(q:ℝ)+b) := by
      change ¬ A.value k σ ≤ t - (q : ℝ) + b
      exact not_le.mpr (by linarith only [hq])
    have hZero := hRead q σ
    rw [hAfter q, ite_eq_right hActive, hQ q σ, ite_eq_left hOutside] at hZero
    exact hZero.symm

end QG.Scalar.Dynamics.Radiation
