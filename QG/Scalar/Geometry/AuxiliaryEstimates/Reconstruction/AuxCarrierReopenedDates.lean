import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalDates
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferDevelopment
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferEntranceCharge

/-! Return the signed restarted development to its physical offer date. -/

noncomputable section
open Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Gauge

open private d4_translate from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalDates

/-- The elapsed date becomes physical date (t+s). -/
def carrierReopenedAtDate (t : ℝ) (F : Development) : Development :=
  (fun p => F.1 (p + (-t,0)), fun p => F.2 (p + (-t,0)))

private theorem carrierReopenedAtDate_time (t : ℝ) (x : Space3) :
    ((t,x) : Four) + (-t,0) = (0,x) := by simp

private theorem carrierReopenedAtDate_jet (t : ℝ) (F : Development) (p : Four) :
    CarrierCauchyJetEq (carrierReopenedAtDate t F) F p (p+(-t,0)) := by
  refine ⟨rfl,rfl,fun k => Matrix.ext fun i j => ?_, fun k => ?_⟩
  · simp only [matrixD_apply,carrierReopenedAtDate]
    exact d4_translate (fun q => F.1 q i j) (-t,0) p k
  · exact d4_translate F.2 (-t,0) p k

private theorem carrierReopenedAtDate_connection (t : ℝ) (F : Development) (p : Four) (a i j : Index) :
    connection (carrierReopenedAtDate t F).1 p a i j = connection F.1 (p+(-t,0)) a i j := by
  have hD (k i j : Index) := d4_translate (fun q => F.1 q i j) (-t,0) p k
  simp only [connection,carrierReopenedAtDate,hD]

theorem carrierReopenedAtDate_stress (t : ℝ) (F : Development) (p : Four) :
    stress (carrierReopenedAtDate t F).1 (carrierReopenedAtDate t F).2 p =
      stress F.1 F.2 (p+(-t,0)) := by
  simp only [stress,carrierReopenedAtDate,d4_translate]

theorem carrierReopenedAtDate_fieldEq (c : Constants) (t : ℝ) (F : Development) (p : Four) :
    fieldEq c (carrierReopenedAtDate t F).1 (carrierReopenedAtDate t F).2 p =
      fieldEq c F.1 F.2 (p+(-t,0)) := by
  have hRicci : ricci (carrierReopenedAtDate t F).1 p = ricci F.1 (p+(-t,0)) := by
    have hConn (a i j : Index) : (fun q => connection (carrierReopenedAtDate t F).1 q a i j) =
        fun q => connection F.1 (q+(-t,0)) a i j :=
      funext fun q => carrierReopenedAtDate_connection t F q a i j
    have hConnD (a i j k : Index) :
        d4 (fun q => connection (carrierReopenedAtDate t F).1 q a i j) k p =
          d4 (fun q => connection F.1 q a i j) k (p+(-t,0)) :=
      (congrArg (fun f => d4 f k p) (hConn a i j)).trans (d4_translate (fun q => connection F.1 q a i j) (-t,0) p k)
    have hRiemann (a b i j : Index) :
        riemann (carrierReopenedAtDate t F).1 p a b i j = riemann F.1 (p+(-t,0)) a b i j := by
      unfold riemann
      rw [hConnD,hConnD]
      simp only [carrierReopenedAtDate_connection]
    simp only [ricci,hRiemann]
  have hBox : box (carrierReopenedAtDate t F).1 (carrierReopenedAtDate t F).2 p =
      box F.1 F.2 (p+(-t,0)) := by
    have hφ (i : Index) : d4 (carrierReopenedAtDate t F).2 i = fun q => d4 F.2 i (q+(-t,0)) :=
      funext fun q => d4_translate F.2 (-t,0) q i
    have hD (i j : Index) :
        d4 (d4 (carrierReopenedAtDate t F).2 j) i p = d4 (d4 F.2 j) i (p+(-t,0)) := by
      rw [hφ,d4_translate]
    unfold box
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hD]
    simp only [hφ,carrierReopenedAtDate_connection]
    rfl
  simp only [ScalarModel.fieldEq,ein,hRicci,hBox,carrierReopenedAtDate_stress]
  rfl

/-- The elapsed weak slab with radius beyond seven covers all physical
dates from an admitted offer through the end of the second wait. -/
theorem carrierReopenedAtDate_globalSlab {c : Constants} {F : Development}
    {ρ S B e t : ℝ} (hρ : 7 < ρ) (ht : t ∈ Icc (-2 : ℝ) 5)
    (h : Lab.GlobalSlab c F (Ioo (-ρ) ρ) S B e) :
    Lab.GlobalSlab c (carrierReopenedAtDate t F) (Icc t 5) S B e := by
  intro p hp
  have hTime : (p+(-t,0)).1 ∈ Ioo (-ρ) ρ := by
    change -ρ < p.1 + -t ∧ p.1 + -t < ρ
    exact ⟨by linarith [hp.1],by linarith [hp.2,ht.1]⟩
  obtain ⟨hEq,hGauge,hPos,hDet,hLapse,hShift,hRates,hCone⟩ := h (p+(-t,0)) hTime
  have hG : waveGauge (carrierReopenedAtDate t F).1 p := by
    simp only [waveGauge,carrierReopenedAtDate_connection]
    exact hGauge
  refine ⟨(carrierReopenedAtDate_fieldEq c t F p).trans hEq, hG,
    hPos,hDet,hLapse,hShift,?_,hCone⟩
  intro i j
  obtain ⟨hMetric,hStress,hDeriv⟩ := hRates i j
  refine ⟨hMetric,by rw [carrierReopenedAtDate_stress]; exact hStress,fun k => ?_⟩
  change |d4 (fun q => F.1 (q+(-t,0)) i j) k p| ≤ B * weakScale S
  rw [d4_translate (fun q => F.1 q i j) (-t,0) p k]
  exact hDeriv k

private theorem carrierReopenedAtDate_Kslice (t : ℝ) (F : Development) (p : Four) :
    Kslice (carrierReopenedAtDate t F).1 p = Kslice F.1 (p+(-t,0)) := by
  have hg (k i j : Index) :
      d4 (fun q => (carrierReopenedAtDate t F).1 q i j) k p =
        d4 (fun q => F.1 q i j) k (p+(-t,0)) :=
    d4_translate (fun q => F.1 q i j) (-t,0) p k
  have hV (k : Index) (i : Axis) :
      d4 (fun q => shiftOf ((carrierReopenedAtDate t F).1 q) i) k p =
        d4 (fun q => shiftOf (F.1 q) i) k (p+(-t,0)) :=
    d4_translate (fun q => shiftOf (F.1 q) i) (-t,0) p k
  simp only [Kslice,hg,hV]
  rfl

private theorem carrierReopenedAtDate_momentum (c : Constants) (t : ℝ) (F : Development) (s : ℝ) :
    Lab.sliceMomentum c (carrierReopenedAtDate t F) s = Lab.sliceMomentum c F (s-t) := by
  funext x
  have hP : ((s,x) : Four) + (-t,0) = (s-t,x) := by simp [sub_eq_add_neg]
  unfold Lab.sliceMomentum densitized
  rw [carrierReopenedAtDate_Kslice,hP]
  simp only [carrierReopenedAtDate,hP]

private theorem carrierReopenedAtDate_scalarPi (t : ℝ) (F : Development) (p : Four) :
    scalarPi (carrierReopenedAtDate t F) p = scalarPi F (p+(-t,0)) := by
  simp only [scalarPi,carrierReopenedAtDate,d4_translate]

/-- The elapsed flight has exactly the same ADM four-vector after shifting
the dates. Its spatial end profiles are equal on the corresponding slices. -/
theorem carrierReopenedAtDate_flight {c : Constants} {F : Development}
    {I J : Set ℝ} {t : ℝ} {q : Four} (h : Lab.Flight c F I q) (hJ : ∀ s ∈ J, s-t ∈ I) :
    Lab.Flight c (carrierReopenedAtDate t F) J q := by
  have hTime (p : Four) (hp : p.1 ∈ J) : (p+(-t,0)).1 ∈ I := by
    simpa only [Prod.fst_add,sub_eq_add_neg] using hJ p.1 hp
  have hP (s : ℝ) (x : Space3) : ((s,x) : Four) + (-t,0) = (s-t,x) := by simp [sub_eq_add_neg]
  have hDiff (n : ℕ) (p : Four) : ContDiffAt ℝ n (fun z : Four => z+(-t,0)) p :=
    (contDiff_id.add contDiff_const).contDiffAt
  refine
    { metric := fun p hp i j n => by
        change ContDiffAt ℝ n ((fun y => F.1 y i j) ∘ fun z : Four => z+(-t,0)) p
        exact (h.metric _ (hTime p hp) i j n).comp p (hDiff n p)
      scalar := fun p hp n => by
        change ContDiffAt ℝ n (F.2 ∘ fun z : Four => z+(-t,0)) p
        exact (h.scalar _ (hTime p hp) n).comp p (hDiff n p)
      signature := fun p hp => h.signature _ (hTime p hp)
      equations := fun p hp => (carrierReopenedAtDate_fieldEq c t F p).trans (h.equations _ (hTime p hp))
      harmonic := fun p hp => ?_
      endMetric := fun s hs i j => ?_
      endMomentum := fun s hs i j => ?_
      matter := fun s hs => ?_
      conserved := fun s hs => ?_ }
  · simp only [waveGauge,carrierReopenedAtDate_connection]
    exact h.harmonic _ (hTime p hp)
  · simpa only [carrierReopenedAtDate,hP] using h.endMetric (s-t) (hJ s hs) i j
  · rw [carrierReopenedAtDate_momentum]
    exact h.endMomentum (s-t) (hJ s hs) i j
  · refine ⟨?_,?_⟩
    · simpa only [carrierReopenedAtDate,hP] using (h.matter (s-t) (hJ s hs)).1
    · simpa only [carrierReopenedAtDate_scalarPi,hP] using (h.matter (s-t) (hJ s hs)).2
  · have hMetric : Lab.sliceMetric (carrierReopenedAtDate t F) s = Lab.sliceMetric F (s-t) :=
      funext fun x => congrArg (fun z => spatialBlock (F.1 z)) (hP s x)
    simpa only [Lab.EndCharge,hMetric,carrierReopenedAtDate_momentum] using
      h.conserved (s-t) (hJ s hs)

/-- The chart translation transfers the exact Cauchy jet to the physical
offer date. The old harmonic development and the generator's gauge
equalities then give the canonical restart relation. -/
theorem CarrierWholeSpaceSlab.reopened_at_physicalDate
    {c : Constants} {S Q ξ ρ₀ ρ t : ℝ} {v : CarrierData}
    {E₀ G F : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞}
    (E : CarrierReopenedFourierEntrance c Q t (-1) v
      (fun θ => carrierCanonicalDevelopment (G θ)) a B W)
    (hOld : CarrierWholeSpaceSlab c ρ₀ E₀ G) (ht : t+1 ∈ Ioo (-ρ₀) ρ₀)
    (hv : RestartInput S ξ v) (hρ : 0 < ρ)
    (hNew : CarrierWholeSpaceSlab c ρ E.extension F)
    (θ : ℝ)
    (hReg : RegularOfferDensity c (reopenedOfferValues c v (carrierCanonicalDevelopment (G θ)) t (a θ))
      (reopenedOfferRates c v (carrierCanonicalDevelopment (G θ)) t (a θ))
      (reopenedOfferScalar v (carrierCanonicalDevelopment (G θ)) t))
    (hGauge : let Z := carrierCanonicalDevelopment (G θ)
      OfferGeneratorGaugeRatesEqual
        (offerGenerator c (fun x => offerDensityValues Z (t,x))
          (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x)))
        (offerGenerator c (reopenedOfferValues c v Z t (a θ))
          (reopenedOfferRates c v Z t (a θ)) (reopenedOfferScalar v Z t))) :
    Reopened c v (carrierCanonicalDevelopment (G θ)) (carrierReopenedAtDate t (F θ)) t (a θ) ∧
      ∀ p, Lab.EndCharge c (E.extension θ) (-1) p →
        Lab.EndCharge c (carrierReopenedAtDate t (F θ)) t p := by
  let u : Four → Four := fun p => p + (-t,0)
  let J := u ⁻¹' carrierSignedSlab ρ
  have hu : ContDiff ℝ 3 u := contDiff_id.add contDiff_const
  have hJ : IsOpen J := (isOpen_carrierSignedSlab ρ).preimage hu.continuous
  have hx (x : Space3) : (t,x) ∈ J := by
    change u (t,x) ∈ carrierSignedSlab ρ
    rw [show u (t,x) = (0,x) from carrierReopenedAtDate_time t x]
    exact ⟨⟨by linarith,hρ⟩,mem_univ _⟩
  have hg (i j : Index) : ContDiffOn ℝ 3 (fun p => (carrierReopenedAtDate t (F θ)).1 p i j) J :=
    (hNew.metric_three θ i j).comp hu.contDiffOn fun _ h => h
  have hφ : ContDiffOn ℝ 3 (carrierReopenedAtDate t (F θ)).2 J :=
    (hNew.scalar_three θ).comp hu.contDiffOn fun _ h => h
  have hADM (p : Four) (hp : p ∈ J) : CarrierADMPrice ((carrierReopenedAtDate t (F θ)).1 p) :=
    hNew.adm θ (u p) hp
  have hEq (x : Space3) : fieldEq c (carrierReopenedAtDate t (F θ)).1
      (carrierReopenedAtDate t (F θ)).2 (t,x) = 0 :=
    (carrierReopenedAtDate_fieldEq c t (F θ) (t,x)).trans (hNew.equation θ _ (hx x))
  have hJet (x : Space3) : CarrierCauchyJetEq (carrierReopenedAtDate t (F θ))
      (E.extension θ) (t,x) (-1,x) := by
    have h := carrierReopenedAtDate_jet t (F θ) (t,x)
    rw [carrierReopenedAtDate_time] at h
    exact h.trans (hNew.entrance θ x)
  refine ⟨E.reopened_of_matchingJet hOld ht hv hJ hg hφ hADM hx hEq hJet hReg hGauge, ?_⟩
  intro p hp
  exact E.endCharge_of_matchingJet hReg
    (fun x i j => ((hg i j).contDiffAt (hJ.mem_nhds (hx x))).of_le (by decide)) hJet hp

end QG.Scalar.Geometry.AuxiliaryPrice
