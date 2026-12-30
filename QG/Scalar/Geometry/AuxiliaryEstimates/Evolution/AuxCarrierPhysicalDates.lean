import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCoordinateJets
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierWholeSpacePrices
import QG.Canonical.Slab

/-! The glued solution at the original entrance date and laboratory wait. -/

noncomputable section
open Filter Matrix Set QG.ScalarModel QG.Canonical
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Gauge

open private shiftOf_differentiableAt from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutConstraintTrace

private theorem d4_translate (f : Function4) (a p : Four) (k : Index) :
    d4 (fun q => f (q+a)) k p = d4 f k (p+a) := by
  unfold d4
  rw [fderiv_comp_add_right]

/-- The same field parametrized with laboratory entrance time `-1`. -/
def carrierAtPhysicalDates (F : Development) : Development :=
  (fun p => F.1 (p + (1,0)), fun p => F.2 (p + (1,0)))

private theorem metricD_physicalDates (F : Development) (p : Four) (k i j : Index) :
    d4 (fun q => (carrierAtPhysicalDates F).1 q i j) k p =
      d4 (fun q => F.1 q i j) k (p+(1,0)) :=
  d4_translate (fun q => F.1 q i j) (1,0) p k

private theorem connection_physicalDates (F : Development) (p : Four) (a i j : Index) :
    connection (carrierAtPhysicalDates F).1 p a i j = connection F.1 (p+(1,0)) a i j := by
  simp only [connection,metricD_physicalDates]
  rfl

private theorem stress_physicalDates (F : Development) (p : Four) :
    stress (carrierAtPhysicalDates F).1 (carrierAtPhysicalDates F).2 p =
      stress F.1 F.2 (p+(1,0)) := by
  simp only [stress,carrierAtPhysicalDates,d4_translate]

private theorem riemann_physicalDates (F : Development) (p : Four) (a b i j : Index) :
    riemann (carrierAtPhysicalDates F).1 p a b i j = riemann F.1 (p+(1,0)) a b i j := by
  have hConn (a i j : Index) : (fun q => connection (carrierAtPhysicalDates F).1 q a i j) =
      fun q => connection F.1 (q+(1,0)) a i j := funext fun q => connection_physicalDates F q a i j
  have hConnD (a i j k : Index) :
      d4 (fun q => connection (carrierAtPhysicalDates F).1 q a i j) k p =
        d4 (fun q => connection F.1 q a i j) k (p+(1,0)) :=
    (congrArg (fun f => d4 f k p) (hConn a i j)).trans
      (d4_translate (fun q => connection F.1 q a i j) (1,0) p k)
  unfold riemann
  rw [hConnD, hConnD]
  simp only [connection_physicalDates]

private theorem box_physicalDates (F : Development) (p : Four) :
    box (carrierAtPhysicalDates F).1 (carrierAtPhysicalDates F).2 p =
      box F.1 F.2 (p+(1,0)) := by
  have hφ (i : Index) : d4 (carrierAtPhysicalDates F).2 i = fun q => d4 F.2 i (q+(1,0)) :=
    funext fun q => d4_translate F.2 (1,0) q i
  have hScalarD (i j : Index) :
      d4 (d4 (carrierAtPhysicalDates F).2 j) i p = d4 (d4 F.2 j) i (p+(1,0)) :=
    (congrArg (fun f => d4 f i p) (hφ j)).trans (d4_translate (d4 F.2 j) (1,0) p i)
  unfold box
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hScalarD]
  simp only [connection_physicalDates, hφ]
  rfl

private theorem fieldEq_physicalDates (c : Constants) (F : Development) (p : Four) :
    fieldEq c (carrierAtPhysicalDates F).1 (carrierAtPhysicalDates F).2 p =
      fieldEq c F.1 F.2 (p+(1,0)) := by
  have hRicci : ricci (carrierAtPhysicalDates F).1 p = ricci F.1 (p+(1,0)) := by
    simp only [ricci, riemann_physicalDates]
  simp only [ScalarModel.fieldEq, ein, hRicci, stress_physicalDates, box_physicalDates]
  rfl

private theorem waveGauge_physicalDates (F : Development) (p : Four) :
    waveGauge (carrierAtPhysicalDates F).1 p ↔ waveGauge F.1 (p+(1,0)) := by
  simp only [waveGauge,connection_physicalDates]
  rfl

/-- The first wait uses the actual laboratory dates, on both sides of the
entrance at minus one. -/
theorem globalSlab_carrierAtPhysicalDates {c : Constants} {F : Development} {ρ S B ε : ℝ}
    (h : Lab.GlobalSlab c F (Ioo (-ρ) ρ) S B ε) (hρ : 6 < ρ) :
    Lab.GlobalSlab c (carrierAtPhysicalDates F) (Icc (-2) 5) S B ε := by
  intro p hp
  have ht : (p+(1,0)).1 ∈ Ioo (-ρ) ρ := by
    change -ρ < p.1+1 ∧ p.1+1 < ρ
    exact ⟨by linarith [hp.1],by linarith [hp.2]⟩
  obtain ⟨hEq,hGauge,hPos,hDet,hN,hShift,hRates,hCone⟩ := h (p+(1,0)) ht
  refine ⟨(fieldEq_physicalDates c F p).trans hEq,(waveGauge_physicalDates F p).mpr hGauge,
    hPos,hDet,hN,hShift,fun i j => ?_,hCone⟩
  obtain ⟨hg,hσ,hD⟩ := hRates i j
  exact ⟨hg,by rw [stress_physicalDates]; exact hσ,
    fun k => by rw [metricD_physicalDates]; exact hD k⟩

/-- Shifting the glued carrier preserves the entire first jet on the
literal entrance slice. -/
theorem CarrierWholeSpaceSlab.physicalDates_entrance {c : Constants} {ρ : ℝ}
    {E F : ℝ → Development} (h : CarrierWholeSpaceSlab c ρ E F) (θ : ℝ) (x : Space3) :
    CarrierCauchyJetEq (carrierAtPhysicalDates (F θ)) (E θ) (-1,x) (-1,x) := by
  have hp : ((-1,x) : Four) + (1,0) = (0,x) := by
    ext <;> simp
  obtain ⟨hg,hφ,hgD,hφD⟩ := h.entrance θ x
  refine ⟨?_,?_,fun k => Matrix.ext fun i j => ?_,fun k => ?_⟩
  · simpa only [carrierAtPhysicalDates,hp] using hg
  · simpa only [carrierAtPhysicalDates,hp] using hφ
  · simpa only [matrixD_apply,metricD_physicalDates,hp] using
      congrArg (fun g : Tensor => g i j) (hgD k)
  · simpa only [carrierAtPhysicalDates,d4_translate,hp] using hφD k

private theorem CarrierWholeSpaceSlab.physicalDates_metricJet {c : Constants} {Q ρ : ℝ}
    {d : CarrierData} {a : ℝ → Aux} {E : CarrierEntranceSlice c Q d a} {F : ℝ → Development}
    (h : CarrierWholeSpaceSlab c ρ E.development F) (hρ : 0 < ρ) (θ : ℝ) (x : Space3) :
    let G := (carrierAtPhysicalDates (F θ)).1
    let Z := (E.development θ).1
    G (-1,x) = Z (-1,x) ∧
    (∀ k i j : Index, d4 (fun p => G p i j) k (-1,x) = d4 (fun p => Z p i j) k (-1,x)) ∧
    (∀ i k : Axis, d4 (fun p => shiftOf (G p) i) k.succ (-1,x) =
      d4 (fun p => shiftOf (Z p) i) k.succ (-1,x)) := by
  let G := carrierAtPhysicalDates (F θ)
  let Z := E.development θ
  obtain ⟨hg,_,hgD,_⟩ := h.physicalDates_entrance θ x
  have hgEntry (k i j : Index) :
      d4 (fun p => G.1 p i j) k (-1,x) = d4 (fun p => Z.1 p i j) k (-1,x) := by
    simpa only [matrixD_apply] using congrArg (fun g : Tensor => g i j) (hgD k)
  have h0 : (0,x) ∈ carrierSignedSlab ρ := ⟨⟨neg_lt_zero.mpr hρ,hρ⟩,mem_univ _⟩
  have hT : ((-1,x) : Four) + (1,0) = (0,x) := by ext <;> simp
  have hG (i j : Index) : ContDiffAt ℝ 1 (fun p => G.1 p i j) (-1,x) := by
    have hAt := (h.metric_three θ i j).contDiffAt
      ((isOpen_carrierSignedSlab ρ).mem_nhds h0)
    have ht : ContDiffAt ℝ 1 (fun p : Four => p + (1,0)) (-1,x) :=
      (contDiff_id.add contDiff_const).contDiffAt
    rw [← hT] at hAt
    exact (hAt.of_le (by decide)).comp (-1,x) ht
  have hPos : (spatialBlock (G.1 (-1,x))).PosDef := by
    change (spatialBlock ((F θ).1 (((-1,x) : Four) + (1,0)))).PosDef
    rw [hT]
    exact (h.adm θ (0,x) h0).1
  have hShift (i k : Axis) :
      d4 (fun p => shiftOf (G.1 p) i) k.succ (-1,x) =
        d4 (fun p => shiftOf (Z.1 p) i) k.succ (-1,x) := by
    have hZ (i j : Index) : ContDiffAt ℝ 1 (fun p => Z.1 p i j) (-1,x) :=
      ((E.slice θ).metricSmooth i j).contDiffAt.of_le (by decide)
    rw [d4_space (shiftOf_differentiableAt hG hPos i),
      d4_space (shiftOf_differentiableAt hZ (hg ▸ hPos) i)]
    have he : (fun r => shiftOf (G.1 (-1,r)) i) = (fun r => shiftOf (Z.1 (-1,r)) i) :=
      funext fun r => congrArg (fun g : Tensor => shiftOf g i) (h.physicalDates_entrance θ r).1
    exact congrArg (fun f => partialD f k x) he
  exact ⟨hg,hgEntry,hShift⟩

/-- The shifted development realizes the original spatial Cauchy fields and
the original scalar and metric normal rates. -/
theorem CarrierWholeSpaceSlab.physicalDates_developsFrom {c : Constants} {Q ρ : ℝ}
    {d : CarrierData} {a : ℝ → Aux} {E : CarrierEntranceSlice c Q d a} {F : ℝ → Development}
    (h : CarrierWholeSpaceSlab c ρ E.development F) (hρ : 0 < ρ) (θ : ℝ) :
    developsFrom (carrierAtPhysicalDates (F θ)) (-1) c (E.amplitude θ) (a θ) := by
  let G := carrierAtPhysicalDates (F θ)
  let Z := E.development θ
  change developsFrom G (-1) c (E.amplitude θ) (a θ)
  intro x
  obtain ⟨hg,hgEntry,hShift⟩ := h.physicalDates_metricJet hρ θ x
  obtain ⟨_,hφ,_,hφD⟩ := h.physicalDates_entrance θ x
  change G.1 (-1,x) = Z.1 (-1,x) at hg
  change ∀ k i j, d4 (fun p => G.1 p i j) k (-1,x) = d4 (fun p => Z.1 p i j) k (-1,x) at hgEntry
  change ∀ i k : Axis, d4 (fun p => shiftOf (G.1 p) i) k.succ (-1,x) =
    d4 (fun p => shiftOf (Z.1 p) i) k.succ (-1,x) at hShift
  change G.2 (-1,x) = Z.2 (-1,x) at hφ
  change ∀ k, d4 G.2 k (-1,x) = d4 Z.2 k (-1,x) at hφD
  simp only [hg,hφ,hφD,hgEntry,hShift]
  exact (E.slice θ).develops x

/-- The ADM charge of the original constrained slice is the entrance
charge of the glued physical first wait. -/
theorem CarrierWholeSpaceSlab.physicalDates_endCharge {c : Constants} {Q ρ : ℝ}
    {d : CarrierData} {a : ℝ → Aux} {E : CarrierEntranceSlice c Q d a} {F : ℝ → Development}
    (h : CarrierWholeSpaceSlab c ρ E.development F) (hρ : 0 < ρ) (θ : ℝ) (p : Four) :
    Lab.EndCharge c (carrierAtPhysicalDates (F θ)) (-1) p ↔
      Lab.EndCharge c (E.development θ) (-1) p := by
  let G := carrierAtPhysicalDates (F θ)
  let Z := E.development θ
  have hMetric : Lab.sliceMetric G (-1) = Lab.sliceMetric Z (-1) :=
    funext fun x => congrArg spatialBlock (h.physicalDates_entrance θ x).1
  have hMom : Lab.sliceMomentum c G (-1) = Lab.sliceMomentum c Z (-1) := by
    funext x
    obtain ⟨hg,hgEntry,hShift⟩ := h.physicalDates_metricJet hρ θ x
    change G.1 (-1,x) = Z.1 (-1,x) at hg
    change ∀ k i j, d4 (fun p => G.1 p i j) k (-1,x) = d4 (fun p => Z.1 p i j) k (-1,x) at hgEntry
    change ∀ i k : Axis, d4 (fun p => shiftOf (G.1 p) i) k.succ (-1,x) =
      d4 (fun p => shiftOf (Z.1 p) i) k.succ (-1,x) at hShift
    change densitized c G.1 (-1,x) = densitized c Z.1 (-1,x)
    have hK : Kslice G.1 (-1,x) = Kslice Z.1 (-1,x) := by
      simp only [Kslice,hg,hgEntry,hShift]
    simp only [densitized,hg,hK]
  change Lab.EndCharge c G (-1) p ↔ Lab.EndCharge c Z (-1) p
  simp only [Lab.EndCharge,hMetric,hMom]

/-- Actual first-wait fields for every admitted carrier. The phasewise
constrained entrance and all its first-jet readouts belong to this wait. -/
theorem eventually_exists_carrierFirstWait_withEntrance_andJetCap (c : Constants) {B η δ : ℝ} (hB : 0 ≤ B)
    (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1) :
    ∃ B' ≥ 0, ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q →
      Q ≤ S * Real.log S ^ (1/20 : ℝ) → ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a : ℝ → Aux) (E : CarrierEntranceSlice c Q d a) (Z : ℝ → Development),
        auxPrice Q 12 a (B' * weakScale S ^ 2) ∧ CarrierEntranceGraph Q S B' a ∧
        S ^ (-1 + δ) < 1 ∧
        (∃ D ≥ (0 : ℝ), ∀ θ : ℝ, ∀ p : Four, p.1 ∈ Icc (-2) 5 →
          ∀ (j : ReducedComponent) (L : List Index), L ≠ [] → L.length ≤ 2 →
            ‖exteriorD4Word L (carrierField (Z θ) j) p‖ ≤ D) ∧
        ∀ θ,
          Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B' (S ^ (-1 + δ)) ∧
          developsFrom (Z θ) (-1) c (E.amplitude θ) (a θ) ∧
          (∀ x, CarrierCauchyJetEq (Z θ) (E.development θ) (-1,x) (-1,x)) ∧
          ∀ p, Lab.EndCharge c (Z θ) (-1) p ↔ Lab.EndCharge c (E.development θ) (-1) p := by
  obtain ⟨P⟩ := exists_reducedTaylorData c
  obtain ⟨M⟩ := exists_reducedMassTaylor
  obtain ⟨_,_,_,B',hB',hWait⟩ := eventually_exists_carrierWholeSpaceGlobalSlab c P M hB
    (ρ := 7) (T := 8) (by norm_num) (by norm_num) hη hηδ hδ
  refine ⟨B',hB',?_⟩
  filter_upwards [hWait,eventually_gt_atTop (1 : ℝ)] with S h hS
  intro Q hSQ hQ d hd
  obtain ⟨a,E,F,_,hAux,hGraph,hF,_,⟨D,hD,hJet⟩,hSlab⟩ := h Q hSQ hQ d hd
  refine ⟨a,E,fun θ => carrierAtPhysicalDates (F θ),hAux,hGraph,
    Real.rpow_lt_one_of_one_lt_of_neg hS (by linarith),⟨D,hD,?_⟩,fun θ =>
      ⟨globalSlab_carrierAtPhysicalDates (hSlab θ) (by norm_num),
        hF.physicalDates_developsFrom (by norm_num) θ,hF.physicalDates_entrance θ,
        hF.physicalDates_endCharge (by norm_num) θ⟩⟩
  intro θ p hp j L hL hLen
  have hTranslate : carrierField (carrierAtPhysicalDates (F θ)) j =
      fun q => carrierField (F θ) j (((1,0) : Four) + (1 : ℝ) • q) := by
    funext q
    cases j <;> simp [carrierField,carrierAtPhysicalDates,add_comm]
  rw [hTranslate,exteriorD4Word_affine _ one_ne_zero,one_pow,one_mul]
  exact hJet θ _ ⟨⟨by simpa using (show -7 < (1 : ℝ) + p.1 by linarith [hp.1]),
      by simpa using (show (1 : ℝ) + p.1 < 7 by linarith [hp.2])⟩,mem_univ _⟩ j L hL (hLen.trans (by decide))

/-- First-wait fields and their exact constrained entrance. -/
theorem eventually_exists_carrierFirstWait_withEntrance (c : Constants) {B η δ : ℝ} (hB : 0 ≤ B)
    (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1) :
    ∃ B' ≥ 0, ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q →
      Q ≤ S * Real.log S ^ (1/20 : ℝ) → ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a : ℝ → Aux) (E : CarrierEntranceSlice c Q d a) (Z : ℝ → Development),
        auxPrice Q 12 a (B' * weakScale S ^ 2) ∧ CarrierEntranceGraph Q S B' a ∧
        S ^ (-1 + δ) < 1 ∧ ∀ θ,
          Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B' (S ^ (-1 + δ)) ∧
          developsFrom (Z θ) (-1) c (E.amplitude θ) (a θ) ∧
          (∀ x, CarrierCauchyJetEq (Z θ) (E.development θ) (-1,x) (-1,x)) ∧
          ∀ p, Lab.EndCharge c (Z θ) (-1) p ↔ Lab.EndCharge c (E.development θ) (-1) p := by
  obtain ⟨B',hB',h⟩ := eventually_exists_carrierFirstWait_withEntrance_andJetCap c hB hη hηδ hδ
  refine ⟨B',hB',h.mono fun _ hS Q hSQ hQ d hd => ?_⟩
  obtain ⟨a,E,Z,hAux,hGraph,hSmall,_,hWait⟩ := hS Q hSQ hQ d hd
  exact ⟨a,E,Z,hAux,hGraph,hSmall,hWait⟩

/-- The glued development at the physical first-wait dates. -/
theorem eventually_exists_carrierFirstWait (c : Constants) {B η δ : ℝ} (hB : 0 ≤ B)
    (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1) :
    ∃ B' ≥ 0, ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, S ≤ Q →
      Q ≤ S * Real.log S ^ (1/20 : ℝ) → ∀ d : CarrierData, CarrierInput S Q B d →
      ∃ (a : ℝ → Aux) (E : CarrierEntranceSlice c Q d a) (Z : ℝ → Development),
        ∀ θ,
          Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B' (S ^ (-1 + δ)) ∧
          developsFrom (Z θ) (-1) c (E.amplitude θ) (a θ) ∧
          ∀ x, CarrierCauchyJetEq (Z θ) (E.development θ) (-1,x) (-1,x) := by
  obtain ⟨B',hB',h⟩ := eventually_exists_carrierFirstWait_withEntrance c hB hη hηδ hδ
  exact ⟨B',hB',h.mono fun _ hS Q hSQ hQ d hd => by
    obtain ⟨a,E,Z,_,_,_,hWait⟩ := hS Q hSQ hQ d hd
    exact ⟨a,E,Z,fun θ => ⟨(hWait θ).1,(hWait θ).2.1,(hWait θ).2.2.1⟩⟩⟩

end QG.Scalar.Geometry.AuxiliaryPrice
