import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutEinsteinCone
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxReducedDifferenceCone

/-! The translated physical carrier developments glue on their signed cones. -/

noncomputable section
open Filter Matrix Metric Set QG.ScalarModel QG.Canonical
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Gauge QG.Scalar.Fields

open private d4_eventuallyEq_of_germ reduced_of_metric_germ from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutConstraintTrace
open private waveGauge_metric_germ from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutEinsteinCone

/-- The entire open signed comparison interval crossed with physical space. -/
def carrierSignedSlab (ρ : ℝ) : Set Four :=
  Ioo (-ρ) ρ ×ˢ (univ : Set Space3)

/-- The vertices whose closed comparison cylinders fit inside the entrance buffer. -/
def carrierConeRegion (ρ R : ℝ) (o : Space3) : Set Four :=
  {p ∈ carrierSignedSlab ρ | dist p.2 o + 5 * (1 + |p.1|) < R}

theorem isOpen_carrierSignedSlab (ρ : ℝ) : IsOpen (carrierSignedSlab ρ) :=
  isOpen_Ioo.prod isOpen_univ

theorem isOpen_carrierConeRegion (ρ R : ℝ) (o : Space3) : IsOpen (carrierConeRegion ρ R o) :=
  (isOpen_carrierSignedSlab ρ).inter (isOpen_lt ((continuous_snd.dist continuous_const).add
    (continuous_const.mul (continuous_const.add continuous_fst.abs))) continuous_const)

/-- Equality of the complete coordinate first jets at the indicated dates. -/
def CarrierCauchyJetEq (F G : Development) (p q : Four) : Prop :=
  F.1 p = G.1 q ∧ F.2 p = G.2 q ∧
    (∀ a, matrixD F.1 a p = matrixD G.1 a q) ∧ (∀ a, d4 F.2 a p = d4 G.2 a q)

theorem CarrierCauchyJetEq.symm {F G : Development} {p q : Four}
    (h : CarrierCauchyJetEq F G p q) : CarrierCauchyJetEq G F q p :=
  ⟨h.1.symm, h.2.1.symm, fun a => (h.2.2.1 a).symm, fun a => (h.2.2.2 a).symm⟩

theorem CarrierCauchyJetEq.trans {F G H : Development} {p q r : Four}
    (h : CarrierCauchyJetEq F G p q) (h' : CarrierCauchyJetEq G H q r) :
    CarrierCauchyJetEq F H p r :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, fun a => (h.2.2.1 a).trans (h'.2.2.1 a),
    fun a => (h.2.2.2 a).trans (h'.2.2.2 a)⟩

theorem CarrierCauchyJetEq.of_germs {F G : Development} {p : Four}
    (hg : F.1 =ᶠ[𝓝 p] G.1) (hφ : F.2 =ᶠ[𝓝 p] G.2) : CarrierCauchyJetEq F G p p := by
  refine ⟨hg.eq_of_nhds, hφ.eq_of_nhds, fun a => Matrix.ext fun i j => ?_,
    fun a => (d4_eventuallyEq_of_germ hφ a).eq_of_nhds⟩
  rw [matrixD_apply, matrixD_apply]
  exact (d4_eventuallyEq_of_germ (hg.fun_comp fun g => g i j) a).eq_of_nhds

/-- The pointwise ADM facts retained by the near-flat carrier bound. -/
def CarrierADMPrice (g : Tensor) : Prop :=
  let h := spatialBlock g
  let N := blockLapse g
  let V := shiftOf g
  h.PosDef ∧ 0 < N ∧ g = assemble h N V ∧ g.det < 0 ∧
    (∀ v : Space3, (fun j => v j) ∈ admVelocities h N V → ‖v‖ ≤ 5)

/-- Local uncut fields with the original entrance on their buffer and the
physical gauge on their signed cones. -/
structure CarrierConePatch (c : Constants) (ρ R : ℝ) (o : Space3)
    (E F : Development) : Prop where
  metric_three : ∀ i j, ContDiffOn ℝ 3 (fun p => F.1 p i j) (carrierSignedSlab ρ)
  scalar_three : ContDiffOn ℝ 3 F.2 (carrierSignedSlab ρ)
  reduced : ∀ p ∈ carrierSignedSlab ρ, ReducedEinsteinScalar c F.1 F.2 p
  adm : ∀ p ∈ carrierSignedSlab ρ, CarrierADMPrice (F.1 p)
  entrance : ∀ x ∈ ball o R, CarrierCauchyJetEq F E (0,x) (-1,x)
  harmonic : ∀ p ∈ carrierConeRegion ρ R o, waveGauge F.1 p

set_option maxHeartbeats 6500000 in
/-- On a strict overlap the same signed comparison cylinder is admissible
for both original developments. Uniqueness uses the first one's ADM speeds. -/
theorem CarrierConePatch.eq_at_overlap {c : Constants} {ρ R R' : ℝ} {o o' : Space3}
    {E F G : Development} (hρ : 0 < ρ) (hF : CarrierConePatch c ρ R o E F)
    (hG : CarrierConePatch c ρ R' o' E G) {p : Four}
    (hp : p ∈ carrierConeRegion ρ R o) (hp' : p ∈ carrierConeRegion ρ R' o') :
    F.1 p = G.1 p ∧ F.2 p = G.2 p := by
  let J := carrierSignedSlab ρ
  let h (q : Four) := spatialBlock (F.1 q)
  let N (q : Four) := blockLapse (F.1 q)
  let V (q : Four) := shiftOf (F.1 q)
  let g (q : Four) := assemble (h q) (N q) (V q)
  have hJ := isOpen_carrierSignedSlab ρ
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.mpr hρ, hρ⟩
  have hh (q : Four) (hq : q ∈ J) : (h q).PosDef := (hF.adm q hq).1
  have hn (q : Four) (hq : q ∈ J) : 0 < N q := (hF.adm q hq).2.1
  have he (q : Four) (hq : q ∈ J) : F.1 q = g q := (hF.adm q hq).2.2.1
  have hGerm (q : Four) (hq : q ∈ J) : F.1 =ᶠ[𝓝 q] g :=
    Filter.mem_of_superset (hJ.mem_nhds hq) fun w hw => he w hw
  have hMetric (i j : Index) : ContDiffOn ℝ 3 (fun q => g q i j) J :=
    (hF.metric_three i j).congr (fun q hq => congrArg (fun A : Tensor => A i j) (he q hq).symm)
  have hUnit (q : Four) (hq : q ∈ J) : IsUnit (g q).det :=
    isUnit_iff_ne_zero.mpr ((he q hq) ▸ (hF.adm q hq).2.2.2.1.ne)
  have hUnit' (q : Four) (hq : q ∈ J) : IsUnit (G.1 q).det :=
    isUnit_iff_ne_zero.mpr (hG.adm q hq).2.2.2.1.ne
  have hRed (q : Four) (hq : q ∈ J) : ReducedEinsteinScalar c g F.2 q :=
    reduced_of_metric_germ (hGerm q hq) (hF.reduced q hq)
  obtain ⟨hB,hN,hV⟩ := contDiffOn_admBlocks (n := 1)
    (fun i j => (hF.metric_three i j).of_le (by norm_num)) hh hn
  have hCone {T σ : ℝ} {x : Space3} (hT : 0 ≤ T) (hσ : σ = 1 ∨ σ = -1)
      (ht : σ * T ∈ Ioo (-ρ) ρ) (hx : dist x o + 5 * (1 + T) < R)
      (hx' : dist x o' + 5 * (1 + T) < R') :
      F.1 (σ * T,x) = G.1 (σ * T,x) ∧ F.2 (σ * T,x) = G.2 (σ * T,x) := by
    let K : Set Four := Icc (min 0 (σ * T + 0)) (max 0 (σ * T + 0)) ×ˢ
      closedBall x (5 * (1 + T))
    have hSub : K ⊆ J := by
      intro q hq
      refine ⟨⟨?_,?_⟩,mem_univ _⟩
      · exact (lt_min h0.1 (by simpa using ht.1)).trans_le hq.1.1
      · exact hq.1.2.trans_lt (max_lt h0.2 (by simpa using ht.2))
    have hJet (w : Space3) (hw : w ∈ closedBall x (5 * (1 + T))) :
        CarrierCauchyJetEq (g,F.2) G (0,w) (0,w) := by
      have hwF : w ∈ ball o R := mem_ball.mpr
        (calc
          dist w o ≤ dist w x + dist x o := dist_triangle _ _ _
          _ < R := by linarith [mem_closedBall.mp hw])
      have hwG : w ∈ ball o' R' := mem_ball.mpr
        (calc
          dist w o' ≤ dist w x + dist x o' := dist_triangle _ _ _
          _ < R' := by linarith [mem_closedBall.mp hw])
      have hFg : CarrierCauchyJetEq (g,F.2) F (0,w) (0,w) :=
        CarrierCauchyJetEq.of_germs (hGerm (0,w) ⟨h0,mem_univ _⟩).symm EventuallyEq.rfl
      exact hFg.trans ((hF.entrance w hwF).trans (hG.entrance w hwG).symm)
    have hSame := ReducedEinsteinScalar.eq_at_signedCone_of_firstJet
      (h := h) (N := N) (V := V) (k := G.1) (φ := F.2) (ψ := G.2)
      (S := J) (τ := 0) (L := 5) (y := x) hJ hh hB hN hV hn
      hF.scalar_three hG.scalar_three hT (by norm_num) hσ hSub
      (fun q hq => (hF.adm q (hSub hq)).2.2.2.2)
      hMetric hG.metric_three hUnit hUnit' hRed hG.reduced hJet
    exact ⟨(he (σ * T,x) ⟨ht,mem_univ _⟩).trans (by simpa only [add_zero] using hSame.1),
      by simpa only [add_zero] using hSame.2⟩
  rcases p with ⟨t,x⟩
  have ht : t ∈ Ioo (-ρ) ρ := hp.1.1
  have hx : dist x o + 5 * (1 + |t|) < R := hp.2
  have hx' : dist x o' + 5 * (1 + |t|) < R' := hp'.2
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at hx hx'
    simpa only [one_mul] using hCone h (Or.inl rfl) (by simpa only [one_mul] using ht) hx hx'
  · rw [abs_of_nonpos h] at hx hx'
    have het : -1 * (-t) = t := by ring
    simpa only [het] using hCone (neg_nonneg.mpr h) (Or.inr rfl) (het.symm ▸ ht) hx hx'

/-- A single physical field at every phase, with all properties on the
open signed slab and the original complete jet across the entrance plane. -/
structure CarrierWholeSpaceSlab (c : Constants) (ρ : ℝ) (E F : ℝ → Development) : Prop where
  metric_three : ∀ θ i j, ContDiffOn ℝ 3 (fun p => (F θ).1 p i j) (carrierSignedSlab ρ)
  scalar_three : ∀ θ, ContDiffOn ℝ 3 (F θ).2 (carrierSignedSlab ρ)
  reduced : ∀ θ p, p ∈ carrierSignedSlab ρ → ReducedEinsteinScalar c (F θ).1 (F θ).2 p
  adm : ∀ θ p, p ∈ carrierSignedSlab ρ → CarrierADMPrice ((F θ).1 p)
  harmonic : ∀ θ p, p ∈ carrierSignedSlab ρ → waveGauge (F θ).1 p
  equation : ∀ θ p, p ∈ carrierSignedSlab ρ → fieldEq c (F θ).1 (F θ).2 p = 0
  entrance : ∀ θ x, CarrierCauchyJetEq (F θ) (E θ) (0,x) (-1,x)

private theorem reduced_of_germs {c : Constants} {F G : Development} {p : Four}
    (hg : F.1 =ᶠ[𝓝 p] G.1) (hφ : F.2 =ᶠ[𝓝 p] G.2)
    (h : ReducedEinsteinScalar c F.1 F.2 p) : ReducedEinsteinScalar c G.1 G.2 p := by
  obtain ⟨hMetric,hScalar⟩ := reduced_of_metric_germ hg h
  have hd (a : Index) := (d4_eventuallyEq_of_germ hφ a).eq_of_nhds
  have hdd (a b : Index) := (d4_eventuallyEq_of_germ (d4_eventuallyEq_of_germ hφ b) a).eq_of_nhds
  exact ⟨fun i j => by simpa only [hd] using hMetric i j, by simpa only [hdd] using hScalar⟩

set_option maxHeartbeats 5500000 in
/-- For any covering by strict signed carrier cones, the translated local
fields glue before evaluation of physical readouts. The same open regions
witness agreement for every phase. -/
theorem exists_carrierWholeSpaceSlab_of_coneCover {ι : Type*} {c : Constants} {ρ : ℝ}
    {E : ℝ → Development} {L : ι → ℝ → Development} {o : ι → Space3} {R : ι → ℝ}
    (hρ : 0 < ρ) (hL : ∀ i θ, CarrierConePatch c ρ (R i) (o i) (E θ) (L i θ))
    (hCover : ∀ p ∈ carrierSignedSlab ρ, ∃ i, p ∈ carrierConeRegion ρ (R i) (o i)) :
    ∃ F : ℝ → Development, CarrierWholeSpaceSlab c ρ E F ∧
      ∀ i θ p, p ∈ carrierConeRegion ρ (R i) (o i) →
        (F θ).1 =ᶠ[𝓝 p] (L i θ).1 ∧ (F θ).2 =ᶠ[𝓝 p] (L i θ).2 := by
  classical
  let value (θ : ℝ) (p : Four) : Tensor × ℝ :=
    if hp : p ∈ carrierSignedSlab ρ then
      let i := Classical.choose (hCover p hp)
      ((L i θ).1 p, (L i θ).2 p)
    else ((E θ).1 p, (E θ).2 p)
  let F (θ : ℝ) : Development := (fun p => (value θ p).1, fun p => (value θ p).2)
  have hOn (i : ι) (θ : ℝ) (p : Four) (hp : p ∈ carrierConeRegion ρ (R i) (o i)) :
      (F θ).1 p = (L i θ).1 p ∧ (F θ).2 p = (L i θ).2 p := by
    have hpJ : p ∈ carrierSignedSlab ρ := hp.1
    let j := Classical.choose (hCover p hpJ)
    have hp' : p ∈ carrierConeRegion ρ (R j) (o j) := Classical.choose_spec (hCover p hpJ)
    simpa only [F,value,dite_eq_left hpJ,j] using (hL j θ).eq_at_overlap hρ (hL i θ) hp' hp
  have hGerms (i : ι) (θ : ℝ) (p : Four) (hp : p ∈ carrierConeRegion ρ (R i) (o i)) :
      (F θ).1 =ᶠ[𝓝 p] (L i θ).1 ∧ (F θ).2 =ᶠ[𝓝 p] (L i θ).2 := by
    have hNear := (isOpen_carrierConeRegion ρ (R i) (o i)).mem_nhds hp
    exact ⟨Filter.mem_of_superset hNear fun q hq => (hOn i θ q hq).1,
      Filter.mem_of_superset hNear fun q hq => (hOn i θ q hq).2⟩
  refine ⟨F,?_,hGerms⟩
  have hJ := isOpen_carrierSignedSlab ρ
  have hMetric (θ : ℝ) (i j : Index) :
      ContDiffOn ℝ 3 (fun p => (F θ).1 p i j) (carrierSignedSlab ρ) := by
    intro p hp
    obtain ⟨a,ha⟩ := hCover p hp
    have hDiff := ((hL a θ).metric_three i j).contDiffAt (hJ.mem_nhds hp)
    exact (hDiff.congr_of_eventuallyEq ((hGerms a θ p ha).1.fun_comp fun A => A i j)).contDiffWithinAt
  have hScalar (θ : ℝ) : ContDiffOn ℝ 3 (F θ).2 (carrierSignedSlab ρ) := by
    intro p hp
    obtain ⟨a,ha⟩ := hCover p hp
    have hDiff := (hL a θ).scalar_three.contDiffAt (hJ.mem_nhds hp)
    exact (hDiff.congr_of_eventuallyEq (hGerms a θ p ha).2).contDiffWithinAt
  have hRed (θ : ℝ) (p : Four) (hp : p ∈ carrierSignedSlab ρ) :
      ReducedEinsteinScalar c (F θ).1 (F θ).2 p := by
    obtain ⟨a,ha⟩ := hCover p hp
    obtain ⟨hg,hφ⟩ := hGerms a θ p ha
    exact reduced_of_germs hg.symm hφ.symm ((hL a θ).reduced p hp)
  have hADM (θ : ℝ) (p : Four) (hp : p ∈ carrierSignedSlab ρ) :
      CarrierADMPrice ((F θ).1 p) := by
    obtain ⟨a,ha⟩ := hCover p hp
    rw [(hOn a θ p ha).1]
    exact (hL a θ).adm p hp
  have hGauge (θ : ℝ) (p : Four) (hp : p ∈ carrierSignedSlab ρ) : waveGauge (F θ).1 p := by
    obtain ⟨a,ha⟩ := hCover p hp
    exact (waveGauge_metric_germ (hGerms a θ p ha).1).mpr ((hL a θ).harmonic p ha)
  refine ⟨hMetric,hScalar,hRed,hADM,hGauge,?_,?_⟩
  · intro θ p hp
    have hNear := hJ.mem_nhds hp
    have hg₂ : ContDiffAt ℝ 2 (F θ).1 p := contDiffAt_metric_iff.mpr
      fun i j => ((hMetric θ i j).contDiffAt hNear).of_le (by norm_num)
    have hUnit : ∀ᶠ q in 𝓝 p, IsUnit ((F θ).1 q).det :=
      Filter.mem_of_superset hNear fun q hq => isUnit_iff_ne_zero.mpr (hADM θ q hq).2.2.2.1.ne
    have hSymm : ∀ᶠ q in 𝓝 p, ((F θ).1 q).IsSymm := by
      filter_upwards [hNear] with q hq
      obtain ⟨hh,_,he,_,_⟩ := hADM θ q hq
      rw [he]
      exact assemble_symm _ _ _ (isHermitian_iff_isSymm.mp hh.1)
    exact (hRed θ p hp).fieldEq hg₂ hUnit hSymm
      (Filter.mem_of_superset hNear fun q hq => hGauge θ q hq)
  · intro θ x
    have hp : ((0,x) : Four) ∈ carrierSignedSlab ρ :=
      ⟨⟨neg_lt_zero.mpr hρ,hρ⟩,mem_univ _⟩
    obtain ⟨a,ha⟩ := hCover (0,x) hp
    have hx : x ∈ ball (o a) (R a) := by
      have hrad : dist x (o a) + 5 * (1 + |(0 : ℝ)|) < R a := ha.2
      exact mem_ball.mpr (by linarith [abs_zero (α := ℝ)])
    obtain ⟨hg,hφ⟩ := hGerms a θ (0,x) ha
    exact (CarrierCauchyJetEq.of_germs hg hφ).trans ((hL a θ).entrance x hx)

/-- Gluing preserves the metric-offset and scalar configuration readings,
and all four coordinate rate readings, on each original cone. -/
theorem carrierField_readout_eq_of_development_germs {F G : Development} {p : Four}
    (hg : F.1 =ᶠ[𝓝 p] G.1) (hφ : F.2 =ᶠ[𝓝 p] G.2) (j : ReducedComponent) :
    carrierField F j p = carrierField G j p ∧
      ∀ a, d4 (carrierField F j) a p = d4 (carrierField G j) a p := by
  have hField : carrierField F j =ᶠ[𝓝 p] carrierField G j := by
    rcases j with ij | u
    · exact hg.fun_comp (fun g => g ij.1 ij.2 - flat4 ij.1 ij.2)
    · exact hφ
  exact ⟨hField.eq_of_nhds, fun a => (d4_eventuallyEq_of_germ hField a).eq_of_nhds⟩

end QG.Scalar.Geometry.AuxiliaryPrice
