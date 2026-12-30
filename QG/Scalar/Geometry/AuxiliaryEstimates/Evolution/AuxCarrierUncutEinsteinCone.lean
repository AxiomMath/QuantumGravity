import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutConstraintTrace
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryFiniteUniqueness

/-! The actual local Einstein–scalar development on both time signs. -/

noncomputable section
open Filter MeasureTheory Metric Matrix Set QG.ScalarModel QG.Canonical
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Gauge QG.Scalar.Fields

open private d4_eventuallyEq_of_germ reduced_of_metric_germ harmonicSource_eventuallyEq_of_metric
  from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutConstraintTrace

private theorem waveGauge_metric_germ {g G : Metric4} {p : Four} (h : g =ᶠ[𝓝 p] G) :
    waveGauge g p ↔ waveGauge G p := by
  have hD (a b k : Index) : d4 (fun q => g q a b) k p = d4 (fun q => G q a b) k p :=
    (d4_eventuallyEq_of_germ (h.fun_comp fun M => M a b) k).eq_of_nhds
  simp only [waveGauge,connection,hD,h.eq_of_nhds]

set_option maxHeartbeats 3500000 in
/-- The same uncut orbit satisfies both physical equations wherever a
signed cone at coordinate speed five stays inside the entrance buffer. -/
theorem CarrierUncutComparison.development_einstein_on_cone
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ S B : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState}
    (hU : CarrierUncutComparison S B U u) (hρ : 0 < ρ)
    (ha : ∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j)))
    (hEntrance : ∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (a j)) l)
    {V₀ : ReducedComponent → ModeDensity} {G₀ : ReducedRate → ModeDensity}
    (hV₀ : ∀ j l, sourceDensity 2 (a j) l =ᵐ[volume] V₀ j l)
    (hG₀ : ∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun q => G₀ k q.1 q.2)
    {a₀ : Aux} {y : Amp} {Z : Development} (hZ : CylinderInitialSlice c a₀ y Z)
    (θ : ℝ) {o : Space3} {R : ℝ}
    (hConfig : ∀ j x, x ∈ ball o R → evalMode Q (V₀ j) θ x = (carrierField Z j (-1,x) : ℂ))
    (hRate : ∀ (k : ReducedRate) x, x ∈ ball o R → evalMode Q (G₀ k) θ x =
      (d4 (carrierField Z k.2) k.1 (-1,x) : ℂ))
    (hADM : ∀ p : Four, p.1 ∈ Ioo (-ρ) ρ →
      let g := (U.development θ).1 p
      let h := spatialBlock g
      let N := ADM.blockLapse g
      let V := shiftOf g
      h.PosDef ∧ 0 < N ∧ g = assemble h N V ∧ g.det < 0 ∧
      (∀ v : Space3, (fun j => v j) ∈ admVelocities h N V → ‖v‖ ≤ 5)) :
    let Z' := U.development θ
    ∀ p : Four, p.1 ∈ Ioo (-ρ) ρ → dist p.2 o + 5 * (1 + |p.1|) < R →
      waveGauge Z'.1 p ∧ fieldEq c Z'.1 Z'.2 p = 0 := by
  intro Z'
  let g := Z'.1
  let φ := Z'.2
  let J := Ioo (-ρ) ρ ×ˢ (univ : Set Space3)
  let h (p : Four) := spatialBlock (g p)
  let N (p : Four) := blockLapse (g p)
  let V (p : Four) := shiftOf (g p)
  let G (p : Four) := assemble (h p) (N p) (V p)
  have hJ : IsOpen J := isOpen_Ioo.prod isOpen_univ
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.mpr hρ,hρ⟩
  have hh (p : Four) (hp : p ∈ J) : (h p).PosDef := (hADM p hp.1).1
  have hN (p : Four) (hp : p ∈ J) : 0 < N p := (hADM p hp.1).2.1
  have hG (p : Four) (hp : p ∈ J) : g p = G p := (hADM p hp.1).2.2.1
  have hGerm (p : Four) (hp : p ∈ J) : g =ᶠ[𝓝 p] G :=
    Filter.mem_of_superset (hJ.mem_nhds hp) fun q hq => hG q hq
  have hSg (p : Four) (hp : p ∈ J) : (G p).IsSymm :=
    assemble_symm _ _ _ (isHermitian_iff_isSymm.mp (hh p hp).1)
  have hUg (p : Four) (hp : p ∈ J) : IsUnit (G p).det :=
    isUnit_iff_ne_zero.mpr ((hG p hp) ▸ (hADM p hp.1).2.2.2.1.ne)
  obtain ⟨hMetric,hScalar,hReduced⟩ := hU.development_three_reduced ha hEntrance θ
  have hMetricG (i j : Index) : ContDiffOn ℝ 3 (fun q => G q i j) J :=
    (hMetric i j).congr (fun q hq => congrArg (fun M : Tensor => M i j) (hG q hq).symm)
  have hReducedG (p : Four) (hp : p ∈ J) : ReducedEinsteinScalar c G φ p :=
    reduced_of_metric_germ (hGerm p hp) (hReduced p hp)
  obtain ⟨hB,hN₁,hV⟩ := contDiffOn_admBlocks (n := 1)
    (fun i j => (hMetric i j).of_le (by norm_num)) hh hN
  have hGauge₀ (x : Space3) (hx : x ∈ ball o R) : waveGauge G (0,x) :=
    (waveGauge_metric_germ (hGerm _ ⟨h0,mem_univ _⟩)).mp
      (hU.development_entrance_firstJet hρ hEntrance hV₀ hG₀ hZ θ x
        (fun j => hConfig j x hx) (fun k => hRate k x hx)).2.2.2.2
  have hTime₀ (x : Space3) (hx : x ∈ ball o R) (i : Index) :
      d4 (harmonicSource G i) 0 (0,x) = 0 := by
    have hxJ : (0,x) ∈ J := ⟨h0,mem_univ _⟩
    have he := (d4_eventuallyEq_of_germ (harmonicSource_eventuallyEq_of_metric
      (hGerm _ hxJ) i) 0).eq_of_nhds
    rw [← he]
    exact hU.development_entrance_harmonic_time hρ ha hEntrance hV₀ hG₀ hZ isOpen_ball θ
      hConfig hRate (fun q hq => ⟨(hADM q hq).1,(hADM q hq).2.1,(hADM q hq).2.2.1⟩) hx i
  have hCone {T σ : ℝ} {x : Space3} (hT : 0 ≤ T) (hσ : σ = 1 ∨ σ = -1)
      (ht : σ * T ∈ Ioo (-ρ) ρ) (hx : dist x o + 5 * (1 + T) < R) :
      waveGauge g (σ * T,x) := by
    let K : Set Four := Icc (min 0 (σ * T + 0)) (max 0 (σ * T + 0)) ×ˢ
      closedBall x (5 * (1 + T))
    have hSubset : K ⊆ J := by
      intro q hq
      refine ⟨⟨?_,?_⟩,mem_univ _⟩
      · exact (lt_min h0.1 (by simpa using ht.1)).trans_le hq.1.1
      · exact hq.1.2.trans_lt (max_lt h0.2 (by simpa using ht.2))
    have hBall : closedBall x (5 * (1 + T)) ⊆ ball o R := by
      intro w hw
      apply mem_ball.mpr
      have hw' := mem_closedBall.mp hw
      linarith [dist_triangle w x o]
    have hWG := ReducedEinsteinScalar.waveGauge_at_signedCone_of_contDiffOn_three
      (h := h) (N := N) (V := V) (φ := φ) (S := J) (τ := 0) (L := 5) (y := x)
      hJ hh hB hN₁ hV hN (hScalar.of_le (by norm_num)) hT (by norm_num) hσ hSubset
      (fun q hq => (hADM q (hSubset hq).1).2.2.2.2)
      hMetricG hSg hUg hReducedG
      (fun w hw => hGauge₀ w (hBall hw)) (fun w hw => hTime₀ w (hBall hw))
    exact (waveGauge_metric_germ (hGerm _ ⟨ht,mem_univ _⟩)).mpr (by simpa only [add_zero] using hWG)
  have hGauge (p : Four) (ht : p.1 ∈ Ioo (-ρ) ρ)
      (hp : dist p.2 o + 5 * (1 + |p.1|) < R) : waveGauge g p := by
    rcases le_total 0 p.1 with h | h
    · rw [abs_of_nonneg h] at hp
      simpa only [one_mul] using hCone (x := p.2) h (Or.inl rfl) (by simpa only [one_mul] using ht) hp
    · rw [abs_of_nonpos h] at hp
      have he : -1 * (-p.1) = p.1 := by ring
      simpa only [he] using hCone (x := p.2) (neg_nonneg.mpr h) (Or.inr rfl) (he.symm ▸ ht) hp
  intro p ht hp
  have hpJ : p ∈ J := ⟨ht,mem_univ _⟩
  have hNear : ∀ᶠ q in 𝓝 p, q ∈ J := hJ.mem_nhds hpJ
  have hOpen : IsOpen {q : Four | dist q.2 o + 5 * (1 + |q.1|) < R} :=
    isOpen_lt ((continuous_snd.dist continuous_const).add
      (continuous_const.mul (continuous_const.add continuous_fst.abs))) continuous_const
  have hGaugeGerm : ∀ᶠ q in 𝓝 p, waveGauge g q := by
    filter_upwards [hNear,hOpen.mem_nhds hp] with q hq hqr
    exact hGauge q hq.1 hqr
  have hg₂ : ContDiffAt ℝ 2 g p := contDiffAt_metric_iff.mpr
    fun i j => ((hMetric i j).contDiffAt (hJ.mem_nhds hpJ)).of_le (by norm_num)
  have hUnit : ∀ᶠ q in 𝓝 p, IsUnit (g q).det :=
    hNear.mono fun q hq => by rw [hG q hq]; exact hUg q hq
  have hSymm : ∀ᶠ q in 𝓝 p, (g q).IsSymm :=
    hNear.mono fun q hq => by rw [hG q hq]; exact hSg q hq
  exact ⟨hGauge p ht hp, (hReduced p hpJ).fieldEq hg₂ hUnit hSymm hGaugeGerm⟩

end QG.Scalar.Geometry.AuxiliaryPrice
