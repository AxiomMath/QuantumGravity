import QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedBranch
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimGeneralShell
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimGeneralExpansion
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimPositiveRank

/-! Identify the two literal rim readings with the stationary slice of
the same canonical diamond, using the original evolution and lift. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.ScalarModel.Null QG.Geometry QG.Canonical QG.Scalar.Geometry
open QG.Canonical.BH.FractionSymbol
open private rimSeed_energy_scalar from QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedBranch
open private completionProfile_compact from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingNewtonMargin
open private rimNewtonPotentials_contDiff_core from QG.Scalar.Measurements.Survey.Apparatus.PilotRimStationaryRank

/-- The opening of the original diamond's singleton admits the same
stationary seed and the same physical metric on its initial slice. -/
theorem rimDiamond_stationary_at_zero {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} {z : Label}
    (D : QG.Canonical.Null.Diamond e b z) :
    let y := energyData c z
    inBall e.radius y ∧ Energy.Stationary c y 0 (e.lift y) ∧
      ∀ v : Space3, D.g (0,v) = liftMetric c y (e.lift y) v := by
  intro y
  obtain ⟨_,hDates,hPast,hNext,_,_,_,hReg⟩ := D.regular
  have hReg₀ := hReg 0 (hDates ⟨hPast.le,hNext.le⟩)
  obtain ⟨hs,δ,hδ,hSize,hSmall,_⟩ := hReg₀ ⟨0,by simp⟩
  have hRest : Canonical.restart e [(z,0)] 0 = y := by
    simp [Canonical.restart,Canonical.follow,y]
  rw [hRest] at hs hSize
  have hδ' : δ ∈ Ioc (0 : ℝ) e.small := ⟨hδ, by simpa using hSmall⟩
  have hf := (e.evolution y δ hs hSize hδ').1
  have ht : 0 ≤ e.time / δ := (div_pos e.positive.2.2.1 hδ).le
  obtain ⟨hb,hw,_⟩ := hf.2 0 ⟨neg_nonpos.mpr ht,ht⟩
  have hy := (RegularSlices.inBall_congr hf.1).mp hb
  have hLift := e.liftDescends _ _ hb hy hw hs hf.1
  refine ⟨hy,(e.constrained y hy hs).1,fun v => ?_⟩
  change liftMetric c (Canonical.segment e [(z,0)] 0 0)
    (e.lift (Canonical.segment e [(z,0)] 0 0)) v = _
  rw [Canonical.segment,hRest,hLift,liftMetric_congr c hf.1]

/-- The two canonical slopes read the actual conformal factor and the
stationary lapse at the original marked radius of this diamond. -/
theorem rimDiamond_faceSlopes_seed {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} {z : Label}
    (D : QG.Canonical.Null.Diamond e b z) {χ : Test} (hχ : Completion χ)
    {p : Param} (hz : Seed c χ p z) (hp : 0 ≤ p.1) :
    let a := e.lift (energyData c z)
    let ψ := rimSeedConformalAt a b
    let n := rimStationaryLapseAt a b
    ScalarModel.Stations.faceSlopes D.g b = rimSlopesFromMass (ψ, (1 - n)*ψ/8) := by
  intro a ψ n
  let y := energyData c z
  obtain ⟨hy,hStat,hInitial⟩ := rimDiamond_stationary_at_zero D
  obtain ⟨hConf,hNonneg,hMom,_⟩ :=
    rimSeed_stationary_radial e.stationaryBranch hχ hz hy hStat
  obtain ⟨hLapse,_,_,_,_⟩ := rimStationary_seed_shells hχ hz hp hStat hConf hNonneg hMom
  obtain ⟨hMetric,hPositive,_,_⟩ := conformal_stationary_geometry hStat
    (rimSeed_energy_scalar hz) hConf hNonneg
  have hb := D.regular.2.2.2.2.1
  let v : Space3 := b • axis 2
  have hv : ‖v‖ = b := by
    simp [v,norm_smul,Real.norm_of_nonneg hb.le,axis]
  have hψ : 0 < ψ := by simpa only [hv] using hPositive v
  have hn : 0 < n := by
    change 0 < rimStationaryLapseAt a b
    rw [← hv, ← hLapse v]
    exact (hStat.margins v).2.1
  let H : Mat3 := ψ^4 • (1 : Mat3)
  have hH : H.PosDef := by
    have hD : H = Matrix.diagonal (fun _ : Axis => ψ^4) := by
      ext i j
      by_cases hij : i = j <;> simp [H,hij]
    rw [hD,Matrix.posDef_diagonal_iff]
    exact fun _ => pow_pos hψ _
  have hG : D.g (0,v) = assemble H n (fun i => a.2.2 i v) := by
    rw [hInitial v, liftMetric, hMetric, Energy.conformalMetric, hLapse, hv]
  have hEntry : (assemble H n (fun i => a.2.2 i v)) 1 1 = ψ^4 := by
    change (spatialBlock (assemble H n (fun i => a.2.2 i v))) 0 0 = ψ^4
    rw [Energy.spatialBlock_assemble]
    simp [H]
  have hPow : (ψ^4 : ℝ)^(-3/2 : ℝ) = (ψ^6)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hψ.le]
    have he : (4 : ℝ) * (-3/2) = -(6 : ℝ) := by norm_num
    rw [Nat.cast_ofNat, he, Real.rpow_neg hψ.le]
    norm_cast
  have hSqrt : Real.sqrt (ψ^4) = ψ^2 := by
    rw [show ψ^4 = (ψ^2)^2 by ring, Real.sqrt_sq (sq_nonneg ψ)]
  have hN : 1 - 8 * ((1 - n)*ψ/8) / ψ = n := by
    field_simp [hψ.ne']
    ring
  change (lapseOf (D.g (0,v)) * (D.g (0,v) 1 1)^(-3/2 : ℝ),
    lapseOf (D.g (0,v)) * Real.sqrt (D.g (0,v) 1 1)) = _
  rw [hG,Energy.lapseOf_assemble H n _ hH hn,hEntry,hPow,hSqrt]
  change (n * (ψ^6)⁻¹, n * ψ^2) =
    ((1 - 8 * ((1 - n)*ψ/8) / ψ) / ψ^6, (1 - 8 * ((1 - n)*ψ/8) / ψ) * ψ^2)
  rw [hN,div_eq_mul_inv]

/-- The stationary rank holds on a positive-strength neighbourhood of
the prescribed shape at each sufficiently small original radius. -/
theorem rimDiamond_seed_eventually_fullRank {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {χ : Test} (hχ : Completion χ) {shape s : ℝ}
    (hShape : shape ≤ s)
    (hSmall : s * completionMoment χ 5 ≤ completionMoment χ 3 / 2) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ),
      ∀ (z : Param → Label) (D : ∀ p, QG.Canonical.Null.Diamond e b (z p)),
        (∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,shape) : Param), Seed c χ p (z p)) →
        ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,shape) : Param),
          Seed c χ p (z p) ∧
            let f := fun q => ScalarModel.Stations.faceSlopes (D q).g b
            DifferentiableAt ℝ f p ∧ (fderiv ℝ f p).ker = ⊥ := by
  obtain ⟨R,hBound⟩ := (completionProfile_compact hχ).bddAbove
  let M := max R 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hSupp (t : ℝ) (ht : M < t) : completionProfile χ t = 0 := by
    by_contra ht'
    exact (not_le_of_gt ((le_max_left _ _).trans_lt ht))
      (hBound (subset_tsupport (f := completionProfile χ) ht'))
  obtain ⟨r,hr,hCore⟩ := completionProfile_core hχ
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (lt_min hr hM)).filter_mono nhdsWithin_le_nhds,
    rimStrengthShapeCoefficient_eventually_ne_zero hχ hShape hSmall] with b hb hbSmall hDet
  have hbPos : 0 < b := hb
  have hbM : b ∈ Icc (0 : ℝ) M := ⟨hbPos.le,((lt_min_iff.mp hbSmall).2).le⟩
  intro z D hSeed
  let a (p : Param) := e.lift (energyData c (z p))
  let ψ (p : Param) := rimSeedConformalAt (a p)
  have hActual : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,shape) : Param),
      Seed c χ p (z p) ∧ Energy.Stationary c (energyData c (z p)) 0 (a p) ∧
        (∀ x : Space3, (a p).1.1 x = ψ p ‖x‖ ^ 4 - 1) ∧
        (∀ x : Space3, 0 ≤ ψ p ‖x‖) ∧ spatialMomentum c (energyData c (z p)) (a p) = 0 := by
    filter_upwards [hSeed] with p h
    obtain ⟨hy,hStat,_⟩ := rimDiamond_stationary_at_zero (D p)
    obtain ⟨hConf,hNonneg,hMomentum,_⟩ :=
      rimSeed_stationary_radial e.stationaryBranch hχ h hy hStat
    exact ⟨h,hStat,hConf,hNonneg,hMomentum⟩
  obtain ⟨E,S,hE,hS,hExpansion⟩ :=
    rimPhysicalExpansion_of_stationarySeed hχ hbM hSupp z a ψ hActual
  let X (p : Param) : Param := (ψ p b, (1 - rimStationaryLapseAt (a p) b)*ψ p b/8)
  let f (p : Param) := ScalarModel.Stations.faceSlopes (D p).g b
  obtain ⟨hA,hB⟩ := rimNewtonPotentials_contDiff_core hχ hbPos
    (fun y hy => hCore y ⟨(neg_lt_zero.mpr hr).trans_le hy.1,
      hy.2.trans_lt ((lt_min_iff.mp hbSmall).1)⟩)
  have hRank := rimSlopes_rank_of_positiveStrengthExpansion (X := X)
    ((hA.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt)
    ((hB.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt) hE hS hExpansion hDet
  have hEq : f =ᶠ[𝓝[{p : Param | 0 < p.1}] ((0,shape) : Param)] rimSlopesFromMass ∘ X := by
    filter_upwards [hSeed,self_mem_nhdsWithin] with p h hPos
    exact rimDiamond_faceSlopes_seed (D p) hχ h (le_of_lt hPos)
  have hEqNear := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp hEq)
  filter_upwards [hSeed,hRank,hEqNear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with p hSeedP ⟨hd,hKer⟩ hLoc hp
  have hPos : ∀ᶠ q in 𝓝 p, 0 < q.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds hp)
  have he : f =ᶠ[𝓝 p] rimSlopesFromMass ∘ X := (hLoc.and hPos).mono fun _ h => h.1 h.2
  have hd' := hd.hasFDerivAt.congr_of_eventuallyEq he
  exact ⟨hSeedP, hd'.differentiableAt, by rw [hd'.fderiv]; exact hKer⟩

/-- For each sufficiently small positive radius, the actual seed
diamonds supply the stationary full-rank clause on a positive closed
prior box. Only diamonds at the chosen positive radius are used. -/
theorem rimDiamond_seed_exists_fullRankBox {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {χ : Test} (hχ : Completion χ) {shape s : ℝ}
    (hShapePos : 0 < shape) (hShape : shape ≤ s)
    (hSmall : s * completionMoment χ 5 ≤ completionMoment χ 3 / 2) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ),
      ∀ (z : Param → Label) (D : ∀ p, QG.Canonical.Null.Diamond e b (z p)),
        (∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,shape) : Param), Seed c χ p (z p)) →
        ∃ center : Param, ∃ radius : ℝ,
          0 < radius ∧ radius < center.1 ∧ radius < center.2 ∧
            ∀ p ∈ Metric.closedBall center radius,
              Seed c χ p (z p) ∧
                let f := fun q => ScalarModel.Stations.faceSlopes (D q).g b
                DifferentiableAt ℝ f p ∧ (fderiv ℝ f p).ker = ⊥ := by
  filter_upwards [rimDiamond_seed_eventually_fullRank (e := e) hχ hShape hSmall]
    with b hRank z D hSeed
  exact exists_positive_closedBall_of_eventually hShapePos (hRank z D hSeed)

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
