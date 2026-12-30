import QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticBand
import QG.Scalar.Scattering.SoftLimits.Packets.SoftRestSpin

/-! Uniform angular approximation of the spectator readout weights. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical.ActiveBands Canonical.LogMass

open private softQuartic_hard pairDistance_eq_scalar from QG.Scalar.Scattering.SoftLimits.Packets.SoftQuarticBand
open private measurable_softRestSpinComponent from QG.Scalar.Scattering.SoftLimits.Packets.SoftRestSpin
open private continuousAt_boost_joint from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity

private local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

/-- The angular quartic coefficient with the incoming spin transported from unit rest. -/
def softMomentWeight (d : Canonical.ActiveBands.Data) (c : Constants) (l : ℕ)
    (i j b : Spins 2) (q : Shell 2) (θ : Angle) : ℂ :=
  softQuarticBand d c l (boostedRestPair (total q) θ) q i j *
    fixedTotalSpinCoeff (total q) (boostedRestPair (1, 0) θ) b i

private theorem softMoment_total_continuous : Continuous (total (n := 2)) := by
  unfold total nullVec
  fun_prop

private theorem softMoment_spin_measurable (b i : Spins 2) :
    Measurable (fun z : Four × Shell 2 => fixedTotalSpinCoeff z.1 z.2 b i) := by
  let spin (a : Fin 2) (z : Four × Shell 2) : ℂ :=
    componentTransport (boostTo z.1) (z.2 a) (b a) (i a)
  have hSpin (a : Fin 2) : Measurable (spin a) := by
    let T (z : Four × Shell 2) : Four × Space3 := (z.1, z.2 a)
    let g (z : Four × Space3) : ℂ := componentTransport (boostTo z.1) z.2 (b a) (i a)
    have hEval : Measurable (fun q : Shell 2 => q a) := measurable_pi_apply a
    have hT : Measurable T := measurable_fst.prodMk (hEval.comp measurable_snd)
    exact (measurable_softRestSpinComponent (b a) (i a)).comp (f := T) (g := g) hT
  change Measurable (fun z => ∏ a, spin a z)
  exact Finset.measurable_prod (f := spin) Finset.univ fun a _ => hSpin a

/-- The weight is jointly measurable on ambient pair momenta and angles. -/
theorem measurable_softMomentWeight (d : Canonical.ActiveBands.Data) (c : Constants)
    (l : ℕ) (i j b : Spins 2) :
    Measurable (Function.uncurry (softMomentWeight d c l i j b)) := by
  let A (z : Shell 2 × Angle) : Four × Angle := (total z.1, z.2)
  let B (z : Shell 2 × Angle) : Shell 2 × Shell 2 := (boostedRestPair (total z.1) z.2, z.1)
  let T (z : Shell 2 × Angle) : Four × Shell 2 := (total z.1, boostedRestPair (1, 0) z.2)
  have hP : Measurable (fun z : Shell 2 × Angle => total z.1) :=
    softMoment_total_continuous.measurable.comp measurable_fst
  have hA : Measurable A := hP.prodMk measurable_snd
  have hPair : Measurable (fun z : Shell 2 × Angle => boostedRestPair (total z.1) z.2) :=
    measurable_boostedRestPair.comp (f := A) hA
  have hB : Measurable B := hPair.prodMk measurable_fst
  have hRest : Measurable (boostedRestPair (1, 0)) :=
    (show Measurable (Function.uncurry boostedRestPair) from measurable_boostedRestPair).of_uncurry_left
  have hr : Measurable (fun z : Shell 2 × Angle => boostedRestPair (1, 0) z.2) :=
    hRest.comp (f := Prod.snd) measurable_snd
  have hT : Measurable T := hP.prodMk hr
  have hQuartic := (softQuarticBand_measurable d c l i j).comp (f := B) hB
  have hSpin := (softMoment_spin_measurable b i).comp (f := T) hT
  exact hQuartic.mul hSpin

private theorem softMoment_component_continuousAt {P : Four} {p : Space3}
    (hP : P ∈ futureCone) (hp : p ≠ 0) (i j : Component) :
    ContinuousAt (fun z : Four × Space3 => componentTransport (boostTo z.1) z.2 i j)
      (P, p) := by
  have hK : ContinuousAt (fun z : Four × Space3 => boostTo z.1 (nullVec z.2)) (P, p) := by
    have hNull : Continuous nullVec := continuous_norm.prodMk continuous_id
    exact (continuousAt_boost_joint hP (nullVec p)).comp_of_eq
      (continuous_fst.prodMk (hNull.comp continuous_snd)).continuousAt rfl
  have hTime : (boostTo P (nullVec p)).1 ≠ 0 := (momentum_time_pos (pairBoost P hP) hp).ne'
  have hScreen (a b : Axis) :
      ContinuousAt (fun z : Four × Space3 => screenTransport (boostTo z.1) z.2 a b)
        (P, p) := by
    let v (k : Space3) := axis a - (k a / ‖k‖ ^ 2) • k
    have hv : ContinuousAt v p := continuousAt_const.sub
      ((((PiLp.continuous_apply 2 (fun _ : Axis => ℝ) a).continuousAt).div
        (continuous_norm.continuousAt.pow 2) (pow_ne_zero _ (norm_ne_zero_iff.mpr hp))).smul
        continuousAt_id)
    let B (z : Four × Space3) : Four × Four := (z.1, (0, v z.2))
    have hV : ContinuousAt (fun z : Four × Space3 => v z.2) (P, p) :=
      hv.comp (f := Prod.snd) (g := v) continuous_snd.continuousAt
    have hW : ContinuousAt (fun z : Four × Space3 => ((0 : ℝ), v z.2)) (P, p) :=
      continuousAt_const.prodMk hV
    have hB : ContinuousAt B (P, p) := continuous_fst.continuousAt.prodMk hW
    let U (z : Four × Space3) : Four := boostTo (B z).1 (B z).2
    have hU : ContinuousAt U (P, p) :=
      (continuousAt_boost_joint hP (0, v p)).comp_of_eq hB rfl
    exact (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) b).continuousAt.comp
      (hU.snd.sub ((hU.fst.div hK.fst hTime).smul hK.snd))
  rcases i with ⟨a, b⟩ | i <;> rcases j with ⟨e, f⟩ | j
  · exact Complex.continuous_ofReal.continuousAt.comp ((hScreen a e).mul (hScreen b f))
  all_goals exact continuousAt_const

private theorem softMoment_spin_coeff_continuousAt {z : Four × Shell 2}
    (hz : z.1 ∈ futureCone) (hLegs : ∀ a, z.2 a ≠ 0) (b i : Spins 2) :
    ContinuousAt (fun y : Four × Shell 2 => fixedTotalSpinCoeff y.1 y.2 b i) z := by
  unfold fixedTotalSpinCoeff
  refine tendsto_finsetProd Finset.univ fun a _ => ?_
  let T (y : Four × Shell 2) : Four × Space3 := (y.1, y.2 a)
  have hT : Continuous T := continuous_fst.prodMk ((continuous_apply a).comp continuous_snd)
  exact (softMoment_component_continuousAt hz (hLegs a) (b a) (i a)).comp_of_eq
    (f := T) hT.continuousAt rfl

private theorem softMoment_spin_continuousAt {z : Shell 2 × Angle}
    (hz : total z.1 ∈ futureCone) (b i : Spins 2) :
    ContinuousAt (fun y : Shell 2 × Angle =>
      fixedTotalSpinCoeff (total y.1) (boostedRestPair (1, 0) y.2) b i) z := by
  let P : Four := (1, 0)
  have hP : P ∈ futureCone := by simp [P, futureCone]
  let A (y : Shell 2 × Angle) : Four × Angle := (P, y.2)
  have hA : Continuous A := continuous_const.prodMk continuous_snd
  have hr : ContinuousAt (fun y : Shell 2 × Angle => boostedRestPair P y.2) z :=
    (continuousAt_boostedRestPair (z := A z) hP).comp (f := A) hA.continuousAt
  let T (y : Shell 2 × Angle) : Four × Shell 2 := (total y.1, boostedRestPair P y.2)
  have hT : ContinuousAt T z := (softMoment_total_continuous.comp continuous_fst).continuousAt.prodMk hr
  have hLegs : ∀ a, (T z).2 a ≠ 0 := (massShell_boostedRestPair P hP z.2).1
  exact (softMoment_spin_coeff_continuousAt (z := T z) hz hLegs b i).comp (f := T) hT

private theorem softMoment_band_continuousOn (d : Data) (c : Constants) (l : ℕ) (i j : Spins 2)
    {Q : Set (Shell 2)} (hf : ∀ q ∈ Q, total q ∈ futureCone) :
    ContinuousOn (fun z : Shell 2 × Angle => softQuarticBand d c l
      (boostedRestPair (total z.1) z.2) z.1 i j) (Q ×ˢ (univ : Set Angle)) := by
  let S := Q ×ˢ (univ : Set Angle)
  let A (z : Shell 2 × Angle) : Four × Angle := (total z.1, z.2)
  have hA : Continuous A := (softMoment_total_continuous.comp continuous_fst).prodMk continuous_snd
  let p (z : Shell 2 × Angle) := boostedRestPair (total z.1) z.2
  let R (z : Shell 2 × Angle) := (p z, z.1)
  let D (z : Shell 2 × Angle) := pairDistance (p z) z.1 i j
  have hp (z : Shell 2 × Angle) (hz : z ∈ S) : ContinuousAt p z :=
    (continuousAt_boostedRestPair (z := A z) (hf z.1 hz.1)).comp hA.continuousAt
  have hMatch (z : Shell 2 × Angle) (hz : z ∈ S) : total (p z) = total z.1 :=
    total_boostedRestPair (total z.1) (hf z.1 hz.1) z.2
  have hFuture (z : Shell 2 × Angle) (hz : z ∈ S) : total (p z) ∈ futureCone := by
    rw [hMatch z hz]
    exact hf z.1 hz.1
  have hD : ContinuousOn D S := by
    let N (z : Shell 2 × Angle) := 4 * minkowski (nullVec (p z (lead i))) (nullVec (z.1 (lead j)))
    let m (z : Shell 2 × Angle) := invariantMass (total z.1)
    have hN : ContinuousOn N S := by
      have hN' : Continuous (fun z : Shell 2 × Shell 2 =>
          4 * minkowski (nullVec (z.1 (lead i))) (nullVec (z.2 (lead j)))) := by
        unfold minkowski nullVec
        fun_prop
      intro z hz
      have hR : ContinuousAt R z := (hp z hz).prodMk continuous_fst.continuousAt
      exact (hN'.continuousAt.comp hR).continuousWithinAt
    have hm : Continuous m := by unfold m invariantMass minkowski total nullVec; fun_prop
    refine (show ContinuousOn (fun z => 1 - (1 + N z / m z ^ 2)^2) S from ?_).congr ?_
    · intro z hz
      have hm₀ : m z ≠ 0 := (invariantMass_pos_of_future _ (hf z.1 hz.1)).ne'
      exact continuousWithinAt_const.sub
        ((continuousWithinAt_const.add ((hN z hz).div (hm.continuousAt.continuousWithinAt.pow 2)
          (pow_ne_zero _ hm₀))).pow 2)
    · intro z hz
      dsimp only [D, N, m]
      rw [pairDistance, pairCos_eq_invariant_transfer _ _ (hFuture z hz) (hMatch z hz) i j,
        hMatch z hz]
  obtain ⟨L, _, hL, _, hSupport⟩ := d.support
  let δ := L * dyad l
  have hδ : 0 < δ := mul_pos hL (by unfold dyad; positivity)
  have hZero (y : Shell 2 × Angle) (hy : D y < δ) :
      softQuarticBand d c l (p y) y.1 i j = 0 := by
    have hy₀ : d.angular l (D y) = 0 := by
      by_contra hne
      exact (not_le_of_gt hy) (hSupport l _ hne).1
    change ((d.angular l (D y) : ℝ) : ℂ) * (treeEntry c (p y) y.1 i j / 2) = 0
    rw [hy₀, Complex.ofReal_zero, zero_mul]
  intro z hz
  by_cases hzd : D z < δ
  · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (hZero z hzd)
    exact ((hD z hz).eventually (Iio_mem_nhds hzd)).mono fun y hy => hZero y hy
  · have hDist : 0 < pairDistance (p z) z.1 (fun _ => sc) (fun _ => sc) := by
      rw [← pairDistance_eq_scalar (hFuture z hz) (hMatch z hz) i j]
      exact hδ.trans_le (le_of_not_gt hzd)
    have hHard := softQuartic_hard (hFuture z hz) (hf z.1 hz.1) (hMatch z hz) hDist
    have hReg : R z ∈ treeRegular 2 2 :=
      hard_subset_treeRegular hHard ⟨⟨rfl, rfl⟩, sub_eq_zero.mpr (hMatch z hz)⟩
    have hTree := (treeEntry_continuousOn c i j).continuousAt
      ((isOpen_treeRegular 2 2).mem_nhds hReg)
    have hAngular : ContinuousWithinAt (fun y => (d.angular l (D y) : ℂ)) S z :=
      (Complex.continuous_ofReal.comp (d.smooth l 0).continuous).continuousAt.comp_continuousWithinAt
        (hD z hz)
    have hR : ContinuousAt R z := (hp z hz).prodMk continuous_fst.continuousAt
    have hCoefficient : ContinuousWithinAt (fun y => treeEntry c (p y) y.1 i j) S z :=
      (hTree.comp hR).continuousWithinAt
    exact hAngular.mul (hCoefficient.div_const 2)

/-- On a compact timelike hard-pair band, the weights are uniformly bounded
and admit a finite net of measurable angular sections in the supremum norm. -/
theorem softMoment_net (d : Canonical.ActiveBands.Data) (c : Constants)
    (l : ℕ) (i j b : Spins 2) {Q : Set (Shell 2)} (hQ : IsCompact Q)
    (hf : ∀ q ∈ Q, total q ∈ futureCone) :
    (∃ C ≥ (0 : ℝ), ∀ q ∈ Q, ∀ θ, ‖softMomentWeight d c l i j b q θ‖ ≤ C) ∧
      ∀ ε > (0 : ℝ), ∃ G : Finset (Angle → ℂ),
        (∀ g ∈ G, Measurable g ∧ ∃ C : ℝ, ∀ θ, ‖g θ‖ ≤ C) ∧
        ∀ q ∈ Q, ∃ g ∈ G, ∀ θ, ‖softMomentWeight d c l i j b q θ - g θ‖ ≤ ε := by
  let f := Function.uncurry (softMomentWeight d c l i j b)
  let S := Q ×ˢ (univ : Set Angle)
  have hS : IsCompact S := hQ.prod isCompact_univ
  have hCont : ContinuousOn f S :=
    (softMoment_band_continuousOn d c l i j hf).mul
      (fun z hz => (softMoment_spin_continuousAt (hf z.1 hz.1) b i).continuousWithinAt)
  obtain ⟨C, hC⟩ := hS.bddAbove_image hCont.norm
  have hBound (q : Shell 2) (hq : q ∈ Q) (θ : Angle) :
      ‖softMomentWeight d c l i j b q θ‖ ≤ max C 0 :=
    (hC (mem_image_of_mem _ (show (q, θ) ∈ S from ⟨hq, mem_univ θ⟩))).trans (le_max_left _ _)
  refine ⟨⟨max C 0, le_max_right _ _, hBound⟩, fun ε hε => ?_⟩
  obtain ⟨ρ, hρ, hClose⟩ := Metric.uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous hCont)
    ε hε
  obtain ⟨K, hKQ, hKF, hCover⟩ := hQ.finite_cover_balls hρ
  let G := hKF.toFinset.image (softMomentWeight d c l i j b)
  refine ⟨G, ?_, ?_⟩
  · intro g hg
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hg
    exact ⟨(measurable_softMomentWeight d c l i j b).of_uncurry_left,
      max C 0, hBound q (hKQ (hKF.mem_toFinset.mp hq))⟩
  · intro q hq
    obtain ⟨q₀, hq₀, hNear⟩ := mem_iUnion₂.mp (hCover hq)
    refine ⟨softMomentWeight d c l i j b q₀, Finset.mem_image.mpr
      ⟨q₀, hKF.mem_toFinset.mpr hq₀, rfl⟩, fun θ => ?_⟩
    have hDist : dist (q, θ) (q₀, θ) < ρ := by
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨Metric.mem_ball.mp hNear, hρ⟩
    have h := hClose (q, θ) ⟨hq, mem_univ θ⟩ (q₀, θ) ⟨hKQ hq₀, mem_univ θ⟩ hDist
    change ‖f (q, θ) - f (q₀, θ)‖ ≤ ε
    exact (by simpa only [dist_eq_norm] using h.le)

end QG.Scalar.Scattering
