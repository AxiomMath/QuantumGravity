import QG.Scalar.Integration.Calibration.RegisteredGuardedSixthGraphs
import QG.Scalar.Integration.Calibration.ReceiverQuadraticDateLimit

/-! Sixth-moment transfer to the original entered receiver and its signed quadratic limit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open QG.Scalar.Fields

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ} {b : Guard.Cut x s J}
  {P G : Op x.H}

open private centeredCube_measurable centeredCube_norm_sq from QG.Scalar.Integration.Calibration.RegisteredGuardedSixthGraphs

/-- The free centered cube minus the transported free centered cube,
resolved as the difference of the two free-minus-rounded corrections. -/
def receiverGuardCubeResidual (b : Guard.Cut x s J) (P G : Op x.H)
    (L a : ℝ) (v d : x.H.E) : Prop :=
  let T := G * b.guardOp * P
  let F := x.F.energy.mult (receiverCenteredCube L a)
  let R := b.a.mult (fun e => receiverCenteredCube L a (c.mass * e))
  ∃ u r w : x.H.E, Graph F v u ∧ Graph R v r ∧ Graph F (T v) w ∧
    d = (w - T r) - T (u - r)

/-- The residual exists and is uniquely determined by the graphs once
the native sixth moment is finite. -/
theorem receiverGuardCubeResidual_exists {S : Sectors x.H} (h : GuardInput S b P G)
    (hF : x.F = S.fock c.hbar) {L : ℝ} (hL : 0 < L) (a : ℝ) (v : x.H.E)
    (hv : Integrable (fun t => |t / L - a| ^ 6) (x.F.energy.law v)) :
    ∃! d, receiverGuardCubeResidual b P G L a v d := by
  have hDom := (x.F.energy.domain _ (centeredCube_measurable L a) v).mpr
    (by simpa only [centeredCube_norm_sq] using hv)
  obtain ⟨u, hu⟩ := graphExists.mp hDom
  obtain ⟨r, w, hr, _, hw, _⟩ := receiverGuard_centeredCube_graphs h hF hL a hu
  refine ⟨_, ⟨u, r, w, hu, hr, hw, rfl⟩, ?_⟩
  rintro d ⟨u', r', w', hu', hr', hw', rfl⟩
  rw [graphUnique hu' hu, graphUnique hr' hr, graphUnique hw' hw]

/-- At any scale D the entered mass and sixth moment are bounded by the
native mass, native sixth moment and the squared norm of the exact residual. -/
theorem receiverGuardedSixth_bound {S : Sectors x.H} (h : GuardInput S b P G)
    (L a D : ℝ) (v d : ℕ → x.H.E)
    (hv : Summable (fun i => ‖v i‖ ^ 2))
    (hNative : Summable (fun i => ∫ t, |t / L - a| ^ 6 ∂x.F.energy.law (v i)))
    (hd : Summable (fun i => ‖d i‖ ^ 2))
    (hResidual : ∀ i, receiverGuardCubeResidual b P G L a (v i) (d i)) :
    let z (i : ℕ) := G (b.guardOp (P (v i)))
    let M (y : x.H.E) := ∫ t, |t / L - a| ^ 6 ∂x.F.energy.law y
    Summable (fun i => ‖z i‖ ^ 2) ∧
      (∀ i, Integrable (fun t => |t / L - a| ^ 6) (x.F.energy.law (z i))) ∧
      Summable (fun i => M (z i)) ∧
      (∑' i, ‖z i‖ ^ 2) + D ^ 2 * (∑' i, M (z i)) ≤
        2 * ((∑' i, ‖v i‖ ^ 2) + D ^ 2 * (∑' i, M (v i)) + D ^ 2 * (∑' i, ‖d i‖ ^ 2)) := by
  intro z M
  change Summable (fun i => M (v i)) at hNative
  let T := G * b.guardOp * P
  have hT (y : x.H.E) : ‖T y‖ ≤ ‖y‖ := by
    simpa only [one_mul] using T.le_of_opNorm_le h.normInput y
  have hMass (i : ℕ) : ‖z i‖ ^ 2 ≤ ‖v i‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hT (v i)) 2
  have hz := Summable.of_nonneg_of_le (fun i => sq_nonneg ‖z i‖) hMass hv
  have hC := centeredCube_measurable L a
  have hMom (i : ℕ) : Integrable (fun t => |t / L - a| ^ 6) (x.F.energy.law (z i)) ∧
      M (z i) ≤ 2 * (M (v i) + ‖d i‖ ^ 2) := by
    obtain ⟨u, r, w, hu, _, hw, he⟩ := hResidual i
    change Graph (x.F.energy.mult (receiverCenteredCube L a)) (z i) w at hw
    have hInt := (x.F.energy.domain _ hC _).mp hw.choose
    refine ⟨by simpa only [centeredCube_norm_sq] using hInt, ?_⟩
    have huN : ‖u‖ ^ 2 = M (v i) := by
      simpa only [M, centeredCube_norm_sq] using graphNorm x.F.energy hC hu
    have hwN : ‖w‖ ^ 2 = M (z i) := by
      simpa only [M, centeredCube_norm_sq] using graphNorm x.F.energy hC hw
    change d i = (w - T r) - T (u - r) at he
    rw [map_sub] at he
    have hwEq : w = T u + d i := by rw [he]; abel
    have hW : ‖w‖ ≤ ‖u‖ + ‖d i‖ :=
      calc
        ‖w‖ = ‖T u + d i‖ := by rw [hwEq]
        _ ≤ ‖T u‖ + ‖d i‖ := norm_add_le _ _
        _ ≤ ‖u‖ + ‖d i‖ := add_le_add (hT u) le_rfl
    rw [← huN, ← hwN]
    exact (pow_le_pow_left₀ (norm_nonneg _) hW 2).trans
      (by nlinarith only [sq_nonneg (‖u‖ - ‖d i‖)])
  have hM : ∀ y, 0 ≤ M y := fun _ => integral_nonneg fun _ => by positivity
  have hMajor := (hNative.add hd).mul_left 2
  have hS := Summable.of_nonneg_of_le (fun i => hM (z i)) (fun i => (hMom i).2) hMajor
  refine ⟨hz, fun i => (hMom i).1, hS, ?_⟩
  have hSix := hS.tsum_le_tsum (fun i => (hMom i).2) hMajor
  rw [tsum_mul_left, hNative.tsum_add hd] at hSix
  have hScale := mul_le_mul_of_nonneg_left hSix (sq_nonneg D)
  have hMassSum := hz.tsum_le_tsum hMass hv
  have hNonneg : 0 ≤ ∑' i, ‖v i‖ ^ 2 := tsum_nonneg fun i => sq_nonneg _
  nlinarith only [hScale, hMassSum, hNonneg]

set_option maxHeartbeats 1000000 in
/-- The unchanged date limit with native and residual budgets at the same
scale. Its signed readings and both lower graph columns use the literal guard
output at each date. -/
theorem receiverGuardedQuadraticDateLimit {S : Sectors x.H} (hGuard : GuardInput S b P G)
    (h : Canonical.BH.Windows b)
    (hSchedule : ∀ j ≥ s.floor, s.χ j = fun t => normalizedScheduleGate (t / r j))
    {a₀ a₁ δ : ℝ} (ha₀ : 0 < a₀) (hδ : 0 < δ) (dates : Set ℝ)
    (a : ℝ × ℝ → ℝ) (v d : ℝ × ℝ → ℕ → x.H.E) (Bv Bd : ℝ) (k : ℕ)
    {p : ℝ} (hp : 2 < p)
    (hNative : ∀ᶠ q in atTop ×ˢ 𝓟 dates,
      let L := length c q.1
      a q ∈ Icc a₀ a₁ ∧ Summable (fun i => ‖v q i‖ ^ 2) ∧
        Summable (fun i => ∫ t, |t / L - a q| ^ 6 ∂x.F.energy.law (v q i)) ∧
        (∑' i, ‖v q i‖ ^ 2) + (L ^ p) ^ 2 * (∑' i, ∫ t, |t / L - a q| ^ 6 ∂x.F.energy.law (v q i)) ≤
          Bv * rareReturn_annularLog δ L ^ k)
    (hDefect : ∀ᶠ q in atTop ×ˢ 𝓟 dates,
      let L := length c q.1
      (∀ i, receiverGuardCubeResidual b P G L (a q) (v q i) (d q i)) ∧
        Summable (fun i => ‖d q i‖ ^ 2) ∧
        (L ^ p) ^ 2 * (∑' i, ‖d q i‖ ^ 2) ≤ Bd * rareReturn_annularLog δ L ^ k) :
    let z (q : ℝ × ℝ) (i : ℕ) := G (b.guardOp (P (v q i)))
    ∃ u₁ u₂ : ℝ × ℝ → ℕ → x.H.E,
      (∀ᶠ q in atTop ×ˢ 𝓟 dates,
        let d (t : ℝ) := ((t / length c q.1 - a q : ℝ) : ℂ)
        ∀ i, Graph (x.F.energy.mult d) (z q i) (u₁ q i) ∧
          Graph (x.F.energy.mult (d ^ 2)) (z q i) (u₂ q i)) ∧
      Tendsto (fun q =>
        let L := length c q.1
        let I := receiverDyadicAperture s (L * a q / c.mass)
        let n (j i : ℕ) :=
          receiverWindowQuadratic (fun t => s.χ j (L * t / c.mass)) (a q) (z q i) (u₁ q i) (u₂ q i)
        let w (j i : ℕ) :=
          receiverWindowQuadratic (fun t => h.ξ ((L * t / c.mass) / r j)) (a q) (z q i) (u₁ q i) (u₂ q i)
        let N j := ∑' i, (ev (n j i) ((h.fit j).bounded (fun t => (h.clip j t : ℂ)))).re
        let W j := ∑' i, (ev (w j i) (((((r j)⁻¹ : ℝ) : ℂ) ^ 2) • h.correction j)).re
        L * c.mass * ∑ j ∈ I, ((∑' i, Canonical.BH.corrected h j (z q i)) - r j * (N j - W j)))
        (atTop ×ˢ 𝓟 dates) (𝓝 0) := by
  intro z
  apply receiverQuadraticDateLimit h hSchedule ha₀ hδ dates a z (2 * (Bv + Bd)) k hp
  filter_upwards [hNative, hDefect] with q hq hD
  obtain ⟨ha, hv, hSix, hBv⟩ := hq
  obtain ⟨hResidual, hd, hBd⟩ := hD
  obtain ⟨hz, hInt, hSum, hB⟩ :=
    receiverGuardedSixth_bound hGuard (length c q.1) (a q) (length c q.1 ^ p) (v q) (d q)
      hv hSix hd hResidual
  refine ⟨ha, hz, hInt, hSum, hB.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add hBv hBd) (by norm_num)).trans_eq (by ring)

end QG.Scalar.Integration
