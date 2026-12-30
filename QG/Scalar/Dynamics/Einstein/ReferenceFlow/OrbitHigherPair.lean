import QG.Scalar.Fields.Newton.Angular.HighDirectionalProfile
import QG.Scalar.Fields.Newton.Angular.HighDirectionalRead
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHigherBare
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHigherOrdered
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHigherPhysical

/-! `sp:II:dy:bias`. Strong derivatives of both copies, retaining the two weak directions
at every order. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert weakNorm weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private abbrev E := ↥freeSpace

private theorem orbit_higher_directional {k : ℕ} {f : E → ℝ} {x : E} {B d : ℝ}
    (hd : 1 ≤ d) (h : NewtonKernelJets k x f B B B) :
    HighDirectionalJets k x (ContinuousLinearMap.id ℝ E) d f (B*d^2) := by
  have hB := h.nonneg
  have hBd := mul_le_mul_of_nonneg_left hd hB
  rw [mul_one] at hBd
  rw [pow_two,← mul_assoc]
  have hMono := le_mul_of_one_le_right (hB.trans hBd) hd
  refine ⟨h.value.smooth,h.value.mono (hBd.trans hMono),fun v hv =>
    (h.first v).mono ((mul_le_mul_of_nonneg_left hv hB).trans hMono),fun v w hv hw => ?_⟩
  exact (h.second v w).mono
    (mul_le_mul (mul_le_mul_of_nonneg_left hv hB) hw (weakNorm_nonneg _) (hB.trans hBd))

/-- One cap works for all derivative orders. The local price can depend
on the upper dilation bound and the order. Each weak test has norm
at most d, with d at least one. -/
theorem orbit_higher_pair (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀),
      S.blocks.a ≤ a₀ → ∀ {R : ℝ}, 1 ≤ R → ∀ k : ℕ, ∃ d ≥ (1:ℝ), ∃ C > (0:ℝ),
    ∀ᶠ i : ℕ in atTop, ∀ {L : ℝ} (hl : 0 < L), L/scale i ∈ Icc 1 R →
      ∀ z : E, ‖z‖ ≤ 1 → ‖z‖ ≤ newtonPhaseRadius c S.blocks.a →
        L/scale i * strongFree z ≤ 2*(c.mass*S.blocks.a) →
        HighDirectionalJets k z (ContinuousLinearMap.id ℝ E) d
          (orbitHigherBare S.design trial.stages hl i) C := by
  obtain ⟨a₀,ha₀,physical⟩ := orbit_higher_physical c
  refine ⟨a₀,ha₀,?_⟩
  intro A S b ℓ C₀ trial ha R hR k
  let a := S.blocks.a
  let T := ContinuousLinearMap.id ℝ E
  let d := max 1 (‖weakHilbert‖ * 12)
  have hd : 1 ≤ d := le_max_left _ _
  have hd₀ := zero_lt_one.trans_le hd
  have hT : ∀ u, ‖u‖ ≤ 12 → weakNorm (T u) ≤ d :=
    fun u hu => (weakHilbert.le_opNorm u).trans
      ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans (le_max_right _ _))
  have hp : 0 < a := S.blocks.a_pos
  have hScale : 0 < R*d^2 := mul_pos (zero_lt_one.trans_le hR) (pow_pos hd₀ _)
  obtain ⟨D,hD,hEdge⟩ := physical S trial ha hR k
  obtain ⟨M,hM,hProfile⟩ := high_directional_profile E c k hp hScale
  obtain ⟨I,hI,hRead⟩ := high_directional_ordered_read E c k hScale
  obtain ⟨J,hJ,hSine⟩ := high_directional_ordered_fixed k a hI.le
  let B := I + D*d^2
  have hB : 0 < B := by dsimp only [B]; positivity
  have hDB : D*d^2 ≤ B := le_add_of_nonneg_left hI.le
  obtain ⟨G,hG,hCopy⟩ := orbit_higher_ordered c k (b₀ := trial.stages.b₀) hp hB trial.positive
  let Q := 4*(2:ℝ)^k
  let U := G + Q*(1/7 * (Q*J*J))*(G+G)
  have hU : 0 < U := by dsimp only [U,Q]; positivity
  have hTop : Tendsto (fun i => S.design.windows.stage (scale i)) atTop atTop :=
    S.design.windows.unbounded.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  refine ⟨d,hd,Q*M*U,by dsimp only [Q]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop S.blocks.trialPower,hTop.eventually hCopy,hEdge,
    (trial.unbounded.comp hTop).eventually_ge_atTop 1] with i hi copy edge hb₁
  intro L hl hs z hz hz' hMass
  let P := trial.stages
  let j := S.design.windows.stage (scale i)
  let hj := (P.onset i hi).choose
  let W := P.words ⟨j,hj⟩
  let F := S.fit.region.profiles
  have hr : 0 < scale i := by unfold scale; positivity
  have hh : 1 ≤ trialOrderedHeight (b j) := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
  have hSd := mul_le_mul_of_nonneg_right hs.2 (sq_nonneg d)
  let r (q : ℝ) := highPhaseOrdered c F j q hr hl hh
  let u (q : ℝ) (y : E) := newtonOrderedPoint (fun l => r q l y)
  let w (q : ℝ) (y : E) := newtonPhysicalEdge c a (P.start.trans hj) (P.lower j hj)
    (P.upper j hj) (P.widths j hj) (newtonPhaseDilation (div_pos hl hr) y) q
  let v (q : ℝ) (y : E) :=
    newtonOrderedCopyValue c a j (b j) W.saturation W.slack (u q y) (w q y)
  have hRead' (q : ℝ) := hRead F j q hr hl hh T hT hSd z hz
  have hJet (q : ℝ) (hq : 1 ≤ q) : HighDirectionalJets k z T d (v q) G := by
    obtain ⟨raw,sat,unit,reserve⟩ := edge hi hl hs z hz' hMass hq
    refine copy (P.start.trans hj) (P.lower j hj) (P.upper j hj) (P.widths j hj) hb₁
      W (trial.controls ⟨j,hj⟩) (w := w q) (f := r q)
      (fun l => (hRead' q l).mono (le_add_of_nonneg_right (by positivity))) raw
      ((orbit_higher_directional hd sat).mono hDB)
      ((orbit_higher_directional hd unit).mono hDB)
      ((orbit_higher_directional hd reserve).mono ?_)
      (high_ordered_point_bound c F j q hr hl hh hp z hMass)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hDB (Nat.cast_nonneg _)
  have h₁ := hJet 1 le_rfl
  have h₂ := hJet 2 (by norm_num)
  have hSin := (hSine (hRead' 1)).1
  have hSq : HighDirectionalJets k z T d (fun y => trialOrderedSineSymbol a (u 1 y)^2)
      (Q*J*J) := by
    simp only [pow_two]
    exact hSin.mul hSin
  have hPair : HighDirectionalJets k z T d (highPhysicalPair S.design F a i hl
      (P.start.trans hj) (P.lower j hj) (P.upper j hj) (P.widths j hj) W.saturation W.slack) U :=
    (h₁.add ((hSq.const_mul (1/7)).mul (h₁.sub h₂))).mono
      (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/7)])
  have hCoeff : |scale i / L| ≤ 1 := by
    rw [abs_of_pos (div_pos hr hl)]
    exact (div_le_one hl).mpr ((one_le_div hr).mp hs.1)
  have hBase := hProfile hs.1 T hT hSd z hz
  have hBare : orbitHigherBare S.design trial.stages hl i = fun z =>
      movingOrderedWaitTaylorMassProfile c a (L/scale i * strongFree z)^2 *
        (scale i / L * highPhysicalPair S.design F a i hl (P.start.trans hj)
          (P.lower j hj) (P.upper j hj) (P.widths j hj) W.saturation W.slack z) := by
    funext z
    unfold orbitHigherBare
    split
    · rfl
    · exact False.elim (by contradiction)
  rw [hBare]
  exact hBase.mul ((hPair.const_mul _).mono (mul_le_of_le_one_left hU.le hCoeff))

end QG.Scalar.Dynamics.Einstein
