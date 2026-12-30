import QG.Scalar.Fields.Flight.Grazing.FlightGrazingLine
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingKernelStrip
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayChart

/-! A single margin for the signed evolution and both candidate
derivatives. The cap precedes the choice of seed box and annulus. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter Set Metric MeasureTheory ScalarModel ScalarModel.Null Boson Canonical Canonical.Stations
open Canonical.BH.RegularFlow Canonical.StationSources QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingDatePairs
open QG.Scalar.Measurements.Stations
open scoped ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {τ : ℝ}

/-- Use the signed kernel on a longer interval to meet the specified
smallness radius, and then take all derivatives on a compact neighborhood
of the original box. -/
theorem flight_grazing_strip (F : EinsteinFlow c) (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) :
    ∃ d A δ cap : ℝ, F.TangentWindow d A ∧ δ ∈ Ioc 0 d ∧ δ < r ∧ 4*τ < F.time/δ ∧
      0 < cap ∧ ∀ {x : Realized c} {e : Canonical.Background x}
        {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
        (B : SeedBox e hχ b τ center),
      (∀ β ∈ closedBall center B.r, xNorm 6 (energyData c (B.z β)) < cap) →
      let z := fun β => energyData c (seedLabel c χ β)
      ∃ ρ > (0:ℝ), let K := cthickening ρ (closedBall center B.r)
      IsCompact K ∧ Convex ℝ K ∧ K ⊆ B.V ∩ {θ : Param | 0 < θ.1} ∧
      F.KernelDomain z K δ τ ∧
      ∃ M ≥ (1:ℝ), ∀ {θ a : Param} {t h : ℝ},
        θ ∈ closedBall center B.r → ‖a‖ = 1 → h ∈ Ioc 0 ρ → |t| ≤ τ/2 →
        (∀ s ∈ Icc 0 h, θ+s • a ∈ K) ∧
        ∀ {O : Set Param} (Y : SolvedDirection F z O τ a), θ ∈ O →
        let y := fun s : ℝ => F.flow (z (θ+s • a)) t
        ∃ v w : ℝ → Amp, v 0 = Y.value (θ,t) ∧ ∀ s ∈ Icc 0 h,
          SmoothEnergy (y s) ∧ xNorm 6 (y s) ≤ r ∧
          SmoothEnergy (v s) ∧ xNorm 3 (v s) ≤ M ∧ SmoothEnergy (w s) ∧ xNorm 3 (w s) ≤ M ∧
          HasDerivAt (coordinates 2 ∘ y) (coordinates 2 (v s)) s ∧
          HasDerivAt (coordinates 2 ∘ v) (coordinates 2 (w s)) s := by
  let T := max τ (F.time/r)
  have hτT : τ ≤ T := le_max_left ..
  have hT := hτ.trans_le hτT
  obtain ⟨d,A,δ,cap,W,hδ,hTime,hcap,hStrip⟩ := pilotGrazingKernelStrip F hT
  have hSize : δ < r := by
    by_contra! h
    have h₁ : F.time/δ ≤ F.time/r := div_le_div_of_nonneg_left F.sizes.2.1.le hr h
    have h₂ : F.time/r ≤ T := le_max_right ..
    linarith only [hTime,h₁,h₂,hT]
  refine ⟨d,A,δ,cap,W,hδ,hSize,by linarith only [hTime,hτT],hcap,?_⟩
  intro x e χ hχ b center B hB z
  obtain ⟨O,hO,hCover,hIn,hPos,hKer,hC⟩ := hStrip B hB
  obtain ⟨ρ,hρ,hSub⟩ := (isCompact_closedBall center B.r).exists_cthickening_subset_open hO hCover
  let K := cthickening ρ (closedBall center B.r)
  have hK : IsCompact K := (isCompact_closedBall center B.r).cthickening
  have hKernel : F.KernelDomain z K δ τ :=
    fun β hβ => ⟨(hKer β (hSub hβ)).1,(hKer β (hSub hβ)).2.1,
      fun t ht => (hKer β (hSub hβ)).2.2 t (ht.trans hτT)⟩
  refine ⟨ρ,hρ,hK,(convex_closedBall center B.r).cthickening _,
    fun θ hθ => ⟨hIn (hSub hθ),hPos θ (hSub hθ)⟩,hKernel,?_⟩
  have hY (p : Param × ℝ) (hp : p ∈ O ×ˢ Ioo (-T) T) :
      SmoothEnergy (F.flow (z p.1) p.2) := by
    obtain ⟨hs,hb,_⟩ := hKer p.1 hp.1
    have ht := abs_lt.mpr hp.2
    have hwait : |p.2| ≤ F.time/δ := by linarith only [ht,hT,hTime]
    exact ((W.interval hδ hs hb).solved.2 p.2 (abs_le.mp hwait)).2.1
  have hJoint (m : ℕ) : ContDiffOn ℝ 3
      (fun p : Param × ℝ => coordinates m (F.flow (z p.1) p.2)) (O ×ˢ Ioo (-T) T) :=
    (hC m).of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)
  have htτ := half_lt_self hτ
  have hQ : K ×ˢ Icc (-(τ/2)) (τ/2) ⊆ O ×ˢ Ioo (-T) T :=
    Set.prod_mono hSub (Icc_subset_Ioo (neg_lt_neg (htτ.trans_le hτT)) (htτ.trans_le hτT))
  obtain ⟨M,hM,hLine⟩ := flight_grazing_line F hO hY hJoint (hK.prod isCompact_Icc) hQ
  refine ⟨M,hM,?_⟩
  intro θ a t h hθ ha hh ht
  have hseg (s : ℝ) (hs : s ∈ Icc 0 h) : θ+s • a ∈ K := by
    apply closedBall_subset_cthickening hθ ρ
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.1,ha,mul_one]
    exact hs.2.trans hh.2
  refine ⟨hseg,?_⟩
  intro O' Y hθ' y
  obtain ⟨v,w,hv,hvw⟩ := hLine ha hh.1 (fun s hs => ⟨hseg s hs,abs_le.mp ht⟩)
    Y hθ' (abs_lt.mp (ht.trans_lt htτ))
  refine ⟨v,w,hv,?_⟩
  intro s hs
  exact ⟨(hvw s hs).1,((hKernel _ (hseg s hs)).2.2 _ (ht.trans htτ.le)).trans hSize.le,
    (hvw s hs).2⟩

end QG.Scalar.Fields
