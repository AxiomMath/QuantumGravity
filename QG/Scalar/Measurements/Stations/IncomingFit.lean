import QG.Scalar.Measurements.Stations.Optics.IncomingBracket
import QG.Scalar.Measurements.Stations.Rays.RadialClock
import QG.Scalar.Measurements.Stations.SmoothInteriorFits
import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointTaylor

/-! Interior estimates for the actual registered family. The radial Einstein
equation reconstructs a jointly smooth extension of the clock density from
the original scalar and the inverse of the signed graph. -/

noncomputable section
open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Canonical.Stations
open Geometry.Dirichlet (StationaryEnergy)
open QG.Scalar.Laboratory.PilotGrazingAmbient (seedLabel)
open private prior_positive_strength from QG.Scalar.Measurements.Stations.SeedInteriorFits

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {z : Label} {χ : Test} {hχ : Completion χ} {b τ : ℝ}
  {H : Harmonics} {P : Prior e χ b H} {T : IncomingTube}

private def rayScalar (P : Prior e χ b H) (p : Param × ℝ) :=
  (P.D p.1).field (radialMap (P.D p.1).q (0,p.2) (axis 0))

private theorem rayScalar_eq {θ : Param} {r : ℝ}
    (hr : r ∈ Ioc 0 (P.D θ).rim)
    (hF : DifferentiableAt ℝ (rayScalar P) (θ,r)) :
    Canonical.Null.φr (P.D θ) r = seedFibreDerivative (rayScalar P) (θ,r) := by
  have hArc := (P.D θ).chart.2.1 hr
  have hU : ∀ᶠ s : ℝ in 𝓝 r, (0,s) ∈ (P.D θ).patch :=
    (show Tendsto (fun s : ℝ => ((0 : ℝ),s)) (𝓝 r) (𝓝 (0,r)) from
      (continuous_const.prodMk continuous_id).continuousAt).eventually
        ((P.D θ).chart.1.mem_nhds hArc)
  have hEq : (fun s => (P.D θ).φ (0,s)) =ᶠ[𝓝 r] fun s => rayScalar P (θ,s) := by
    filter_upwards [hU] with s hs
    have h := (P.D θ).chart.2.2.2 (0,s) hs
    exact (h.2.2.2.2 (axis 0) (by simp [axis])).1.symm
  exact hEq.deriv_eq.trans (hF.hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r θ).prodMk (hasDerivAt_id' r))).deriv

/-- The actual closed-radial-interval clock is the restriction of a smooth
function of both parameters and radius. No control of an independent
extension of the physical affine clock is required. -/
theorem seed_density_smooth_extension (B : StationaryEnergy c)
    (hLift : e.lift = B.lift) (hRadius : e.radius ≤ B.radius)
    {W : Set Param} {J : Set ℝ} (hW : IsOpen W) (hJ : IsOpen J)
    (hConv : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hPositive : ∀ θ ∈ W, 0 < θ.1)
    (hLabel : ∀ θ ∈ W, P.z θ = seedLabel c χ θ)
    (hTracks : ∀ θ ∈ W, T.Tracks hχ τ θ (P.D θ))
    (hArc : ∀ θ ∈ W, Icc 0 (P.D θ).rim ⊆ J)
    (hQ : ContDiffOn ℝ ∞ (fun p : Param × ℝ => (P.D p.1).q (0,p.2)) (W ×ˢ J))
    (hDates : ∀ p ∈ W ×ˢ J, ((P.D p.1).q (0,p.2)).1 ∈ (P.D p.1).slab) :
    ∃ k : Param × ℝ → ℝ, ContDiffOn ℝ ∞ k (W ×ˢ J) ∧
      ∀ θ ∈ W, ∀ r ∈ Icc 0 (P.D θ).rim, k (θ,r) = (P.D θ).k (0,r) := by
  have ho := hW.prod hJ
  let f := rayScalar P
  let arg (p : Param × ℝ) := (p.1,radialMap (P.D p.1).q (0,p.2) (axis 0))
  have hArg : ContDiffOn ℝ ∞ arg (W ×ˢ J) :=
    contDiffOn_fst.prodMk (hQ.fst.prodMk (hQ.snd.smul contDiffOn_const))
  have hf : ContDiffOn ℝ ∞ f (W ×ˢ J) := by
    intro p hp
    have h := (seed_fields_contDiffAt_joint B hLift hRadius hW hPositive hLabel hp.1
      (p := (arg p).2) (hDates p hp)).1
    exact (h.comp p (hArg.contDiffAt (ho.mem_nhds hp))).contDiffWithinAt
  let F := seedFibreDerivative f
  let g (p : Param × ℝ) := c.gamma/4 * p.2 * (F p)^2
  have hF : ContDiffOn ℝ ∞ F (W ×ˢ J) := seedFibreDerivative_smooth hW hJ hf
  have hg : ContDiffOn ℝ ∞ g (W ×ˢ J) :=
    (contDiffOn_const.mul contDiffOn_snd).mul (hF.pow 2)
  refine ⟨fun p => Real.exp (p.2 * seedFibreMean g p),
    (contDiffOn_snd.mul (seedFibreMean_smooth hW hJ hConv h0 hg)).exp,?_⟩
  intro θ hθ r hr
  have hRead (s : ℝ) (hs : s ∈ Ioc 0 (P.D θ).rim) :
      Canonical.Null.φr (P.D θ) s = F (θ,s) :=
    rayScalar_eq hs ((hf.contDiffAt (ho.mem_nhds
      ⟨hθ,hArc θ hθ (Ioc_subset_Icc_self hs)⟩)).differentiableAt (by simp))
  have hCont : ContinuousOn (fun s => F (θ,s)) (Icc 0 (P.D θ).rim) :=
    hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hs => ⟨hθ,hArc θ hθ hs⟩)
  change Real.exp (r * seedFibreMean g (θ,r)) = _
  rw [seedFibreMean_mul_eq_integral]
  obtain ⟨E,hs,hE,_⟩ := (hTracks θ hθ).chart
  rw [← hE] at hCont hRead hr ⊢
  exact (radial_clock_integral E hχ hs _ hCont hRead r hr).symm

/-- Accuracy on the occupied field suffices for the full interior test,
with one constant for all disks, scales, input states and designs. -/
theorem fitsInterior_of_seed_tube (B : StationaryEnergy c)
    (hLift : e.lift = B.lift) (hRadius : e.radius ≤ B.radius)
    {V : Set Param} (hV : IsOpen V) (hBox : P.box ⊆ V)
    (hLabel : ∀ θ ∈ V, P.z θ = seedLabel c χ θ)
    (hSpans : T.Spans b V) (hTracks : ∀ θ ∈ V, T.Tracks hχ τ θ (P.D θ))
    {K : Set Four} (hK : interiorCompact P K) (j : ℕ) (C : ℝ) :
    ∃ B₀ > (0 : ℝ), ∀ {N : ℕ} {L C' : ℝ} (T : PilotPlan w P N L C') (β : P.box)
      (ρ : State x.H), C' ≤ C → Accuracy T β ρ →
        fitsInterior T ρ β K j (B₀ * (N : ℝ)^(-4 : ℤ)) := by
  let W := V ∩ {θ : Param | 0 < θ.1}
  have hW : IsOpen W := hV.inter (isOpen_lt continuous_const continuous_fst)
  have hBW : P.box ⊆ W := fun θ hθ => ⟨hBox hθ,prior_positive_strength hθ⟩
  obtain ⟨hRim,d,hd,hArc,hQ,hDates⟩ := IncomingTube.smooth_arc hV hSpans hTracks
  have h0 : (0 : ℝ) ∈ Ioo (-d) (3*b/2) :=
    ⟨neg_lt_zero.mpr hd,div_pos (mul_pos (by norm_num) hSpans.1) (by norm_num)⟩
  obtain ⟨k,hk,heq⟩ := seed_density_smooth_extension B hLift hRadius hW isOpen_Ioo
    (convex_Ioo _ _) h0 (fun _ hθ => hθ.2) (fun θ hθ => hLabel θ hθ.1)
    (fun θ hθ => hTracks θ hθ.1) hArc hQ hDates
  have hMem (p : Param × ℝ) (hp : p ∈ priorRadiusPairs P) :
      W ×ˢ Ioo (-d) (3*b/2) ∈ 𝓝 p :=
    (hW.prod isOpen_Ioo).mem_nhds ⟨hBW hp.1,hArc _ (hBW hp.1) hp.2⟩
  refine exists_fitsInterior_of_seed_smooth_marks B hLift hRadius hV hBox hLabel hK j
    (τ := τ) ?_ (fun θ hθ => hRim.contDiffAt (hW.mem_nhds (hBW hθ)))
    (fun p hp => hk.contDiffAt (hMem p hp)) (fun p hp => hQ.contDiffAt (hMem p hp))
    (fun _ _ => rfl) (fun p hp => heq _ (hBW hp.1) _ hp.2) (fun _ _ => rfl) zero_lt_one ?_ C
  · intro θ hθ
    obtain ⟨E,hs,hE,_⟩ := (hTracks θ (hBox hθ)).chart
    rw [← hE]
    rfl
  · intro θ r hr
    obtain ⟨E,hs,hE,_⟩ := (hTracks _ (hBox θ.property)).chart
    rw [← hE] at hr ⊢
    exact (radial_clock_lower E hχ hs _ (Ioc_subset_Icc_self hr)).1

end QG.Scalar.Measurements.Stations
