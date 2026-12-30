import QG.Scalar.Measurements.NullFaces.Charts.SeedVacuumFace

/-! The incoming flat chart on the whole original physical patch. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.ScalarModel.Null (QuotientPoint polarFrame radialMap Completion Seed)
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open private vacuum_zero_radial vacuum_sum vacuum_areal vacuum_axisClock
  from QG.Scalar.Measurements.NullFaces.Charts.SeedVacuumFace
open private matchedPolar_radial matchedRadialLinear from QG.Scalar.Measurements.NullFaces.Charts.FacePastMatchedNormals

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}

private theorem vacuum_chart_on_patch (P : SeedDiamondRawInputs e (0 : Label) τ b)
    {a : QuotientPoint} (ha : a ∈ P.U ×ˢ (P.S ∩ Ioi 0)) :
    P.q a = ((P.q (a.1,0)).1-a.2,a.2) := by
  have hR := vacuum_areal P a ⟨ha.1,ha.2.1⟩ ha.2.2
  have hSum := vacuum_sum P a.1 ha.1 a.2 ha.2.1
  rw [hR] at hSum
  exact Prod.ext (eq_sub_of_add_eq hSum) hR

/-- At every point of the literal positive-radius patch, the chart is
the flat one with the axis date as clock origin. The expression for the
frame also applies when the clock domain has several components. -/
theorem SeedDiamondRawInputs.vacuum_patch_frame
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ a ∈ D.patch, ∀ n : Space3, ∀ v : QuotientPoint, ∀ w : Space3,
      polarFrame D.q a n v w =
        (-v.1-v.2, v.2 • n + a.2 • (w - ⟪n,w⟫_ℝ • n)) := by
  intro D a ha n v w
  change a ∈ P.U ×ˢ (P.S ∩ Ioi 0) at ha
  change polarFrame P.q a n v w = _
  let T (u : ℝ) := (P.q (u,0)).1
  have hLoc : (fun p : QuotientPoint => (T p.1-p.2,p.2)) =ᶠ[𝓝 a] P.q := by
    filter_upwards [(P.open_u.prod (P.open_s.inter isOpen_Ioi)).mem_nhds ha] with p hp
    exact (vacuum_chart_on_patch P hp).symm
  have hT : HasDerivAt T (-1) a.1 := vacuum_axisClock P a.1 ha.1
  have hFirst := (hT.hasFDerivAt.comp a (hasFDerivAt_fst (𝕜 := ℝ) (p := a))).sub
    (hasFDerivAt_snd (𝕜 := ℝ) (p := a))
  have h := (hFirst.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := a))).congr_of_eventuallyEq hLoc.symm
  have hRad := matchedPolar_radial (n := n) (v := v) h.differentiableAt
  have hQ := vacuum_chart_on_patch P ha
  change fderiv ℝ (fun p => radialMap P.q p n) a v + (0,(P.q a).2 • (w-⟪n,w⟫_ℝ • n)) = _
  rw [show fderiv ℝ (fun p => radialMap P.q p n) a v =
      matchedRadialLinear n (fderiv ℝ P.q a v) by
    simpa [polarFrame, ← Prod.zero_eq_mk] using hRad, h.fderiv, hQ]
  simp [matchedRadialLinear, sub_eq_add_neg]

/-- Both endpoints and every intervening signed-ray date needed for the
positive-radius Bondi integrals belong to the original Green slab. -/
theorem SeedDiamondRawInputs.vacuum_patch_ray_segment
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ a ∈ D.patch,
      let t := (D.q (a.1,0)).1
      D.q a = (t-a.2,a.2) ∧
      ∀ s ∈ Icc 0 a.2, t-s ∈ D.slab := by
  intro D a ha t
  change a ∈ P.U ×ˢ (P.S ∩ Ioi 0) at ha
  have hq := vacuum_chart_on_patch P ha
  change P.q a = ((P.q (a.1,0)).1-a.2,a.2) ∧
    ∀ s ∈ Icc 0 a.2, (P.q (a.1,0)).1-s ∈ Ioo (-τ) τ
  refine ⟨hq,fun s hs => ?_⟩
  have hS : s ∈ P.S :=
    P.convex_s.ordConnected.out (vacuum_zero_radial P) ha.2.1 hs
  rcases eq_or_lt_of_le hs.1 with he | hp
  · subst s
    simpa only [sub_zero] using P.date (a.1,0) ⟨ha.1,hS⟩
  · have h := P.date (a.1,s) ⟨ha.1,hS⟩
    rw [vacuum_chart_on_patch P (a := (a.1,s)) ⟨ha.1,hS,hp⟩] at h
    exact h

end QG.Scalar.Laboratory
