import QG.Scalar.BlackHoles.Barriers.RadialWaves.RaySmooth
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Smooth inverse of the triangular proper-time ray map. -/

noncomputable section

open Set Filter Function QG.ScalarModel QG.ScalarModel.BH
open scoped ContDiff Topology

namespace QG.Scalar.Barriers

def rayStamp (u : Plane → ℝ) (q : Plane) : Plane := (u q,q.2)

private theorem rayStamp_fderiv {u : Plane → ℝ} {p : Plane}
    (hu : DifferentiableAt ℝ u p) {a : ℝ} (ha : a ≠ 0)
    (hd : HasDerivAt (fun s => u (s,p.2)) a p.1) :
    ∃ e : Plane ≃L[ℝ] Plane, HasFDerivAt (rayStamp u) (e : Plane →L[ℝ] Plane) p := by
  let L := fderiv ℝ u p
  let b := L (0,1)
  have hline : HasDerivAt (fun s : ℝ => (s,p.2)) ((1,0) : Plane) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hh := hu.hasFDerivAt.comp_hasDerivAt p.1 hline
  have hLa : L (1,0) = a := hh.unique hd
  have hL (x y : ℝ) : L (x,y) = x*a+y*b := by
    have hxy : ((x,y) : Plane) = x • ((1,0) : Plane) + y • ((0,1) : Plane) := by
      ext <;> simp
    calc
      L (x,y) = L (x • ((1,0) : Plane) + y • ((0,1) : Plane)) := congrArg L hxy
      _ = x*a+y*b := by rw [map_add, map_smul, map_smul, hLa]; rfl
  let A : Plane →L[ℝ] Plane := L.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hA (q : Plane) : A q = (q.1*a+q.2*b,q.2) := Prod.ext (hL q.1 q.2) rfl
  have hAb : Function.Bijective A := by
    constructor
    · intro x y he
      rw [hA, hA] at he
      have hs := congrArg Prod.snd he
      have hs' := congrArg Prod.fst he
      change x.2 = y.2 at hs
      change x.1*a+x.2*b = y.1*a+y.2*b at hs'
      rw [hs, add_left_inj] at hs'
      exact Prod.ext (mul_right_cancel₀ ha hs') hs
    · intro q
      refine ⟨((q.1-q.2*b)/a,q.2), ?_⟩
      rw [hA]
      dsimp
      rw [div_mul_cancel₀ _ ha, sub_add_cancel]
  let e : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofBijective A.toLinearMap hAb).toContinuousLinearEquiv
  have he : (e : Plane →L[ℝ] Plane) = A := ContinuousLinearMap.ext (fun _ => rfl)
  refine ⟨e, ?_⟩
  rw [he]
  exact hu.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt

/-- Injectivity of the solved family on a larger rectangle identifies its
inverse with the smooth local inverse wherever the label derivative is
nonzero. -/
theorem rayStamp_inverse_smooth {u : Plane → ℝ} {R : Set Plane} {p : Plane}
    (hR : R ∈ 𝓝 p) (hinj : InjOn (rayStamp u) R)
    (hu : ContDiffAt ℝ ∞ u p) {a : ℝ} (ha : a ≠ 0)
    (hd : HasDerivAt (fun s => u (s,p.2)) a p.1) :
    ContDiffAt ℝ ∞ (invFunOn (rayStamp u) R) (rayStamp u p) := by
  let F := rayStamp u
  have hF : ContDiffAt ℝ ∞ F p := hu.prodMk contDiff_snd.contDiffAt
  obtain ⟨e, he⟩ := rayStamp_fderiv (hu.differentiableAt (by simp)) ha hd
  let E := hF.toOpenPartialHomeomorph F he (by simp)
  have hpe : p ∈ E.source := hF.mem_toOpenPartialHomeomorph_source he (by simp)
  have hte : F p ∈ E.target := E.map_source hpe
  have hE : E.symm (F p) = p := E.left_inv hpe
  have hcs : ContDiffAt ℝ ∞ E.symm (F p) :=
    hF.to_localInverse he (by simp)
  have hnear : ∀ᶠ y in 𝓝 (F p), E.symm y ∈ R := by
    have ht := hcs.continuousAt.tendsto
    rw [hE] at ht
    exact ht.eventually hR
  refine hcs.congr_of_eventuallyEq ?_
  filter_upwards [hnear, E.open_target.mem_nhds hte] with y hR' hT
  have heq : F (E.symm y) = y := E.right_inv hT
  calc
    invFunOn (rayStamp u) R y = invFunOn (rayStamp u) R (F (E.symm y)) :=
      congrArg (invFunOn (rayStamp u) R) heq.symm
    _ = E.symm y := hinj.leftInvOn_invFunOn hR'

end QG.Scalar.Barriers
