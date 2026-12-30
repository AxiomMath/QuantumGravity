import QG.Scalar.Fields.SplitStress.LabSplitGram
import QG.Scalar.Fields.SplitStress.LabSplitPair
import QG.Scalar.Fields.SplitStress.LabSplitShift
import QG.Boson.FreeFlight

/-! Spatial-axis split products on the freely transported exponential vectors. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson QG.Spectral
open QG.Canonical.AppliedStress (fifth)
open private assigned_field_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnPhysicalDifference

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

/-- The spatial pair of the physical split field has the vacuum-subtracted
ordinary coherent symbol at the free offset. -/
theorem labSplitSpatial_pair {c : Constants} {x : Realized c} {F : Factors x}
    (hAssigned : Assigned x F) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b)
    {Y : fifth x → ℝ → Label → x.H.E} {V : Label → x.H.E}
    {T : ℝ → Label → Label → fifth x →ₗ[ℂ] x.H.E}
    (hY : ∀ v s z, Graph (x.D.field z).operator (offset x s v.val) (Y v s z))
    (hV : ∀ z, Graph (x.D.field z).operator x.o (V z))
    (hPair : ∀ s z z' (v w : fifth x), ⟪v.val, T s z z' w⟫_ℂ = ⟪Y v s z, Y w s z'⟫_ℂ)
    (h : Mat3) (u : Test) (i j : Axis) (s : ℝ) (v w : fifth x) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g)
    (hv : x.J.symm v.val = S.expVec f) (hw : x.J.symm w.val = S.expVec g) :
    let z := labSplitAxes c h u
    let A := amplitude c.hbar (z i.succ)
    let B := amplitude c.hbar (z j.succ)
    ⟪v.val, labSplitPair V T s (z i.succ) (z j.succ) w⟫_ℂ =
      (pairAmp (freeFlight s f) A - pairAmp A (freeFlight s g)) *
        (pairAmp B (freeFlight s g) - pairAmp (freeFlight s f) B) *
        Complex.exp (pairAmp f g) := by
  intro z A B
  let p (k : Axis) := z k.succ
  let mode (k : Axis) := amplitude c.hbar (p k)
  let K (k : Axis) := a.field S b (p k)
  let fₛ := freeFlight s f
  let gₛ := freeFlight s g
  let Z := Complex.exp (pairAmp f g)
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hVac₀ : x.o = S.vac := by
    rw [show x.o = x.F.o from x.Q.vacuum, hF]
    rfl
  have hVac : x.o = x.J S.vac :=
    (assigned_field_vacuum hAssigned).symm.trans (congrArg x.J hVac₀)
  have hOff (q : fifth x) {e : Amp} (he : Amplitude e) (hq : x.J.symm q.val = S.expVec e) :
      offset x s q.val = x.J (S.expVec (freeFlight s e)) := by
    change x.J (x.F.free s (x.J.symm q.val)) = _
    rw [hF, hq, S.onFreeFlight c.quantum s he]
  have hGraph (q : fifth x) {e : Amp} (he : Amplitude e)
      (hq : x.J.symm q.val = S.expVec e) (k : Axis) :
      Graph (K k).operator (S.expVec (freeFlight s e)) (x.J.symm (Y q s (p k))) := by
    apply (labSplitGraph_transport a S b hx (p k) _ _).mpr
    rw [← hOff q he hq, x.J.apply_symm_apply]
    exact hY q s (p k)
  have hVacGraph (k : Axis) : Graph (K k).operator S.vac (x.J.symm (V (p k))) := by
    apply (labSplitGraph_transport a S b hx (p k) _ _).mpr
    rw [← hVac, x.J.apply_symm_apply]
    exact hV (p k)
  have hStone (k : Axis) : Stone (K k) (fun t => S.displacement (t • mode k)) :=
    labSplitAxes_spatial_stone a S b h u k
  have hOverlap : ⟪v.val, w.val⟫_ℂ = Z := by
    rw [← x.J.symm.inner_map_map v.val w.val, hv, hw, S.coherent_pair hf hg]
  have hFlight : Complex.exp (pairAmp fₛ gₛ) = Z := calc
    _ = ⟪S.expVec fₛ, S.expVec gₛ⟫_ℂ :=
      (S.coherent_pair (freeFlight_valid s hf) (freeFlight_valid s hg)).symm
    _ = ⟪S.expVec f, S.expVec g⟫_ℂ := by
      rw [show fₛ = freeFlight s f from rfl, show gₛ = freeFlight s g from rfl,
        ← S.onFreeFlight c.quantum s hf, ← S.onFreeFlight c.quantum s hg,
        ← translations_time (S.fock c.hbar) s (S.expVec f),
        ← translations_time (S.fock c.hbar) s (S.expVec g)]
      exact (translations (S.fock c.hbar).charge c.hbar (-s, 0)).inner_map_map _ _
    _ = Z := S.coherent_pair hf hg
  have hOrdered (k l : Axis) :
      ⟪v.val, T s (p k) (p l) w⟫_ℂ - ⟪V (p k), V (p l)⟫_ℂ * Z =
        (pairAmp fₛ (mode k) - pairAmp (mode k) gₛ) *
          (pairAmp (mode l) gₛ - pairAmp fₛ (mode l)) * Z := by
    rw [hPair, ← x.J.symm.inner_map_map (Y v s (p k)) (Y w s (p l)),
      ← x.J.symm.inner_map_map (V (p k)) (V (p l)), ← hFlight]
    exact labSplitGram_sub_vacuum S (amplitude_valid c.quantum _) (amplitude_valid c.quantum _)
      (freeFlight_valid s hf) (freeFlight_valid s hg) (hStone k) (hStone l)
      (hGraph v hf hv k) (hGraph w hg hw l) (hVacGraph k) (hVacGraph l)
  change ⟪v.val, labSplitPair V T s (p i) (p j) w⟫_ℂ =
    (pairAmp fₛ (mode i) - pairAmp (mode i) gₛ) *
      (pairAmp (mode j) gₛ - pairAmp fₛ (mode j)) * Z
  calc
    _ = (1 / 2 : ℂ) *
        ((⟪v.val, T s (p i) (p j) w⟫_ℂ - ⟪V (p i), V (p j)⟫_ℂ * Z) +
          (⟪v.val, T s (p j) (p i) w⟫_ℂ - ⟪V (p j), V (p i)⟫_ℂ * Z)) := by
      simp only [labSplitPair, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
        Submodule.subtype_apply, inner_sub_right, inner_smul_right_eq_smul, inner_add_right,
        Complex.real_smul, hOverlap, Complex.re_eq_add_conj, inner_conj_symm]
      norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    _ = _ := by rw [hOrdered i j, hOrdered j i]; ring

end QG.Scalar.Fields
