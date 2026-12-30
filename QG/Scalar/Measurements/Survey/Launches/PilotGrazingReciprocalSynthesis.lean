import QG.Scalar.Measurements.Survey.Rim.PilotGrazingInstalledBank

/-! The truncated complex reciprocal series gives two real slots on the installed bank. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set QG.ScalarModel QG.Boson QG.Boson.Labels QG.Canonical
open Canonical.StationSources QG.Scalar.Geometry QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff InnerProductSpace

set_option autoImplicit false

open private rawInput_smooth from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTTLabel
open private grazingSynthesis_energy grazingSynthesisLabel from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier

private theorem grazingCartesianTensor_sum {I : Type} (s : Finset I)
    (cut : ContDiffBump (0 : Space3)) (i j : Axis) (f : I → Space3 → ℂ)
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) :
    grazingCartesianTensor cut i j (fun y => ∑ n ∈ s, f n y) =
      fun y => ∑ n ∈ s, grazingCartesianTensor cut i j (f n) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using grazingCartesianTensor_linear cut i j (contDiff_const (c := (0 : ℂ)))
      (contDiff_const (c := (0 : ℂ))) 0 0
  | insert n s hn ih =>
    simp only [Finset.sum_insert hn]
    have hs : ContDiff ℝ ∞ (fun y => ∑ k ∈ s, f k y) := ContDiff.sum fun k _ => hf k
    simpa only [one_mul, ih] using grazingCartesianTensor_linear cut i j (hf n) hs 1 1

/-- Real and imaginary series coefficients become cosine and sine
coefficients on the original reciprocal tensors for each physical slot. -/
theorem PilotGrazingInstalledBank.reciprocalSynthesis
    {c : Constants} {x : Realized c} {w : Field x}
    {cut : ContDiffBump (0 : Space3)} {N : ℕ}
    {δ κ₀ radius lo hi α U Cgram Agram ε : ℝ} {z κ : Space3}
    (input : PilotGrazingReciprocalInput cut N δ κ₀ radius lo hi α U Cgram Agram ε z κ)
    {W : PilotGrazingInstalledCosts} {C L d cap err K : ℝ} {rawBand band : Annulus} {E : BumpFrame w}
    (bank : PilotGrazingInstalledBank W N C L K d cap ε err z κ rawBand band input.tensor E)
    (hK : 0 < K) (a : Bool → (Fin 3 → ℤ) → ℂ) :
    let D := δ*ε^4
    let S := pilotGrazingReciprocalSites D (κ₀*(ε^9)⁻¹) radius κ
    let φ := fun s (y : Space3) => ((pilotGrazingCubeTest (D⁻¹ • (y-z)) : ℝ) : ℂ) *
      ∑ n ∈ S, a s n * grazingCarrierPhase (grazingReciprocalSite (2*Real.pi/D) n) y
    ∃ (v : Fin E.n → Bool → ℝ) (q p : TT),
      grazingEnergySynthesis E K v = energyData c ((q,0),(p,0)) ∧
      (∀ i j y, q.val i j y = (grazingCartesianTensor cut i j (φ false) y).re) ∧
      (∀ i j y, p.val i j y = (grazingCartesianTensor cut i j (φ true) y).re) := by
  classical
  intro D S φ
  let Kraw := κ₀*(ε^9)⁻¹
  let scale := (D * Real.sqrt D)⁻¹ * (ε^4)⁻¹ * (Kraw^3)⁻¹
  have hD : 0 < D := input.d_pos
  have hWidth : 0 < ε^4 := pow_pos input.ε_pos 4
  have hRaw : 0 < Kraw := zero_lt_one.trans_le input.K_ge
  have hScale : 0 < scale := by dsimp only [scale]; positivity
  let ξ (n : S) := grazingReciprocalSite (2*Real.pi/D) n.val
  let ψ (n : S) (sine : Bool) (y : Space3) : ℂ :=
    grazingRealModulatedBump pilotGrazingCubeTest z (ξ n) D sine y
  have hψ (n : S) (sine : Bool) : ContDiff ℝ ∞ (ψ n sine) :=
    rawInput_smooth pilotGrazingCubeTest z (ξ n) D sine
  let mode (side : Bool) (n : S) (y : Space3) : ℂ :=
    a side n.val * ψ n false y + (a side n.val * Complex.I) * ψ n true y
  have hMode (side : Bool) (n : S) : ContDiff ℝ ∞ (mode side n) :=
    (contDiff_const.mul (hψ n false)).add (contDiff_const.mul (hψ n true))
  have hφ (side : Bool) : φ side = fun y => ∑ n : S, mode side n y := by
    funext y
    dsimp only [φ]
    rw [Finset.mul_sum, ← Finset.sum_attach, Finset.attach_eq_univ]
    apply Finset.sum_congr rfl
    intro n _
    simp only [mode, ψ, ξ, grazingRealModulatedBump, grazingCarrierPhase,
      Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_mul]
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hTensor (n : S) (sine : Bool) (i j : Axis) (y : Space3) :
      grazingCartesianTensor cut i j (ψ n sine) y =
        ((scale⁻¹ * (input.tensor (n,sine)).val i j y : ℝ) : ℂ) := by
    have h := grazingLiteralTT_component cut pilotGrazingCubeTest pilotGrazingCubeSupport_compact
      pilotGrazingCubeTest_zero z (ξ n) hD Kraw (ε^4) sine input.annular i j y
    change ((input.tensor (n,sine)).val i j y : ℂ) = _ at h
    rw [grazingRawRealTensorComponent, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at h
    change _ = (scale : ℂ) * grazingCartesianTensor cut i j (ψ n sine) y at h
    rw [Complex.ofReal_mul, Complex.ofReal_inv, h, ← mul_assoc, inv_mul_cancel₀, one_mul]
    exact_mod_cast hScale.ne'
  let u (side : Bool) : TT := ∑ n : S,
    ((scale⁻¹ * (a side n.val).re) • input.tensor (n,false) +
      (scale⁻¹ * (-(a side n.val).im)) • input.tensor (n,true))
  have hu (side : Bool) : u side ∈ Submodule.span ℝ (range E.tensor) := by
    rw [bank.span_eq]
    unfold u
    apply Submodule.sum_mem
    intro n _
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self (n,false))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self (n,true))))
  have hComponent (side : Bool) (i j : Axis) (y : Space3) :
      (u side).val i j y = (grazingCartesianTensor cut i j (φ side) y).re := by
    let eval : TT →ₗ[ℝ] ℝ :=
      { toFun := fun t => t.val i j y
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change eval (u side) = _
    simp only [u, map_sum, map_add, map_smul]
    rw [hφ, grazingCartesianTensor_sum Finset.univ cut i j (mode side) (hMode side), Complex.re_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [show grazingCartesianTensor cut i j (mode side n) y =
      a side n.val * grazingCartesianTensor cut i j (ψ n false) y +
        (a side n.val * Complex.I) * grazingCartesianTensor cut i j (ψ n true) y from
      congrFun (grazingCartesianTensor_linear cut i j (hψ n false) (hψ n true)
        (a side n.val) (a side n.val * Complex.I)) y, hTensor, hTensor]
    simp only [eval, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Complex.add_re,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, mul_one, zero_sub]
    ring
  let slotScale (side : Bool) :=
    if side then Real.sqrt (c.hbar * K) else Real.sqrt (c.hbar / K)
  have hSlot (side : Bool) : slotScale side ≠ 0 := by
    cases side
    · exact (Real.sqrt_pos.2 (div_pos c.quantum hK)).ne'
    · exact (Real.sqrt_pos.2 (mul_pos c.quantum hK)).ne'
  have hInstalled (side : Bool) :
      (slotScale side)⁻¹ • u side ∈ Submodule.span ℝ (range E.tensor) :=
    Submodule.smul_mem _ _ (hu side)
  choose coeff hCoeff using fun side => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hInstalled side)
  let v (j : Fin E.n) (side : Bool) : ℝ := coeff side j
  have hSlice (side : Bool) :
      slotScale side • grazingTensorSlice E (fun j => v j side) = ((u side, 0) : Slice) := by
    have h := congrArg Approximation.tensorSlot (hCoeff side)
    simp only [map_sum, map_smul] at h
    have hSlice' : grazingTensorSlice E (fun j => v j side) =
        (slotScale side)⁻¹ • ((u side, 0) : Slice) := h
    rw [hSlice', smul_inv_smul₀ (hSlot side)]
  refine ⟨v, u false, u true, ?_, hComponent false, hComponent true⟩
  rw [grazingSynthesis_energy]
  exact congrArg (energyData c) (Prod.ext (hSlice false) (hSlice true))

end QG.Scalar.Measurements.Stations
