import QG.Scalar.Scattering.Products.OrderedGenerator
import QG.Scalar.Scattering.Products.OrderedConfig

/-! The second commutator is scalar. Taking the adjoint of the first
commutator cancels its configuration term on the common finite core. -/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

variable {c : Constants} {x : Realized c} (p : Packets x) (S : Sectors x.H) (T : Op x.H)

variable {S T} {A : Shear c} (hT : OrderedVertex S A T) (hF : x.F = S.fock c.hbar)
  {N m : ℕ} {g : Amp}

include hT hF

private theorem orderedGenerator_pair (B : WhiteBasis) (hg : Amplitude g) (r : realFrameSpace)
    {z y : x.H.E} (hz : z ∈ orderedLow S m) (hm : m+2 ≤ N)
    (hy : y ∈ orderedLow S m) :
    let X := orderedGenerator p S T N g
    let Y := orderedGenerator p S T N (configuration r)
    let a := pairAmp (configuration r) g
    ⟪y, X (Y z) - Y (X z)⟫_ℂ = ⟪y, (a - conj a) • z⟫_ℂ := by
  intro X Y a
  let L := orderedLower S N r
  let R := orderedGenerator p S T N (configuration (orderedLeg A (shift g) r))
  have hR (u : x.H.E) (hu : u ∈ orderedLow S m) :
      L (X u) = X (L u) + (a • u + Complex.I • R u) :=
    orderedGenerator_lower p hT hF hg r hm hu
  have hX {w v : x.H.E} (hw : w ∈ orderedLow S N) (hv : v ∈ orderedLow S N) :
      ⟪X w,v⟫_ℂ = -⟪w,X v⟫_ℂ := (orderedLine_expansion p S T hF hT hg).skew B hg hw hv
  have hY {v : x.H.E} (hv : v ∈ orderedLow S N) : Y v = L.adjoint v - L v :=
    orderedLine_config p S T hF hT r hv
  have hMN : m ≤ N := by omega
  have hzN := orderedLow_mono S hMN hz
  have hyN := orderedLow_mono S hMN hy
  have hxz : X z ∈ orderedLow S N :=
    orderedLow_mono S hm (orderedGenerator_low p hT hF hg hMN hz)
  have hyz : Y z ∈ orderedLow S N :=
    orderedLow_mono S hm (orderedGenerator_low p hT hF (config_valid r) hMN hz)
  have hr : ⟪R y,z⟫_ℂ = -⟪y,R z⟫_ℂ :=
    (orderedLine_expansion p S T hF hT (config_valid _)).skew B (config_valid _) hyN hzN
  have hxy : ⟪y,X (Y z)⟫_ℂ = -⟪X y,Y z⟫_ℂ := by rw [hX hyN hyz, neg_neg]
  rw [inner_sub_right, hxy, hY hzN, hY hxz, inner_sub_right, inner_sub_right,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    hR y hy, hR z hz, inner_add_left, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
    Complex.conj_I, hX (orderedLower_low S N r y) hzN, hX hyN (orderedLower_low S N r z), hr]
  ring

theorem orderedGenerator_config (B : WhiteBasis) (hg : Amplitude g) (r : realFrameSpace)
    (hm : m+6 ≤ N) {z : x.H.E} (hz : z ∈ orderedLow S m) :
    let X := orderedGenerator p S T N g
    let Y := orderedGenerator p S T N (configuration r)
    X (Y z) = Y (X z) + (Complex.I * (⟪r,shift g⟫_ℝ : ℂ)) • z := by
  intro X Y
  have hX : X z ∈ orderedLow S (m+2) :=
    orderedGenerator_low p hT hF hg (by omega) hz
  have hY : Y z ∈ orderedLow S (m+2) :=
    orderedGenerator_low p hT hF (config_valid r) (by omega) hz
  have hz' : z ∈ orderedLow S (m+4) := orderedLow_mono S (by omega) hz
  let a := pairAmp (configuration r) g
  have he : Complex.I * (⟪r,shift g⟫_ℝ : ℂ) = a - conj a := by
    rw [shift_inner r hg]
    change Complex.I * ((2 * a.im : ℝ) : ℂ) = _
    apply Complex.ext <;> simp
    ring
  rw [he, add_comm, ← sub_eq_iff_eq_add]
  let y := X (Y z) - Y (X z) - (a - conj a) • z
  have hy : y ∈ orderedLow S (m+4) :=
    Submodule.sub_mem _ (Submodule.sub_mem _
      (orderedGenerator_low p hT hF hg (by omega) hY)
      (orderedGenerator_low p hT hF (config_valid r) (by omega) hX))
      (Submodule.smul_mem _ _ hz')
  apply sub_eq_zero.mp
  change y = 0
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  change ⟪y, X (Y z) - Y (X z) - (a - conj a) • z⟫_ℂ = 0
  rw [inner_sub_right]
  exact sub_eq_zero.mpr (orderedGenerator_pair p hT hF B hg r hz' (show m+4+2 ≤ N by omega) hy)

end QG.Scalar.Scattering
