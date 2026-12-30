import QG.Scalar.Scattering.Radial.RadialClipForm
import QG.Scalar.Scattering.Radial.RadialCollisionJump
import QG.Spectral.Calculus

/-! A weak commutator on an energy band suffices for the real part of
the signed anticommutator. The radial multiplier must commute with the
weight but it need not preserve the domain of the closed generator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Recognition QG.Spectral

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

def RadialCommutator (x : Realized c) (D : ℝ) (W : Op x.H) (C : ℝ) : Prop :=
  ∀ v ∈ collisionCore x, ∀ w ∈ collisionCore x,
    boundedEnergy x D v → boundedEnergy x D w → ∀ y z, Graph x.K.operator v y →
    Graph x.K.operator (W v) z →
      ‖⟪W w,y⟫_ℂ - ⟪w,z⟫_ℂ‖ ≤ C * ‖W v‖ * ‖w‖

/-- The constant multiplying the sharp-entry price is independent of
the energy, the plateau and the upper clipping level. -/
theorem radialEntries_commutator (r : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {c : Constants} {x : Realized c} {F : Spectral x.H ℕ}
      {K : ℕ} {D B : ℝ}, 0 ≤ B → RadialEntries x F K D B →
      ∀ L, RadialCommutator x D (radialClip F K L r) (C * B) := by
  obtain ⟨C,hC,h⟩ := radialClip_commutator r
  refine ⟨C,hC,?_⟩
  intro c x F K D B hB he L v hv w hw hvD hwD y z hy hz
  obtain ⟨N,_,_,hvN⟩ := hv
  obtain ⟨M,_,_,hwM⟩ := hw
  exact h F K L x.K.operator B hB v w y z N M (he.cut _ _ hvN) (he.cut _ _ hwM)
    (fun i => he.domain i v hvD) (fun i j hij => he.bound i j hij v w hvD hwD) hy hz

theorem radial_weighted_adjoint {H : Hilbert} {W D : Op H}
    (hW : IsSelfAdjoint W) (hd : Commute W D) (u z : H.E) :
    ⟪W u,W (D.adjoint z)⟫_ℂ = ⟪W (D u),W z⟫_ℂ := by
  have had : Commute W D.adjoint := by
    have h := congrArg star hd.eq.symm
    rw [star_mul, star_mul, hW.star_eq] at h
    exact h
  rw [show W (D.adjoint z) = D.adjoint (W z) from DFunLike.congr_fun had.eq z,
    ContinuousLinearMap.adjoint_inner_right,
    show D (W u) = W (D u) from DFunLike.congr_fun hd.symm.eq u]

private theorem generator_symmetric_re {v w y z : x.H.E}
    (hy : Graph x.K.operator v y) (hz : Graph x.K.operator w z) :
    (⟪v,z⟫_ℂ).re = (⟪w,y⟫_ℂ).re := by
  have he := realSymmetric x.K measurable_id ⟨v,hy.choose⟩ ⟨w,hz.choose⟩
  change ⟪x.K.operator ⟨v,hy.choose⟩, w⟫_ℂ = ⟪v,x.K.operator ⟨w,hz.choose⟩⟫_ℂ at he
  rw [hy.choose_spec, hz.choose_spec] at he
  rw [← he, ← inner_conj_symm (𝕜 := ℂ) y w, Complex.conj_re]

/-- Bound the real generator form of the prescribed radial insertion.
The two middle terms cancel by symmetry of the actual collision graph. -/
theorem RadialCommutator.anticommutator {full : Bool} {D C : ℝ} {W B : Op x.H}
    (h : RadialCommutator x D W C) (hC : 0 ≤ C)
    (g : GeneratorLaw p A full) (hW : IsSelfAdjoint W) (hB : B.adjoint = -B)
    (hWB : Commute W B) (hcore : ∀ v ∈ collisionCore x, B v ∈ collisionCore x)
    (henergy : ∀ v, boundedEnergy x D (B v))
    {v y z : x.H.E} (hv : v ∈ collisionCore x) (hEv : boundedEnergy x D v)
    (hw : W v ∈ collisionCore x) (hEw : boundedEnergy x D (W v))
    (hy : Graph x.K.operator v y) (hz : Graph x.K.operator (B v) z) :
    |(⟪W v,W ((-(1/4 : ℂ)) • (B y + z))⟫_ℂ).re| ≤ C * ‖B‖ * ‖W v‖^2 := by
  let a := x.K.operator ⟨W v,g.1 hw⟩
  let b := x.K.operator ⟨B (W v),g.1 (hcore _ hw)⟩
  have ha : Graph x.K.operator (W v) a := ⟨g.1 hw,rfl⟩
  have hb : Graph x.K.operator (B (W v)) b := ⟨g.1 (hcore _ hw),rfl⟩
  have hcomm (q : x.H.E) : W (B q) = B (W q) := DFunLike.congr_fun hWB.eq q
  have h₁ := h v hv (B (W v)) (hcore _ hw) hEv (henergy _) y a hy ha
  have h₂ := h (B v) (hcore _ hv) (W v) hw (henergy _) hEw z b hz
    (by rw [hcomm]; exact hb)
  have herr₁ := (Complex.abs_re_le_norm _).trans h₁
  have herr₂ := (Complex.abs_re_le_norm _).trans h₂
  rw [Complex.sub_re] at herr₁
  rw [Complex.sub_re,generator_symmetric_re ha hb,hcomm v] at herr₂
  have hnorm : C * ‖W v‖ * ‖B (W v)‖ ≤ C * ‖B‖ * ‖W v‖^2 :=
    (mul_le_mul_of_nonneg_left (B.le_opNorm _) (by positivity : 0 ≤ C * ‖W v‖)).trans_eq
      (by ring)
  rw [mul_right_comm] at herr₂
  have e₁ := abs_le.mp (herr₁.trans hnorm)
  have e₂ := abs_le.mp (herr₂.trans hnorm)
  have hf : ⟪W v,W (B y)⟫_ℂ = -⟪W (B (W v)),y⟫_ℂ := by
    rw [hcomm, ← B.adjoint_inner_left, hB, neg_apply, inner_neg_left,
      ← W.adjoint_inner_left, hW.adjoint_eq]
  have he : ⟪W v,W z⟫_ℂ = ⟪W (W v),z⟫_ℂ := by
    rw [← W.adjoint_inner_left, hW.adjoint_eq]
  rw [map_smul,map_add,inner_smul_right,inner_add_right,hf,he,
    show -(1/4 : ℂ) = ((-(1/4) : ℝ) : ℂ) by norm_num,
    Complex.re_ofReal_mul, Complex.add_re, Complex.neg_re]
  have hpos : 0 ≤ C * ‖B‖ * ‖W v‖^2 := by positivity
  exact abs_le.mpr ⟨by linarith only [e₁.1,e₂.2,hpos],by linarith only [e₁.2,e₂.1,hpos]⟩

end QG.Scalar.Scattering
