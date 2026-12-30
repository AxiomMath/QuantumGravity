import QG.Scalar.Scattering.LowerClock.LowerAngularJump
import QG.Scalar.Scattering.Radial.RadialClipForm
import QG.Scalar.Scattering.LowerClock.LowerClockTotalAction

/-! The lower-clock operators against the clipped norm of each occupation power. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

variable {c : Constants} {x : Realized c}

open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression

private theorem lowerClip_energy_commute (x : Realized c) {E : Set ℝ} (hE : MeasurableSet E)
    (L r : ℕ) : Commute (radialClip (radialNumber x) 0 L r) (x.F.energy.P E) := by
  refine (radialClip_commute (radialNumber x) 0 L r _ (fun S _ => ?_)).symm
  rw [radialNumber_P_eq]
  exact energy_number_commute x hE ((Set.to_countable S).image _).measurableSet

theorem lowerClip_gate_commute (x : Realized c) (B : ℝ) (L r : ℕ) :
    Commute (radialClip (radialNumber x) 0 L r) (LowerClock.gate x B) := by
  apply ContinuousLinearMap.ext
  intro v
  change radialClip (radialNumber x) 0 L r (LowerClock.gate x B v) =
    LowerClock.gate x B (radialClip (radialNumber x) 0 L r v)
  apply wave_extensionality x.F
  intro n
  filter_upwards [radialClip_wave x 0 L r n (LowerClock.gate x B v),
    radialClip_wave x 0 L r n v, LowerClock.gate_wave x B n v,
    LowerClock.gate_wave x B n (radialClip (radialNumber x) 0 L r v)] with k h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₂, h₃]
  split <;> simp_all

theorem lowerClip_low_commute (x : Realized c) (B : ℝ) (L r : ℕ) :
    Commute (radialClip (radialNumber x) 0 L r) (LowerClock.low x B) :=
  lowerClip_energy_commute x measurableSet_Ioo L r

theorem lowerClip_total_commute {ϑ : Cutoff} {width : ℕ → Option ℝ}
    (T : Carrier x ϑ width) (B : ℝ) (L r : ℕ) :
    Commute (radialClip (radialNumber x) 0 L r) (LowerClock.totalRadial T B) := by
  have hT : Commute (radialClip (radialNumber x) 0 L r) T.op := by
    refine (radialClip_commute (radialNumber x) 0 L r _ (fun S _ => ?_)).symm
    rw [radialNumber_P_eq]
    exact UpperClock.carrier_number_commute T ((Set.to_countable S).image _).measurableSet
  exact ((lowerClip_low_commute x B L r).mul_right hT).mul_right (lowerClip_low_commute x B L r)

theorem lowerClip_finiteCount (L r : ℕ) {n : ℕ} {v : x.H.E} (hv : finiteCount x n v) :
    finiteCount x n (radialClip (radialNumber x) 0 L r v) := by
  let W := radialClip (radialNumber x) 0 L r
  have h := radialClip_commute_event (radialNumber x) 0 L r (Iic n)
  rw [radialNumber_P_Iic] at h
  have he := DFunLike.congr_fun h.symm.eq v
  change x.F.number.P (Iic (n : ℝ)) (W v) = W (x.F.number.P (Iic (n : ℝ)) v) at he
  exact he.trans (congrArg W hv)

private theorem lowerClip_boundedEnergy (L r : ℕ) {D : ℝ} {v : x.H.E}
    (hv : boundedEnergy x D v) : boundedEnergy x D (radialClip (radialNumber x) 0 L r v) := by
  let W := radialClip (radialNumber x) 0 L r
  have he := DFunLike.congr_fun (lowerClip_energy_commute x (E := Iic D) measurableSet_Iic L r).symm.eq v
  change x.F.energy.P (Iic D) (W v) = W (x.F.energy.P (Iic D) v) at he
  exact he.trans (congrArg W hv)

private def lowerClip_slice (i : ℕ) {v : x.H.E} (hv : v ∈ collisionCore x) :
    collisionCoreSubmodule x := by
  refine ⟨x.F.number.P {(i : ℝ)} v, ?_⟩
  obtain ⟨_, D, hE, _⟩ := hv
  refine ⟨i, D, ?_, ?_⟩
  · have he := DFunLike.congr_fun
      (energy_number_commute x (I := Iic D) measurableSet_Iic (measurableSet_singleton (i : ℝ))).eq v
    change x.F.energy.P (Iic D) (x.F.number.P {(i : ℝ)} v) =
      x.F.number.P {(i : ℝ)} (x.F.energy.P (Iic D) v) at he
    exact he.trans (congrArg (x.F.number.P {(i : ℝ)}) hE)
  · change (x.F.number.P (Iic (i : ℝ)) * x.F.number.P {(i : ℝ)}) v =
      x.F.number.P {(i : ℝ)} v
    rw [← x.F.number.inter _ _ measurableSet_Iic (measurableSet_singleton (i : ℝ)),
      inter_eq_right.mpr (singleton_subset_iff.mpr (show (i : ℝ) ∈ Iic (i : ℝ) by simp))]

private theorem lowerClip_slice_sharp (i : ℕ) {v : x.H.E} (hv : v ∈ collisionCore x) :
    x.F.number.P {(i : ℝ)} (lowerClip_slice i hv) = lowerClip_slice i hv := by
  change (x.F.number.P {(i : ℝ)} * x.F.number.P {(i : ℝ)}) v = x.F.number.P {(i : ℝ)} v
  rw [← x.F.number.inter _ _ (measurableSet_singleton (i : ℝ))
    (measurableSet_singleton (i : ℝ)), inter_self]

/-- The real part of the weighted angular pairing has a bound independent
of the upper clip. -/
theorem lowerAngularClip {p : Packets x} {A : CollisionData} {ϑ : Cutoff}
    {d : ActiveBands.Data} {B : ℝ} (G : LowerClockGatedOperator p A ϑ d B)
    (hr : A.ratio = ratio) (hs : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A) (r : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ L : ℕ, ∀ v ∈ collisionCore x,
      let W := radialClip (radialNumber x) 0 L r
      |(⟪W v, W (G.op v)⟫_ℂ).re| ≤ C * ‖W v‖^2 := by
  obtain ⟨D, hD, hjump⟩ := lowerAngularJump G hr hs hrows
  obtain ⟨C, hC, hcomm⟩ := radialClip_commutator_bounded r
  refine ⟨C*D, mul_nonneg hC hD, ?_⟩
  intro L v hv W
  let w := W v
  obtain ⟨N, E, hE, hN⟩ := hv
  have hwN : finiteCount x N w := lowerClip_finiteCount L r hN
  have hwE : boundedEnergy x E w := lowerClip_boundedEnergy L r hE
  have hvCore : v ∈ collisionCore x := ⟨N, E, hE, hN⟩
  have hwCore : w ∈ collisionCore x := ⟨N, E, hwE, hwN⟩
  have hproj : (radialNumber x).P (Iic N) v = v := by rwa [radialNumber_P_Iic]
  have hprojW : (radialNumber x).P (Iic N) w = w := by rwa [radialNumber_P_Iic]
  have hoff (i j : ℕ) (_ : i ≠ j) :
      ‖⟪(radialNumber x).P {j} w, G.op ((radialNumber x).P {i} v)⟫_ℂ‖ ≤
        D * ((1+max 0 i : ℕ) : ℝ) * Real.exp (-|(i : ℝ)-j|) *
          ‖(radialNumber x).P {i} v‖ * ‖(radialNumber x).P {j} w‖ := by
    simp only [radialNumber_P_eq, Set.image_singleton]
    have he := hjump i j (lowerClip_slice i hvCore) (lowerClip_slice j hwCore)
      (lowerClip_slice_sharp i hvCore) (lowerClip_slice_sharp j hwCore)
    change ‖⟪x.F.number.P {(j : ℝ)} w, G.op (x.F.number.P {(i : ℝ)} v)⟫_ℂ‖ ≤
      D * Real.exp (-|(i : ℝ)-j|) * ‖x.F.number.P {(i : ℝ)} v‖ *
        ‖x.F.number.P {(j : ℝ)} w‖ at he
    refine he.trans ?_
    have hfactor : 1 ≤ ((1+max 0 i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 1 (max 0 i)
    have hD' : D ≤ D * ((1+max 0 i : ℕ) : ℝ) := le_mul_of_one_le_right hD hfactor
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD' (Real.exp_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
  have hbound := hcomm (radialNumber x) 0 L G.op D hD v w N N hproj hprojW hoff
  have hzero : (⟪w, G.op w⟫_ℂ).re = 0 := by
    have he := G.op.adjoint_inner_left w w
    rw [G.skew] at he
    change ⟪-(G.op w), w⟫_ℂ = ⟪w, G.op w⟫_ℂ at he
    rw [inner_neg_left] at he
    have hconj := inner_conj_symm (𝕜 := ℂ) (G.op w) w
    have h := congrArg Complex.re he
    have h' := congrArg Complex.re hconj
    simp only [Complex.neg_re, Complex.conj_re] at h h'
    linarith
  have hform : (⟪W v, W (G.op v)⟫_ℂ).re =
      (⟪W w, G.op v⟫_ℂ - ⟪w, G.op (W v)⟫_ℂ).re := by
    have hAdj : W.adjoint = W := (radialClip_selfAdjoint (radialNumber x) 0 L r).adjoint_eq
    rw [← W.adjoint_inner_left, hAdj, Complex.sub_re, show W v = w from rfl, hzero, sub_zero]
  rw [hform]
  exact (Complex.abs_re_le_norm _).trans (hbound.trans_eq (by simp only [w, W, pow_two, mul_assoc]))

end QG.Scalar.Scattering
