import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAmplitude

/-! The exceptional scalar amplitudes and the odd shift, in the units of
the signed reads. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private monopoleG monopoleS from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedMasterEven_angular_ge from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven
open private seedMasterReduced_radial_const seedMasterReduced_mixed_const
  seedMasterReduced_radial_congr seedMasterReduced_radius_wave
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus
open private seedMasterAnnularPiece_slices_congr
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAnnularPiece

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b s : ℝ} {χ : Test} {θ : Param} {positive : Bool}
  {P : SeedDiamondRawInputs e z τ b} {hχ : Completion χ} {hz : Seed c χ θ z}
  {O : Set QuotientPoint} {Y : ModeIndex → QuotientPoint → ℝ}

namespace SeedMasterAmplitude

private theorem scalarWave (M : SeedMasterAnnularModes P positive s O Y)
    {j : ModeIndex} (hl : j.degree < 2) {r : ℝ} (hr : r ∈ Ioo 0 P.rim) :
    let T (q : QuotientPoint) := Real.sqrt c.hbar * Y j q
    ∀ᶠ p in 𝓝 (s*(P.rim-r),r), 2*radialSliceDeriv (angularSliceDeriv T) p =
      radialSliceDeriv (fun q => monopoleD P q*radialSliceDeriv T q) p +
        seedMasterSinglePotential P positive j p * T p := by
  intro T
  have hF : (fun q => monopoleD P q*radialSliceDeriv T q) = fun q =>
      Real.sqrt c.hbar*(monopoleD P q*radialSliceDeriv (Y j) q) := by
    funext q
    dsimp only [T]
    rw [seedMasterReduced_radial_const,mul_left_comm]
  filter_upwards [M.single j (.inr hl) r hr] with p h
  rw [hF]
  dsimp only [T]
  rw [seedMasterReduced_mixed_const,seedMasterReduced_radial_const]
  linear_combination Real.sqrt c.hbar * h

private theorem column_low {j : ModeIndex} (hl : j.degree < 2) (c : Constants)
    (Y : ModeIndex → QuotientPoint → ℝ) (p : QuotientPoint) :
    seedMasterBackColumn c j Y p = ![0,Real.sqrt c.hbar * Y j p] := by
  simp [seedMasterBackColumn,hl.not_ge]

/-- Recover the scalar, lapse, and clock at degree zero with the actual
monopole orbit defect and unnormalized moment. -/
theorem monopole (A : SeedMasterAnnularChart P hχ hz true s O)
    (M : SeedMasterAnnularModes P true s O Y)
    {j : ModeIndex} (hj : j.type = .scalar) (hd : j.degree = 0) :
    ∃ v : SeedMasterAmplitude, v.Realizes P hχ hz true s Y j := by
  obtain ⟨L,hL⟩ := A.curved rfl
  let g := monopoleG P
  let T (q : QuotientPoint) := Real.sqrt c.hbar * Y j q
  let t := seedMasterTiltedPrimitive s P.rim (fun q => -2*radialSliceDeriv T q/g q)
  let H (q : QuotientPoint) := T q + g q*t q
  let n (q : QuotientPoint) := (g q)^2*t q
  let ψ (q : QuotientPoint) := H q/q.2
  let ℓ (q : QuotientPoint) := angularSliceDeriv t q + monopoleS P q*t q +
    monopoleD P q*radialSliceDeriv T q/g q + seedMonopoleC₁ P q*T q/(g q)^2
  let w (q : QuotientPoint) := P.fields.V q*ℓ q + c.gamma/2*
    ((2*g q - P.fields.V q*radialSliceDeriv P.fields.φ q)*H q - n q)
  have hT : ContDiff ℝ ∞ T := contDiff_const.mul (M.regular j).1
  have hl : j.degree < 2 := by omega
  have ha : angular j = 0 := by simp [angular,hd]
  refine ⟨⟨0,ψ,0,ℓ,w⟩,?_⟩
  intro r hr p₀
  have hEq := scalarWave M hl hr
  simp only [seedMasterSinglePotential,hj,hd,ite_true,Bool.true_eq_false,ite_false,
    show (Species.scalar = Species.odd) = False by decide] at hEq
  obtain ⟨V,hV,h₀,hVL,hψ,hℓ,hw,hRows,hZero⟩ :=
    seedMasterBackMonopole P hχ hz L A.slope hT (hL (A.graph r hr).1) hEq
  constructor
  · filter_upwards [hV.mem_nhds h₀] with p hp
    have hNear : ∀ᶠ q in 𝓝 p, q ∈ V := hV.mem_nhds hp
    have hn : n =ᶠ[𝓝 p] seedMasterMonopoleMomentum P ψ ℓ w :=
      hNear.mono fun q hq => (hRows q hq).2.2.2.2.1
    have ht : (fun q => n q/(g q)^2) =ᶠ[𝓝 p]
        fun q => seedMasterMonopoleMomentum P ψ ℓ w q/(g q)^2 :=
      hn.mono fun q hq => congrArg (· / (g q)^2) hq
    have hu := (seedMasterAnnularPiece_slices_congr ht).2
    have hr' := (seedMasterAnnularPiece_slices_congr (show
      (fun q => q.2*ψ q-g q*(n q/(g q)^2)) =ᶠ[𝓝 p] fun q =>
        q.2*ψ q-g q*(seedMasterMonopoleMomentum P ψ ℓ w q/(g q)^2) from
      ht.mono fun q hq => congrArg (fun a => q.2*ψ q-g q*a) hq)).1
    obtain ⟨hW,h₁,h₂,h₃,_,h₅⟩ := hRows p hp
    have hDef : seedMasterMonopoleDefect P (fun q => q.2*ψ q) n ℓ p = 0 := h₃
    unfold seedMasterMonopoleDefect at hDef
    dsimp only at hDef
    change p.2*ψ p-g p*(n p/(g p)^2) = T p at h₅
    rw [hn.eq_of_nhds] at h₅
    refine ⟨⟨contDiffAt_const,hψ.contDiffAt hNear,contDiffAt_const,
      hℓ.contDiffAt hNear,hw.contDiffAt hNear⟩,?_⟩
    rw [ite_eq_right (show j.type ≠ .odd by simp [hj])]
    simp only [EvenAt,evenColumn,ha,hd,ite_true,Bool.true_eq_false,false_and,ite_false,
      column_low hl]
    refine ⟨⟨hW,trivial,trivial,L.g_ne (hVL hp),h₁,h₂,?_⟩,?_⟩
    · dsimp only [g] at hu hr'
      rw [hu,hr',hn.eq_of_nhds] at hDef
      exact hDef
    · exact congrArg (fun y : ℝ => (![0,y] : Duo)) h₅
  · intro hY _
    have hZ : T =ᶠ[𝓝 p₀] 0 := by
      filter_upwards [hY] with q hq
      exact (congrArg (Real.sqrt c.hbar * ·) hq).trans (mul_zero _)
    obtain ⟨h₁,h₂,h₃⟩ := hZero hZ
    exact ⟨EventuallyEq.rfl,h₁,EventuallyEq.rfl,h₂,h₃⟩

/-- Recovery of the axial potential from the signed odd normalization. -/
theorem odd (A : SeedMasterAnnularChart P hχ hz positive s O)
    (M : SeedMasterAnnularModes P positive s O Y)
    {j : ModeIndex} (hj : j.type = .odd) :
    ∃ v : SeedMasterAmplitude, v.Realizes P hχ hz positive s Y j := by
  let a := angular j
  let k := oddScale c a
  let Q (q : QuotientPoint) := q.2*Y j q/k
  let X := seedMasterTiltedPrimitive s P.rim (fun q => radialSliceDeriv Q q/((a-2)*q.2^2))
  let U (q : QuotientPoint) := (monopoleD P q*radialSliceDeriv Q q-angularSliceDeriv Q q)/
    ((a-2)*q.2^2)-angularSliceDeriv X q
  have ha : 2 < a := lt_of_lt_of_le (by norm_num)
    (seedMasterEven_angular_ge (j.high (by simp [hj])))
  have hk : k ≠ 0 := neg_ne_zero.mpr (div_ne_zero
    (Real.sqrt_pos.mpr (div_pos (by linarith : 0 < a) (sub_pos.mpr ha))).ne'
    (Real.sqrt_pos.mpr (mul_pos (QG.Geometry.gamma_pos c) c.quantum)).ne')
  refine ⟨⟨X,0,U,0,0⟩,?_⟩
  intro r hr p₀
  have hWave := M.single j (.inl hj) r hr
  have h := P.seedMaster_backOdd hχ hz ha hk A.slope (Y j) (M.regular j).1
    (A.patch (A.graph r hr).1)
  obtain ⟨⟨V,hV,h₀,_,hX,hU,hRows⟩,hZero⟩ := h (by
    filter_upwards [hWave] with p hp
    rw [hp,seedMasterSinglePotential,ite_eq_left hj]
    change _ = _ - (a*P.fields.k p-3*(P.fields.k p-monopoleD P p))*Y j p/p.2^2
    dsimp only [a]
    ring)
  constructor
  · filter_upwards [hV.mem_nhds h₀] with p hp
    have hNear := hV.mem_nhds hp
    obtain ⟨_,hRead,hRows'⟩ := hRows p hp
    refine ⟨⟨hX.contDiffAt hNear,contDiffAt_const,hU.contDiffAt hNear,
      contDiffAt_const,contDiffAt_const⟩,?_⟩
    rw [ite_eq_left hj]
    exact ⟨⟨rfl,rfl,rfl,hRows'⟩,hRead⟩
  · intro hY _
    obtain ⟨hx,hu⟩ := hZero hY
    exact ⟨hx,EventuallyEq.rfl,hu,EventuallyEq.rfl,EventuallyEq.rfl⟩

/-- The flat low harmonics need only the scalar perturbation. No division
by the background scalar gradient is used in this chart. -/
theorem flat (A : SeedMasterAnnularChart P hχ hz false s O)
    (M : SeedMasterAnnularModes P false s O Y)
    {j : ModeIndex} (hj : j.type = .scalar) (hl : j.degree < 2) :
    ∃ v : SeedMasterAmplitude, v.Realizes P hχ hz false s Y j := by
  let T (q : QuotientPoint) := Real.sqrt c.hbar * Y j q
  let ψ (q : QuotientPoint) := T q/q.2
  let Z (q : QuotientPoint) := q.2*ψ q
  let D := monopoleD P
  have ha : angular j ≤ 2 := by
    rcases (show j.degree = 0 ∨ j.degree = 1 by omega) with h|h <;> norm_num [angular,h]
  have hrO (p : QuotientPoint) (hp : p ∈ O) : p.2 ≠ 0 :=
    (show 0 < p.2 from (A.patch hp).2.2).ne'
  have hd (p : QuotientPoint) (hp : p ∈ O) : D p = 1 := by
    change P.fields.V p/p.2 = 1
    rw [(A.flat rfl p hp).2.2.1,div_self (hrO p hp)]
  have hT : ContDiff ℝ ∞ T := contDiff_const.mul (M.regular j).1
  have hψ : ContDiffOn ℝ ∞ ψ O := hT.contDiffOn.div contDiffOn_snd hrO
  have hZ (q : QuotientPoint) (hq : q ∈ O) : Z q = T q :=
    mul_div_cancel₀ _ (hrO q hq)
  refine ⟨⟨0,ψ,0,0,0⟩,?_⟩
  intro r hr p₀
  constructor
  · filter_upwards [A.isOpen.mem_nhds (A.graph r hr).1,scalarWave M hl hr] with p hp hW
    have hNear : ∀ᶠ q in 𝓝 p, q ∈ O := A.isOpen.mem_nhds hp
    have hψp := hψ.contDiffAt hNear
    refine ⟨⟨contDiffAt_const,hψp,contDiffAt_const,contDiffAt_const,contDiffAt_const⟩,?_⟩
    rw [ite_eq_right (show j.type ≠ .odd by simp [hj])]
    refine ⟨⟨⟨fun h => (ha.not_gt h).elim,?_⟩,?_⟩,?_⟩
    · have hN := hrO p hp
      have hD : D =ᶠ[𝓝 p] fun _ => 1 := hNear.mono hd
      have hD₁ : radialSliceDeriv D p = 0 :=
        (seedMasterReduced_radial_congr hD).trans (deriv_const _ _)
      have hT₀ : Z =ᶠ[𝓝 p] T := hNear.mono hZ
      have hTZ := hT₀.eventuallyEq_nhds
      have hU : angularSliceDeriv Z =ᶠ[𝓝 p] angularSliceDeriv T :=
        hTZ.mono fun _ hq => (seedMasterAnnularPiece_slices_congr hq).2
      have hF : (fun q => D q*radialSliceDeriv Z q) =ᶠ[𝓝 p]
          (fun q => D q*radialSliceDeriv T q) := hTZ.mono fun q hq =>
        congrArg (D q * ·) (seedMasterReduced_radial_congr hq)
      have hV : (fun q => q.2*P.fields.V q*radialSliceDeriv ψ q) =ᶠ[𝓝 p]
          fun q => q.2^2*D q*radialSliceDeriv ψ q := hNear.mono fun q hq => by
        dsimp only
        rw [hd q hq,(A.flat rfl q hq).2.2.1,pow_two,mul_one]
      have hDiff : DifferentiableAt ℝ D p :=
        differentiableAt_const (1:ℝ) |>.congr_of_eventuallyEq hD
      have hP := seedMasterReduced_radius_wave hDiff (hψp.of_le (by simp)) hN
      rw [← seedMasterReduced_radial_congr hV,seedMasterReduced_radial_congr hF,hD₁,
        zero_mul,sub_zero] at hP
      have hV₀ : radialSliceDeriv (fun q => q.2*(0:ℝ)*radialSliceDeriv P.fields.φ q) p = 0 := by
        simp [radialSliceDeriv]
      have hPot : seedMasterSinglePotential P false j p = -angular j/p.2^2 := by
        simp [seedMasterSinglePotential,hj]
      change 2*radialSliceDeriv (angularSliceDeriv T) p =
        radialSliceDeriv (fun q => D q*radialSliceDeriv T q) p +
          seedMasterSinglePotential P false j p * T p at hW
      rw [hPot,← hZ p hp] at hW
      change 2*p.2*radialSliceDeriv (angularSliceDeriv Z) p =
        radialSliceDeriv (fun q => q.2*P.fields.V q*radialSliceDeriv ψ q) p -
          angular j*P.fields.k p*ψ p +
          radialSliceDeriv (fun q => q.2*(0:ℝ)*radialSliceDeriv P.fields.φ q) p +
            angular j*p.2^2*0*radialSliceDeriv P.fields.φ p
      rw [seedMasterReduced_radial_congr hU,hV₀,(A.flat rfl p hp).2.1]
      dsimp only [Z] at hW
      linear_combination (norm := (field_simp [hN]; ring)) p.2*hW - p.2*hP
    · rw [ite_eq_left (show false = false ∧ j.degree < 2 from ⟨rfl,hl⟩)]
      exact ⟨rfl,rfl,rfl,rfl⟩
    · rw [evenColumn,ite_eq_left (show false = false ∧ j.degree < 2 from ⟨rfl,hl⟩),column_low hl]
      exact congrArg (fun y : ℝ => (![0,y] : Duo)) (hZ p hp)
  · intro hY _
    refine ⟨EventuallyEq.rfl,?_,EventuallyEq.rfl,EventuallyEq.rfl,EventuallyEq.rfl⟩
    filter_upwards [hY] with q hq
    change Real.sqrt c.hbar * Y j q / q.2 = 0
    rw [show Y j q = 0 from hq,mul_zero,zero_div]

end SeedMasterAmplitude

end QG.Scalar.Measurements.Stations
