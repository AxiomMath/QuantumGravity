import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialActiveEnergy
import QG.Scalar.Scattering.LowerClock.LowerClockGatedOperator

/-! Support of the exact adjusted lower angular series. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Scattering Canonical LogMass
open Canonical.LowerClock (cut)

open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private lowerClock_freeTotal_append from QG.Scalar.Scattering.LowerClock.LowerClockConjugatePhase
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate

set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ}

private theorem rareReturn_activeRadial_conservingLift_zero (ϑ : Cutoff) {w : ℝ}
    (hw : WidthValid (some w)) (m l n : ℕ) (K : KernelRS (2+m) (2+l))
    {h : ℝ} {u v : x.H.E} (hu : boundedEnergy x h u)
    (hv : ∀ᵐ k ∂volume, (freeTotal c.hbar k).1 ≤ Real.exp 1*h → x.F.wave (2+l+n) v k = 0) :
    RadialForms.lifted x (RadialForms.active p ϑ (some w) K) n u v = 0 := by
  let ν : Measure (Shell n) := volume
  let μ := p.measure (2+m) (2+l)
  have hμ : Conservation μ := p.coarea _ _ (by omega) (by omega)
  let : SigmaFinite μ := conservation_sigmaFinite hμ
  obtain ⟨hL, hR⟩ := ae_shell_projections hμ (local_marginals hμ)
  let F (r : ℕ) (z : Shell n × Shell r) := (total z.2 + freeTotal c.hbar z.1).1
  let J (r : ℕ) (z : Shell n × Shell r) := (z.1, c.hbar⁻¹ • z.2)
  have hJ (r : ℕ) : QuasiMeasurePreserving (J r) (ν.prod volume) (ν.prod volume) :=
    QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id ν)
      (quasiMeasurePreserving_smul _ (inv_ne_zero c.quantum.ne'))
  have hraw (s : ℕ) (u' : x.H.E) (a : Spins n) (pred : ℝ → Prop)
      (hu' : ∀ᵐ k ∂volume, pred (freeTotal c.hbar k).1 → x.F.wave (2+s+n) u' k = 0) :
      ∀ᵐ z ∂ν.prod (volume : Measure (Shell (2+s))), pred (F (2+s) z) →
        spectator x u' z.1 a z.2 = 0 := by
    have hmap := (append_swap_volume_preserving (2+s) n).quasiMeasurePreserving.comp (hJ (2+s))
    filter_upwards [hmap.ae hu'] with z hz he
    have hE := lowerClock_freeTotal_append c z.2 z.1
    have hzero := hz (show pred (freeTotal c.hbar (Fin.append (c.hbar⁻¹ • z.2) z.1)).1
      from hE.symm ▸ he)
    funext i
    simp only [spectator, invariant]
    change (jac c z.2 : ℂ) *
      x.F.wave (2+s+n) u' (Fin.append (c.hbar⁻¹ • z.2) z.1) (Fin.append i a) = 0
    change x.F.wave (2+s+n) u' (Fin.append (c.hbar⁻¹ • z.2) z.1) = 0 at hzero
    rw [hzero, Pi.zero_apply, mul_zero]
  have htrans (s : ℕ) (u' : x.H.E) (a : Spins n) (I O : ℝ → Prop)
      (hsep : ∀ a b : ℝ, a ≤ Real.exp 1 * b → b ≤ Real.exp 1 * a → O a → I b)
      (hu' : ∀ᵐ k ∂volume, I (freeTotal c.hbar k).1 → x.F.wave (2+s+n) u' k = 0) :
      ∀ᵐ z ∂ν.prod (volume : Measure (Shell (2+s))), O (F (2+s) z) →
        transform ϑ (some w) (spectator x u' z.1 a) z.2 = 0 := by
    filter_upwards [(hJ (2+s)).ae (rareReturn_activeRadial_energySeparation ϑ hw s n a I O hsep hu')]
      with z hz he
    have hE := lowerClock_freeTotal_append c z.2 z.1
    have hz' := hz (show O (freeTotal c.hbar (Fin.append (c.hbar⁻¹ • z.2) z.1)).1
      from hE.symm ▸ he)
    simpa only [J, smul_inv_smul₀ c.quantum.ne'] using hz'
  unfold RadialForms.lifted
  rw [Finset.sum_eq_zero, mul_zero]
  intro a _
  have hU := hraw m u a (h < ·) ((boundedEnergy_iff h u).mp hu (2+m+n))
  have hV := hraw l v a (· ≤ Real.exp 1*h) hv
  have hTU := htrans m u a (h < ·) (Real.exp 1*h < ·) (fun _ _ hr _ ho =>
    lt_of_not_ge fun hb => ho.not_ge (hr.trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)))
    ((boundedEnergy_iff h u).mp hu (2+m+n))
  have hTV := htrans l v a (· ≤ Real.exp 1*h) (· ≤ h) (fun _ _ _ hr ho =>
    hr.trans (mul_le_mul_of_nonneg_left ho (Real.exp_pos _).le)) hv
  let idν := QuasiMeasurePreserving.id ν
  have heq := (quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae hμ.1
  have hz : ∀ᵐ z : Shell n × (Shell (2+m) × Shell (2+l)) ∂ν.prod μ,
      let U := spectator x u z.1 a
      let V := spectator x v z.1 a
      contraction K U (transform ϑ (some w) V) z.2 = 0 ∧
        contraction K (transform ϑ (some w) U) V z.2 = 0 := by
    filter_upwards [(QuasiMeasurePreserving.prodMap idν hL).ae hU, (QuasiMeasurePreserving.prodMap idν hR).ae hV,
      (QuasiMeasurePreserving.prodMap idν hL).ae hTU, (QuasiMeasurePreserving.prodMap idν hR).ae hTV, heq]
      with z hu' hv' htu htv he
    have hE : F (2+m) (z.1,z.2.1) = F (2+l) (z.1,z.2.2) := by
      unfold F
      rw [he.2.2]
    constructor
    · by_cases hsoft : F (2+m) (z.1,z.2.1) ≤ h
      · have hzero := htv (hE ▸ hsoft)
        change transform ϑ (some w) (spectator x v z.1 a) z.2.2 = 0 at hzero
        simp [contraction, hzero]
      · have hzero := hu' (lt_of_not_ge hsoft)
        change spectator x u z.1 a z.2.1 = 0 at hzero
        simp [contraction, hzero]
    · by_cases hsoft : F (2+m) (z.1,z.2.1) ≤ Real.exp 1*h
      · have hzero := hv' (hE ▸ hsoft)
        change spectator x v z.1 a z.2.2 = 0 at hzero
        simp [contraction, hzero]
      · have hzero := htu (lt_of_not_ge hsoft)
        change transform ϑ (some w) (spectator x u z.1 a) z.2.1 = 0 at hzero
        simp [contraction, hzero]
  have hAE : (fun k : Shell n => RadialForms.active p ϑ (some w) K
      (spectator x u k a) (spectator x v k a)) =ᵐ[ν] 0 := by
    filter_upwards [ae_ae_of_ae_prod hz] with k hk
    unfold RadialForms.active RadialForms.entry
    rw [integral_congr_ae (hk.mono fun _ h => h.1), integral_congr_ae (hk.mono fun _ h => h.2)]
    simp
  simpa only [Pi.zero_apply, integral_zero] using integral_congr_ae hAE

private theorem rareReturn_adjusted_band_separated (j N : ℕ) {h : ℝ} {u v : x.H.E}
    (hu : boundedEnergy x h u)
    (hv : ∀ n, ∀ᵐ k ∂volume, (freeTotal c.hbar k).1 ≤ Real.exp 1*h → x.F.wave n v k = 0) :
    LowerClock.band p A ϑ d j N u v = 0 := by
  unfold LowerClock.band
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb =>
    Finset.sum_eq_zero fun k hk => ?_
  obtain ⟨m, hm⟩ : ∃ m, a-k = 2+m := ⟨a-k-2, by have := Finset.mem_range.mp hk; omega⟩
  obtain ⟨l, hl⟩ : ∃ l, b-k = 2+l := ⟨b-k-2, by have := Finset.mem_range.mp hk; omega⟩
  rw [hm, hl]
  exact rareReturn_activeRadial_conservingLift_zero ϑ (ActiveBands.width_bounds d j)
    m l k _ hu (hv (2+l+k))

/-- The actual count-gated adjusted operator preserves the same
multiplicative lab energy bound as each active radial transform. -/
theorem rareReturn_adjusted_boundedEnergy (G : LowerClockGatedOperator p A ϑ d B)
    {h : ℝ} {u : collisionCoreSubmodule x} (hu : boundedEnergy x h u) :
    boundedEnergy x (Real.exp 1*h) (G.op u) := by
  let H := Real.exp 1*h
  let P := x.F.energy.P (Ioi H)
  have hd : DenseRange ((collisionCoreSubmodule x).subtype : collisionCoreSubmodule x → x.H.E) :=
    (dense_collisionCore x).denseRange_val
  have hzero : P (G.op u) = 0 := by
    apply hd.eq_of_inner_right ℂ
    intro v
    rw [inner_zero_right]
    let N := max u.property.choose v.property.choose
    have huc : finiteCount x N u := finiteCount_mono (le_max_left _ _) u.property.choose_spec.choose_spec.2
    have hvc : finiteCount x N v := finiteCount_mono (le_max_right _ _) v.property.choose_spec.choose_spec.2
    rw [← P.adjoint_inner_left, show P.adjoint = P from (x.F.energy.symm _ measurableSet_Ioi).adjoint_eq]
    have hvE : boundedEnergy x v.property.choose_spec.choose (P v) := by
      dsimp only [P]
      rw [x.F.totalEnergy _ measurableSet_Ioi]
      exact charge_cut_energy (measurable_fst measurableSet_Ioi) v.property.choose_spec.choose_spec.1
    have hvC : finiteCount x N (P v) := by
      dsimp only [P]
      rw [x.F.totalEnergy _ measurableSet_Ioi]
      exact charge_cut_count (measurable_fst measurableSet_Ioi) hvc
    let v' : collisionCoreSubmodule x := ⟨P v, N, _, hvE, hvC⟩
    change ⟪(v' : x.H.E), G.op u⟫_ℂ = 0
    have hh := G.entry N u v' huc hvC
    have hU : boundedEnergy x h (cut x B N u) := by
      apply (boundedEnergy_iff h _).mpr
      intro n
      filter_upwards [LowerClock.cut_wave x B N n u, (boundedEnergy_iff h (u : x.H.E)).mp hu n] with k hk hu' he
      rw [hk, hu' he, ite_self]
    have hV (n : ℕ) : ∀ᵐ k ∂volume, (freeTotal c.hbar k).1 ≤ H →
        x.F.wave n (cut x B N v') k = 0 := by
      filter_upwards [LowerClock.cut_wave x B N n v',
        energy_wave x (measurableSet_Ioi (a := H)) n v] with k hk hk' he
      change x.F.wave n v' k = _ at hk'
      rw [hk, hk', ite_eq_right (show (freeTotal c.hbar k).1 ∉ Ioi H from not_lt_of_ge he), ite_self]
    have hseries (j : ℕ) : LowerClock.band p A ϑ d j N (cut x B N u) (cut x B N v') = 0 :=
      rareReturn_adjusted_band_separated j N hU hV
    simp only [hseries] at hh
    exact hh.unique hasSum_zero
  apply (boundedEnergy_iff H (G.op u)).mpr
  intro n
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  have hwave : x.F.wave n 0 =ᵐ[volume] 0 := by
    simpa only [zero_smul, S] using S.wave_smul n 0 (0 : x.H.E)
  filter_upwards [energy_wave x (measurableSet_Ioi (a := H)) n (G.op u), hwave]
    with k hk hk₀ he
  change x.F.wave n (P (G.op u)) k = _ at hk
  simpa only [hzero, hk₀, Pi.zero_apply, ite_eq_left (show (freeTotal c.hbar k).1 ∈ Ioi H from he)]
    using hk.symm

end QG.Scalar.Fields
