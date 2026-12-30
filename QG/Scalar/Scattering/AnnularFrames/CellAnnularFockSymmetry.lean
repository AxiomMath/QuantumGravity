import QG.Scalar.Scattering.AnnularFrames.CellAnnularFockCarrier
import QG.Scalar.Scattering.AnnularFrames.CellAnnularInjection

/-! Charge, scalar parity and antiunitary reversal of the Fock rest carrier. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Function Set
open scoped ENNReal ComplexConjugate InnerProductSpace Classical

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.CellFrame Canonical.LogMass
open QG.Scalar.Binding.RowSign (weight wave_sign)

set_option maxHeartbeats 1000000

open private velocityCartesianMomentum velocityCartesianMomentum_quasi
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularFockCarrier
open private reserve_wave_mate reverseFour reserve_component_reverse reserve_total_neg
  from QG.Scalar.Scattering.Reserves.ReserveMate
open private transport_weight from QG.Scalar.Scattering.Reserves.ReserveHalfSign
open private velocityFour_neg from QG.Scalar.Scattering.AnnularFrames.CellAnnularRestAction
open private transport_const_mul from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct

variable {c : Constants}

theorem fockVelocityRest_charge (x : Realized c) (ϑ : Cutoff) (n : ℕ)
    (B : Set Four) (hB : MeasurableSet B) (v : x.H.E) :
    ∀ᵐ z ∂occupationVelocityProduct ϑ n,
      (fockVelocityRest x ϑ n (x.F.charge.P B v)).val z =
        if massAt ϑ z.1 • velocityFour z.2.1 ∈ B then (fockVelocityRest x ϑ n v).val z else 0 := by
  filter_upwards [ae_fockVelocityRest x ϑ n (x.F.charge.P B v), ae_fockVelocityRest x ϑ n v,
    (velocityCartesianMomentum_quasi c ϑ n).ae (x.F.particles B hB (2+n) v),
    ae_occupationVelocityShell_charge c ϑ n] with z h₁ h₂ hpart hcharge
  change x.F.wave (2+n) (x.F.charge.P B v) (velocityCartesianMomentum c ϑ z) = _ at hpart
  change freeTotal c.hbar (velocityCartesianMomentum c ϑ z) = _ at hcharge
  rw [hcharge] at hpart
  rw [h₁, h₂]
  have hinv (i : Spins (2+n)) :
      invariant c (x.F.wave (2+n) (x.F.charge.P B v)) (occupationVelocityShell ϑ z) i =
        (jac c (occupationVelocityShell ϑ z) : ℂ) *
          x.F.wave (2+n) (x.F.charge.P B v) (velocityCartesianMomentum c ϑ z) i
      := rfl
  split_ifs with hz
  · apply congrArg (velocitySpinToRest ϑ z)
    apply congrArg (WithLp.toLp 2)
    funext i
    rw [hinv, hpart, ite_eq_left hz]
    rfl
  · apply WithLp.ofLp_injective 2
    funext i
    simp only [velocitySpinToRest, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply, transport,
      hinv, hpart, ite_eq_right hz, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

theorem fockVelocityRest_sign (x : Realized c) (ϑ : Cutoff) (n : ℕ) (v : x.H.E) :
    ∀ᵐ z ∂occupationVelocityProduct ϑ n, ∀ i,
      ((fockVelocityRest x ϑ n (x.θ.boundary.symmetry.sign v)).val z).ofLp i =
        weight i * ((fockVelocityRest x ϑ n v).val z).ofLp i := by
  filter_upwards [ae_fockVelocityRest x ϑ n (x.θ.boundary.symmetry.sign v),
    ae_fockVelocityRest x ϑ n v,
    (velocityCartesianMomentum_quasi c ϑ n).ae (wave_sign x.θ.boundary.symmetry (2+n) v)]
    with z h₁ h₂ h i
  rw [h₁, h₂]
  let p := occupationVelocityShell ϑ z
  let B := (rotationlessBoost z.2.1).L.symm
  change transport B p (invariant c (x.F.wave (2+n) (x.θ.boundary.symmetry.sign v)) p) i =
    weight i * transport B p (invariant c (x.F.wave (2+n) v) p) i
  rw [transport_weight B p]
  congr 1
  funext r
  have hr := h r
  change x.F.wave (2+n) (x.θ.boundary.symmetry.sign v) (c.hbar⁻¹ • p) r =
      weight r * x.F.wave (2+n) v (c.hbar⁻¹ • p) r at hr
  simp only [invariant, hr]
  ring

private theorem velocityPacketReverse_measurePreserving (ϑ : Cutoff) (n : ℕ) :
    MeasurePreserving (occupationVelocityReverse (n := n)) (occupationVelocityProduct ϑ n)
      (occupationVelocityProduct ϑ n) := by
  let S := occupationVelocityReverse (n := n)
  let p := occupationVelocityShell ϑ (n := n)
  let q := occupationVelocityCoordinates ϑ (n := n)
  have hS : Measurable S := measurable_fst.prodMk (measurable_snd.fst.neg.prodMk measurable_snd.snd.neg)
  have hp := measurePreserving_occupationVelocityShell ϑ n
  have hq := measurePreserving_occupationVelocityCoordinates ϑ n
  have hneg : MeasurePreserving (fun k : Shell (2+n) => -k) (occupationPacketMeasure n)
      (occupationPacketMeasure n) := by
    refine ⟨measurable_neg, ?_⟩
    apply Measure.ext_of_lintegral
    intro f hf
    have hw : Measurable (fun k : Shell (2+n) => ENNReal.ofReal (onShell k)) := by
      unfold onShell legMeasure
      fun_prop
    rw [lintegral_map hf measurable_neg]
    unfold occupationPacketMeasure
    have hfn : Measurable (fun k : Shell (2+n) => f (-k)) := hf.comp measurable_neg
    rw [lintegral_withDensity_eq_lintegral_mul _ hw hfn,
      lintegral_withDensity_eq_lintegral_mul _ hw hf]
    have hN : MeasurePreserving (Neg.neg : Shell (2+n) → Shell (2+n)) volume volume :=
      volume_preserving_pi (f := fun _ : Fin (2+n) => (Neg.neg : Space3 → Space3))
        (fun _ => Measure.measurePreserving_neg _)
    have he := hN.lintegral_comp (hw.mul hf)
    rw [← he]
    apply lintegral_congr
    intro k
    simp [onShell, legMeasure]
  have hmap : q ∘ ((fun k : Shell (2+n) => -k) ∘ p) =ᵐ[occupationVelocityProduct ϑ n] S := by
    filter_upwards [ae_occupationVelocityProduct_restTotal ϑ n] with z hz
    change occupationVelocityCoordinates ϑ (-occupationVelocityShell ϑ z) = occupationVelocityReverse z
    rw [← occupationVelocityShell_reverse]
    exact occupationVelocityCoordinates_shell ϑ (S z) (by
      change total (-z.2.2) = (1, 0)
      rw [reserve_total_neg, hz]
      simp [reverseFour])
  exact ⟨hS, (Measure.map_congr hmap).symm.trans
    ((hq.comp (hneg.comp hp)).map_eq)⟩

private theorem rest_reverseFour (P : Four) :
    reverseFour (reverseFour P) = P := by simp [reverseFour]

private theorem transport_rest_reverse {m : ℕ} (P : Four) (p : Shell m)
    (f : Spins m → ℂ) (i : Spins m) :
    transport (rest P) p (fun r => conj (f r)) i =
      conj (transport (rest (reverseFour P)) (-p) f i) := by
  unfold rest
  change transport (boostTo (reverseFour P)) p (fun r => conj (f r)) i =
    conj (transport (boostTo (reverseFour (reverseFour P))) (-p) f i)
  rw [rest_reverseFour]
  simp only [transport, _root_.map_sum, map_mul, map_prod]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  exact Finset.prod_congr rfl fun l _ => by
    simpa only [Pi.neg_apply, neg_neg] using reserve_component_reverse P (-p l) (r l) (i l)

theorem fockVelocityRest_mate (x : Realized c) (ϑ : Cutoff) (n : ℕ) (v : x.H.E) :
    ∀ᵐ z ∂occupationVelocityProduct ϑ n, ∀ i,
      ((fockVelocityRest x ϑ n (x.θ.boundary.symmetry.mate v)).val z).ofLp i =
        conj (((fockVelocityRest x ϑ n v).val (occupationVelocityReverse z)).ofLp i) := by
  filter_upwards [ae_fockVelocityRest x ϑ n (x.θ.boundary.symmetry.mate v),
    (velocityPacketReverse_measurePreserving ϑ n).quasiMeasurePreserving.ae (ae_fockVelocityRest x ϑ n v),
    (velocityCartesianMomentum_quasi c ϑ n).ae (reserve_wave_mate x v (2+n))]
    with z h₁ h₂ h i
  rw [h₁, h₂]
  let p := occupationVelocityShell ϑ z
  have hj : jac c (-p) = jac c p := by simp [jac]
  change transport (rest (velocityFour z.2.1)) p
      (invariant c (x.F.wave (2+n) (x.θ.boundary.symmetry.mate v)) p) i =
    conj (transport (rest (velocityFour (-z.2.1)))
      (occupationVelocityShell ϑ (occupationVelocityReverse z))
      (invariant c (x.F.wave (2+n) v) (occupationVelocityShell ϑ (occupationVelocityReverse z))) i)
  rw [occupationVelocityShell_reverse, velocityFour_neg]
  change transport (rest (velocityFour z.2.1)) p _ i =
    conj (transport (rest (reverseFour (velocityFour z.2.1))) (-p)
      (invariant c (x.F.wave (2+n) v) (-p)) i)
  rw [← transport_rest_reverse]
  congr 1
  funext r
  have hw : x.F.wave (2+n) (x.θ.boundary.symmetry.mate v) (c.hbar⁻¹ • p) =
    mateSector (x.F.wave (2+n) v) (c.hbar⁻¹ • p) := h
  simp only [invariant, hw, mateSector, hj, smul_neg, map_mul, Complex.conj_ofReal]

end QG.Scalar.Scattering.AnnularFrame
