import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateDoubleMarker
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMarkedMate
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPairedPolar

/-! Reverse a marked code column in the actual Fock space. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel.BH QG.Scalar.Laboratory
open QG.ScalarModel hiding assemble
open scoped Classical ComplexConjugate

namespace QG.Scalar.Binding.PrivateMarkedReverse

open QG.Canonical.MovingProduct (Cell)
open MovingBlockSymmetrization (assemble)
open PrivateFockMarker (wave radial)
open private frequency_neg from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate
open private shell_neg_measurePreserving physical_momentum_neg from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate
open private PrivateMarkedRotation.assemble_addSlot_congr from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMarkedRotation
open private coordinateMate from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPairedPolar

variable {radius : Radius} {c : Constants}

private theorem inner_mate (p : Body.Calibration radius) (a : Cell) {C τ : ℝ}
    {n l : ℕ} {k : Shell (n + l)} {σ : Spins (n + l)}
    (h : PrivateMarkedLayout.inner p c a C τ (n := n) l (-k) σ) :
    PrivateMarkedLayout.inner p c a.mate C τ (n := n) l k σ := by
  have hmid : a.mate.mid = a.mid := rfl
  have hscale : a.mate.scale = a.scale := rfl
  obtain ⟨hl, π, u, w, σu, σw, hku, hσu, hbase, hEven, hw, hσw, hm⟩ := h
  refine ⟨hl, π, -u, -w, σu, σw, ?_, hσu, ?_, hEven, ?_, hσw, ?_⟩
  · calc
      k ∘ π = -((-k) ∘ π) := by funext i; simp
      _ = -Fin.append u w := congrArg Neg.neg hku
      _ = Fin.append (-u) (-w) := by
        funext j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simp only [Pi.neg_apply, Fin.append_left]
        · simp only [Pi.neg_apply, Fin.append_right]
  · simpa only [PrivateMarkedLayout.base, MovingFilling.target, hmid, hscale,
      Body.energy, Pi.neg_apply, frequency_neg, physical_momentum_neg, norm_neg] using hbase
  · simpa only [hscale, Pi.neg_apply, frequency_neg] using hw
  · simpa only [hscale, physical_momentum_neg, norm_neg] using hm

private theorem marker_mate (c : Constants) (primary : Bool) (A τ : ℝ) :
    QG.Boson.mateSector (wave c primary A τ) = wave c primary A τ := by
  funext k σ
  have hneg : wave c primary A τ (-k) σ = wave c primary A τ k σ :=
    radial c primary A τ (LinearIsometryEquiv.neg ℝ (E := Space3)) k σ
  rw [QG.Boson.mateSector, hneg]
  by_cases hσ : σ = fun _ => sc <;>
    simp [wave, oneDateMarkerPhysical, hσ, map_mul, map_pow, Complex.conj_ofReal]

private theorem mate_assemble_addSlot {n : ℕ} (f : Sector n) (g : Sector 3) :
    QG.Boson.mateSector (assemble (n := n) (h := 0) (l := 3) (addSlot f g)) =
      assemble (n := n) (h := 0) (l := 3)
        (addSlot (QG.Boson.mateSector f) (QG.Boson.mateSector g)) := by
  funext k σ
  simp only [QG.Boson.mateSector, assemble, symmetrize, Pi.smul_apply, smul_eq_mul,
    map_mul, map_div₀, map_sum, Complex.conj_ofReal, map_natCast, addSlot]
  rfl

private theorem mate_wave_zero (x : Realized c) {u : x.H.E} {j : ℕ}
    (h : x.F.wave j u =ᵐ[volume] 0) :
    x.F.wave j (x.θ.boundary.symmetry.mate u) =ᵐ[volume] 0 := by
  refine (vacancyFock_wave_mate x.F x.θ.boundary.symmetry u j).trans
    ((QG.Boson.mateSector_congr h).trans (ae_of_all _ fun k => ?_))
  funext σ
  simp [QG.Boson.mateSector]

/-- The actual mate keeps the same primary and optional secondary marker
data, with the residual carrier reflected to the opposite cell. -/
theorem marked_mate (x : Realized c) (p : Body.Calibration radius) (a : Cell)
    {C τ : ℝ} {n l : ℕ} {v : x.H.E} (h : PrivateDoubleMarker.Marked x p a C τ n l v) :
    PrivateDoubleMarker.Marked x p a.mate C τ n l (x.θ.boundary.symmetry.mate v) := by
  let D := x.θ.boundary.symmetry
  obtain ⟨hvSing, hvOff, hvSupport, u, huNorm, huSing, huOff, huInner, hvOn⟩ := h
  refine ⟨PrivateMarkedMate.rotationSinglet_mate x hvSing, fun j hj => mate_wave_zero x (hvOff j hj),
    PrivateMarkedMate.supported_mate p x a hvSupport, D.mate u, ?_,
    PrivateMarkedMate.rotationSinglet_mate x huSing, fun j hj => mate_wave_zero x (huOff j hj),
    ?_, ?_⟩
  · change ‖bindingRealFockMate D u‖ = ‖bindingRealFockMate D v‖
    rw [(bindingRealFockMate D).norm_map, (bindingRealFockMate D).norm_map]
    exact huNorm
  · filter_upwards [vacancyFock_wave_mate x.F D u (n + l),
      (shell_neg_measurePreserving (n + l)).quasiMeasurePreserving.ae huInner] with k hw hk σ hn
    apply inner_mate p a (hk σ ?_)
    intro hz
    apply hn
    rw [hw, QG.Boson.mateSector, hz, map_zero]
  · have hw := (vacancyFock_wave_mate x.F D v (n + l + 3)).trans
      (QG.Boson.mateSector_congr hvOn)
    rw [mate_assemble_addSlot, marker_mate] at hw
    exact hw.trans (PrivateMarkedRotation.assemble_addSlot_congr
      (vacancyFock_wave_mate x.F D u (n + l)).symm _)

/-- Conjugate the input coefficients and apply the physical Fock mate. -/
def reversed (x : Realized c) {d : ℕ} (V : Iso (Dits d) x.H) : Iso (Dits d) x.H :=
  PressureFillingPairedPolar.reflected V (coordinateMate (Fin d))
    (bindingRealFockMate x.θ.boundary.symmetry)

theorem reversed_apply (x : Realized c) {d : ℕ} (V : Iso (Dits d) x.H) (v : (Dits d).E) :
    reversed x V v = x.θ.boundary.symmetry.mate (V (WithLp.toLp 2 fun j => conj (v j))) :=
  rfl

theorem reversed_ket (x : Realized c) {d : ℕ} (V : Iso (Dits d) x.H) (j : Fin d) :
    reversed x V (ket j) = x.θ.boundary.symmetry.mate (V (ket j)) := by
  have hj : coordinateMate (Fin d) (ket j) = ket j := by
    apply PiLp.ext
    intro i
    change conj ((ket j) i) = (ket j) i
    by_cases h : i = j <;> simp [ket, EuclideanSpace.basisFun_apply, PiLp.single_apply, h]
  change x.θ.boundary.symmetry.mate (V (coordinateMate (Fin d) (ket j))) = _
  rw [hj]

end QG.Scalar.Binding.PrivateMarkedReverse
