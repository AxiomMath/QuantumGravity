import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountBandFloor

/-! Both sides of the radial spectral events use the original Fock actions. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Scalar.Binding
open BindingSourceRotation (wave_boost_rest spinMix)
open private Rotation from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_restFrame from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction

variable {H : Hilbert} (S : Sectors H)
variable {X : Type} [MeasurableSpace X] (A : ShellObservable X)
variable {p : Set X} (hp : MeasurableSet p)
include hp

private theorem wickVertexDyadic_sign_event (v : H.E) :
    (A.spectral S).P p (S.sign v) = S.sign ((A.spectral S).P p v) := by
  apply S.ext
  intro n
  let P := (A.spectral S).P p
  have hSign (u : H.E) : ∀ᵐ k ∂volume, ∀ σ : Spins n,
      S.wave n (S.sign u) k σ = RowSign.weight σ * S.wave n u k σ :=
    RowSign.wave_sign (S.symmetries 1) n u
  filter_upwards [A.spectral_event S p hp n (S.sign v), A.spectral_event S p hp n v,
    hSign v, hSign (P v)] with k hL hR hv hP
  funext σ
  change S.wave n (P (S.sign v)) k σ = S.wave n (S.sign (P v)) k σ
  rw [hL, hP, hR]
  by_cases hk : A.value n k ∈ p <;> simp [hk, hv]

variable (hRadial : ∀ n (k l : Shell n), (∀ i, ‖k i‖ = ‖l i‖) →
  (A.value n k ∈ p ↔ A.value n l ∈ p))
include hRadial

private theorem wickVertexDyadic_mate_event (v : H.E) :
    (A.spectral S).P p (S.mate v) = S.mate ((A.spectral S).P p v) := by
  apply S.ext
  intro n
  let P := (A.spectral S).P p
  have hNeg : MeasurePreserving (Neg.neg : Shell n → Shell n) volume volume :=
    volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
      (fun _ => Measure.measurePreserving_neg _)
  filter_upwards [A.spectral_event S p hp n (S.mate v), S.wave_mate v n, S.wave_mate (P v) n,
    hNeg.quasiMeasurePreserving.ae (A.spectral_event S p hp n v)]
    with k hL hv hP hN
  have hN' : S.wave n (P v) (-k) = if A.value n (-k) ∈ p then S.wave n v (-k) else 0 := hN
  funext σ
  change S.wave n (P (S.mate v)) k σ = S.wave n (S.mate (P v)) k σ
  rw [hL, hv, hP]
  simp only [mateSector, hN']
  have hMem := hRadial n k (-k) fun i => (norm_neg (k i)).symm
  by_cases hk : A.value n k ∈ p
  · simp [hk, hMem.mp hk, mateSector]
  · have hn : A.value n (-k) ∉ p := fun hn => hk (hMem.mpr hn)
    simp [hk, hn]

private theorem wickVertexDyadic_rotation_event (g : Rotation) (v : H.E) :
    (A.spectral S).P p (wickVertexDyadic_physicalRotation S g v) =
      wickVertexDyadic_physicalRotation S g ((A.spectral S).P p v) := by
  apply S.ext
  intro n
  let P := (A.spectral S).P p
  let G := wickVertexDyadic_restFrame g
  have hG : G.L (1,0) = (1,0) := wickVertexDyadic_restFrame_fixes_time g 1
  let R := (vacancyLorentzRotation G hG).val
  let J := vacancyShellIsometry R.symm n
  have hV (u : H.E) : ∀ᵐ k ∂volume, ∀ σ : Spins n,
      S.wave n (wickVertexDyadic_physicalRotation S g u) k σ =
        spinMix R (S.wave n u (J k)) σ :=
    wave_boost_rest (S.fock 1) G hG n u
  have hJ := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving
  filter_upwards [A.spectral_event S p hp n (wickVertexDyadic_physicalRotation S g v),
    hV v, hV (P v), hJ.ae (A.spectral_event S p hp n v)]
    with k hL hv hP hJv
  have hJv' : S.wave n (P v) (J k) = if A.value n (J k) ∈ p then S.wave n v (J k) else 0 := hJv
  have hMem := hRadial n k (J k) fun i => (R.symm.norm_map (k i)).symm
  funext σ
  change S.wave n (P (wickVertexDyadic_physicalRotation S g v)) k σ =
    S.wave n (wickVertexDyadic_physicalRotation S g (P v)) k σ
  rw [hL, hP, hJv']
  by_cases hk : A.value n k ∈ p
  · simp [hk, hMem.mp hk, hv]
  · have hn : A.value n (J k) ∉ p := fun hn => hk (hMem.mpr hn)
    simp [hk, hn, spinMix]

/-- All three operations commute with any sharp event whose underlying
membership is determined by the individual momentum magnitudes. -/
theorem wickVertexDyadic_radialEvent_commutes :
    let P := (A.spectral S).P p
    (∀ g v, P (wickVertexDyadic_physicalRotation S g v) = wickVertexDyadic_physicalRotation S g (P v)) ∧
    (∀ g v, (wickVertexDyadic_physicalRotation S g).symm (P v) =
      P ((wickVertexDyadic_physicalRotation S g).symm v)) ∧
    (∀ v, P (S.sign v) = S.sign (P v)) ∧ (∀ v, P (S.mate v) = S.mate (P v)) := by
  intro P
  refine ⟨wickVertexDyadic_rotation_event S A hp hRadial, ?_,
    wickVertexDyadic_sign_event S A hp, wickVertexDyadic_mate_event S A hp hRadial⟩
  intro g v
  simp only [wickVertexDyadic_physicalRotation_symm]
  exact (wickVertexDyadic_rotation_event S A hp hRadial g⁻¹ v).symm

/-- The actual Haar, scalar and mate projection preserves two-sided
vanishing between independently chosen radial events. -/
theorem wickVertexDyadic_physicalSymmetry_radialBlock
    {Y : Type} [MeasurableSpace Y] (B : ShellObservable Y)
    {q : Set Y} (hq : MeasurableSet q)
    (hRadial' : ∀ n (k l : Shell n), (∀ i, ‖k i‖ = ‖l i‖) →
      (B.value n k ∈ q ↔ B.value n l ∈ q))
    (T : Op H) :
    let P := (A.spectral S).P p
    let Q := (B.spectral S).P q
    P.comp (T.comp Q) = 0 → P.comp ((wickVertexDyadic_physicalSymmetry S T).comp Q) = 0 := by
  intro P Q hZero
  obtain ⟨hRP, _, hSP, hMP⟩ := wickVertexDyadic_radialEvent_commutes S A hp hRadial
  obtain ⟨_, hRQ, hSQ, hMQ⟩ := wickVertexDyadic_radialEvent_commutes S B hq hRadial'
  exact wickVertexDyadic_symmetryProjection_zeroBlock S _ _ _ T P Q hRP hRQ
    hSP (fun v => (hSQ v).symm) hMP (fun v => (hMQ v).symm) hZero

end QG.Scalar.Fields
