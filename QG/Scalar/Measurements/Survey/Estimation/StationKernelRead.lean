import QG.Scalar.Measurements.Survey.Estimation.StationKernelChannel
import QG.Scalar.Measurements.Survey.Estimation.StationKernelPrivate
import QG.Scalar.Measurements.Stations.Readout.StationPairCut
import QG.Scalar.Measurements.Stations.Readout.StationPairUnit
import QG.Scalar.BlackHoles.Records.Memory.Coordinates

/-! Amplified replacement on the full countable output register. -/

noncomputable section
open scoped Classical BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Witness QG.Recognition QG.Canonical.StationRows
open QG.Scalar.Records

set_option autoImplicit false

variable {N : ℕ} {k : Scale N} {C₅ : Encoder} {α : Type} [Countable α]

local notation "Out" => StationCountRegister (Fin k.s → α)

/-- Product matrix entries and band replacement control all bounded amplified countable tests. -/
theorem stationKernelRead (E : Code k C₅)
    (Φ Ψ : Channel (Logical k) Out) {δ : ℝ}
    (hδ : 0 ≤ δ) (hOne : 2*δ ≤ 1) (hClose : ErrorLE Φ.pull Ψ.pull δ)
    (hRep : ∀ X, ∃ c : ℂ, Ψ.pull X = c • (1 : Op (Logical k))) :
    let e := stationBandBits k
    let embed := fun j x => e.symm (Function.update (fun _ => (0 : StationBandBits k)) j x)
    (∀ a b : Fin k.s → α, ∀ i h : k.Places → Shares.String k.s,
      ⟪ket i,Φ.pull (outer (stationCountBasis _ a) (stationCountBasis _ b)) (ket h)⟫_ℂ =
        ∏ j, ⟪ket (embed j (e i j)),Φ.pull (stationPairUnit j (a j) (b j))
          (ket (embed j (e h j)))⟫_ℂ) →
    ∀ {n : ℕ} (A : Fin n → Fin n → Op Out), matrixBound A →
    ∀ (v : Fin n → k.Message.E), (∑ i, ‖v i‖^2) = 1 →
    ∀ u : k.Message.E, ‖u‖ = 1 →
    let B := fun i j => isometry (tensorRegisterIso E.outer) (Φ.pull (A i j))
    ‖(∑ i, ∑ j, ⟪v i, B i j (v j)⟫_ℂ) -
      (∑ i, ∑ j, ⟪v i, (⟪u,B i j u⟫_ℂ • (1 : Op k.Message)) (v j)⟫_ℂ)‖ ≤
      2*(2^k.s * (2*δ)^(k.s/80+1)) := by
  intro e embed hFactor n A hA v hv u hu
  let Bits := StationBandBits k
  have hInj (j : Fin k.s) : Function.Injective (embed j) := by
    intro a b hab
    have hs := congrFun (e.symm.injective hab) j
    simpa only [Function.update_self] using hs
  have hOrth (j : Fin k.s) : Orthonormal ℂ (fun a : Bits => ket (embed j a)) :=
    (EuclideanSpace.basisFun (k.Places → Shares.String k.s) ℂ).orthonormal.comp (embed j) (hInj j)
  let V (j : Fin k.s) : Iso (Register Bits) (Logical k) :=
    registerColumnIsometry (fun a => ket (embed j a)) (hOrth j)
  have hV (j : Fin k.s) (a : Bits) : V j (ket a) = ket (embed j a) :=
    registerColumnIsometry_ket _ (hOrth j) a
  let L (j : Fin k.s) := (stationPairSplit α j).left
  let band (C : Channel (Logical k) Out) (j : Fin k.s) := process (postChannel C (L j)) (V j)
  have hBandClose (j : Fin k.s) : ErrorLE (band Φ j).pull (band Ψ j).pull δ :=
    ErrorLE_input (V j) (ErrorLE_post (L j) hClose)
  let entry (C : Channel (Logical k) Out) (j : Fin k.s) (a b : Bits) (y z : α) :=
    ⟪ket a, (band C j).pull (outer (stationCountBasis α y) (stationCountBasis α z)) (ket b)⟫_ℂ
  have hEntry (C : Channel (Logical k) Out) (j : Fin k.s) (a b : Bits) (y z : α) :
      entry C j a b y z = ⟪ket (embed j a), C.pull (stationPairUnit j y z) (ket (embed j b))⟫_ℂ := by
    change ⟪ket a, sandwich (V j).toContinuousLinearMap (C.pull (stationPairUnit j y z)) (ket b)⟫_ℂ = _
    rw [sandwichEntry]
    change ⟪V j (ket a), C.pull (stationPairUnit j y z) (V j (ket b))⟫_ℂ = _
    rw [hV, hV]
  have hScalar (j : Fin k.s) (y z : α) :
      ∃ c : ℂ, ∀ a b : Bits, entry Ψ j a b y z = if a = b then c else 0 := by
    obtain ⟨c, hc⟩ := hRep (stationPairUnit j y z)
    refine ⟨c, fun a b => ?_⟩
    rw [hEntry, hc, smul_apply, one_apply_eq_self, inner_smul_right, ket_inner, (hInj j).eq_iff]
    split <;> simp
  let Γ := process Φ (tensorRegisterIso E.outer)
  have hΓ (T : Op Out) : Γ.pull T = isometry (tensorRegisterIso E.outer) (Φ.pull T) := rfl
  obtain ⟨σ, hσ⟩ := channelState Γ (Density.pure u hu)
  let Δ := prepare k.Message σ
  have hΔ (T : Op Out) : Δ.pull T = ⟪u, Γ.pull T u⟫_ℂ • (1 : Op k.Message) := by
    change σ.read T • (1 : Op k.Message) = _
    rw [← hσ T, pureRead (H := k.Message)]
  have hLimit :
      ‖(∑ i, ∑ j, ⟪v i, Γ.pull (A i j) (v j)⟫_ℂ) -
        (∑ i, ∑ j, ⟪v i, Δ.pull (A i j) (v j)⟫_ℂ)‖ ≤ 2*(2^k.s * (2*δ)^(k.s/80+1)) := by
    refine stationPairCut_limit Γ Δ A hA v fun U => ?_
    let basis (y : ↥U) := stationCountBasis α y.val
    have hBasis : Orthonormal ℂ basis :=
      (stationCountBasis α).orthonormal.comp Subtype.val Subtype.val_injective
    let g (j : Fin k.s) (a b : Bits) (y z : ↥U) := entry Φ j a b y.val z.val
    let h (j : Fin k.s) (a b : Bits) (y z : ↥U) := entry Ψ j a b y.val z.val
    have hh (j : Fin k.s) : StationKernelBound (h j) 1 :=
      @stationKernelChannel _ _ _ _ _ (band Ψ j) basis hBasis
    have hd (j : Fin k.s) :
        StationKernelBound (fun a b y z => g j a b y z - h j a b y z) (2*δ) :=
      @stationKernelError _ _ _ _ _ (band Φ j) (band Ψ j) _ (hBandClose j) basis hBasis
    let F (y z : Fin k.s → ↥U) : Op (Logical k) :=
      Φ.pull (outer (stationPairKet U y) (stationPairKet U z))
    have hProduct (y z : Fin k.s → ↥U) (i j : k.Places → Shares.String k.s) :
        ⟪ket i, F y z (ket j)⟫_ℂ = ∏ l, g l (e i l) (e j l) (y l) (z l) := by
      simpa only [F, stationPairKet, g, hEntry] using
        hFactor (fun l => (y l).val) (fun l => (z l).val) i j
    let X (i j : Fin n) (a b : Fin k.s → ↥U) := ⟪stationPairKet U a, A i j (stationPairKet U b)⟫_ℂ
    have hCut (i j : Fin n) : Φ.pull (stationPairCut U (A i j)) =
        ∑ y, ∑ z, X i j y z • F y z := by
      simp only [stationPairCut, map_sum, map_smul, X, F]
    have hFinite := stationKernelPrivate E g h (mul_nonneg zero_le_two hδ) hOne hh hd
      (fun j y z => hScalar j y.val z.val) F hProduct X (stationPairCut_bound A hA U) v hv u hu
    simpa only [hΔ, hΓ, hCut] using hFinite
  simpa only [hΔ, hΓ] using hLimit

end QG.Scalar.Measurements.Stations
