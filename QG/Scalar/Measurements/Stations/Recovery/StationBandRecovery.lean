import QG.Scalar.Measurements.Stations.Recovery.StationBandClock
import QG.Scalar.Measurements.Stations.Recovery.StationBandChannels
import QG.Scalar.Measurements.Stations.Recovery.StationBandCertified
import QG.Witness.Processing

/-! Coherent correction on one accepted public record, with the same terminal clock. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Witness QG.Recognition QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Scalar.Records (swapLegs)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4200000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

/-- Squared coherent tail after correcting every error on at most ⌊s/80⌋ bands. -/
def stationBandLoss (s : ℕ) (ε : ℝ) : ℝ :=
  (2 ^ s * Real.sqrt (2*ε) ^ (s/80 + 1)) ^ 2

/-- The marginals are taken with the spectator inputs at zero. Testing
the full logical register against itself controls each marginal. -/
theorem stationBandExact {K : Hilbert} (D : StationRows.Checked E K)
    (Φ : Pull k.Message K) (Ψ : Channel (StationRows.Logical k) (StationRows.Logical k))
    {ε : ℝ} (hε : 0 ≤ ε) (hSmall : Real.sqrt (2*ε) ≤ 1)
    (hClose : ∀ X : Op (StationRows.Logical k), ‖X‖ ≤ 1 →
      ∀ x u : (StationRows.Logical k).E, ‖x‖ = 1 → ‖u‖ = 1 →
        ‖⟪x,Ψ.pull X u⟫_ℂ - ⟪x,X u⟫_ℂ‖ ≤ ε)
    (hProd : let e := stationBandBits k
      let embed := fun j x => e.symm (Function.update (fun _ => (0 : StationBandBits k)) j x)
      ∀ i h a b : k.Places → Shares.String k.s,
        ⟪ket i, Ψ.pull (mu a b) (ket h)⟫_ℂ =
          ∏ j, ⟪ket (embed j (e i j)), Ψ.pull (stationLogicalUnit e j (e a j) (e b j))
            (ket (embed j (e h j)))⟫_ℂ)
    (hRead : ∀ X, Φ (D.inner.pull X) = isometry (tensorRegisterIso E.outer) (Ψ.pull X)) :
    BellError (Φ ∘ D.message) (stationBandLoss k.s ε) ∧
      ∀ ρ : State k.Message, (ρ.read (Φ D.failed)).re ≤ stationBandLoss k.s ε := by
  obtain ⟨A,hA,hUnit⟩ := stationBandChannels Ψ hClose
  let J : Iso k.Message (StationRows.Logical k) := tensorRegisterIso E.outer
  have hComp : ErrorLE (Φ ∘ D.inner.pull) (isometry J ∘ Ψ.pull) 0 := by
    refine ⟨process Ψ J,process Ψ J,fun X => ⟨hRead X,rfl⟩,?_⟩
    simpa only [sub_self,norm_zero,mul_zero] using processedDistance Ψ J J Set.univ
  have hFactor : let e := stationBandBits k
      ∀ i h a b : k.Places → Shares.String k.s, ⟪ket i, Ψ.pull (mu a b) (ket h)⟫_ℂ =
        ∏ j, ⟪ket (e i j), (A j).pull (mu (e a j) (e b j)) (ket (e h j))⟫_ℂ := by
    intro e i h a b
    rw [hProd i h a b]
    exact Finset.prod_congr rfl fun j _ => (hUnit j _ _ _ _).symm
  simpa only [stationBandLoss,add_zero] using stationBandCertified D Φ Ψ A hε hSmall hA hFactor hComp

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)

local notation "Installed" => B.calibrated sh sectors basis hx
local notation "Logical" => StationRows.Logical k

private theorem bandTest_norm (D : Reader w S A T) {M Q : Mask} {d : ReadDecoder D E M Q}
    (R : StationBandDecoder d) (X : Op Logical) : ‖R.test X‖ ≤ ‖X‖ := by
  rw [StationBandDecoder.test, ← Witness.rotationPull]
  exact (pullNorm _ _).trans ((pullNorm _ _).trans (pullNorm _ _))

/-- Apply the same passive undo, checked message and complementary
projection to the actual fixed-record product channel. -/
theorem bandRecovery (y : B.idle.E) (hy : ‖y‖ = 1) {M Q : Mask}
    (hQ : Q.card = 3) (hM : Q ⊆ M) {d : ReadDecoder Installed E M Q}
    (R : StationBandDecoder d) (r : ↥T.records) (hPass : ¬D.vetoed M r.val)
    (U V : Fin k.s → ℝ → Unitary Y Y)
    (hU : ∀ j, StationSolution (B.writeDrive sh sectors basis hx j) 0 (U j))
    (hV : ∀ j, StationSolution (fun s => B.J₁.left.pull (∑ l, stationReaderCommand sh sectors
      basis hx Installed β B.scale r.val M (j,l) s)) T.finish (V j))
    (t u : ℝ) (Z : Unitary Y Y) (hZ : B.Transfers M r.val r.property Z)
    {ε : ℝ} (hε : 0 ≤ ε) (hSmall : Real.sqrt (2*ε) ≤ 1)
    (Φ : Pull k.Message (Installed).output) :
    let fold := fun F => (Finset.univ : Finset (Fin k.s)).toList.foldl
      (fun X j => stationVacuum x B.R
        (sandwich (unitaryOp (V j u) * unitaryOp (U j t)) (B.R.right.pull X))) F
    let wait := Oscillator.waitUnitary c.hbar B.readLab.A (L*(u-T.finish))
    let z := fun v => B.R.pair x.o v
    (∀ v w : B.rest.E, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → z v ∈ B.inputs → z w ∈ B.inputs →
      ∀ X : Op B.rest, ‖X‖ ≤ 1 →
      ‖⟪v,fold X w⟫_ℂ - ⟪Z (z v),B.R.right.pull X (Z (z w))⟫_ℂ‖ ≤ ε) →
    (∀ X a b, ⟪a,Φ X b⟫_ℂ = ⟪B.encoded a y,fold (B.U.left.pull
      (B.X.right.pull (pullOp wait ((Installed).blockRead X r)))) (B.encoded b y)⟫_ℂ) →
    let Λ := Φ ∘ oneKraus ((Installed).record.right.pull (unitaryOp d.undo))
    BellError (Λ ∘ d.checked.message) (stationBandLoss k.s ε) ∧
      ∀ ρ : State k.Message, (ρ.read (Λ d.checked.failed)).re ≤ stationBandLoss k.s ε := by
  intro fold wait z hFold hΦ Λ
  obtain ⟨Ψ,hΨ,hProd⟩ := B.bandFactor sh sectors basis hx y hy R r U V hU hV t u
  refine stationBandExact d.checked Λ Ψ hε hSmall ?_ hProd ?_
  · intro X hX v w hv hw
    let O := B.U.left.pull (B.X.right.pull (R.test X))
    have hO : ‖O‖ ≤ 1 := (pullNorm B.U.left.toOperation _).trans
      ((pullNorm B.X.right.toOperation _).trans ((bandTest_norm _ R X).trans hX))
    obtain ⟨hv',hv₀⟩ := B.innerInput_unit y hy v hv
    obtain ⟨hw',hw₀⟩ := B.innerInput_unit y hy w hw
    have he := B.innerInput_entry sh sectors basis hx hQ hM r hPass Z hZ R X v w y y
    rw [inner_self_eq_norm_sq_to_K,hy,RCLike.ofReal_one,one_pow,mul_one] at he
    rw [hΨ,← he]
    exact hFold _ _ hv'.le hw'.le hv₀ hw₀ O hO
  · intro X
    apply operatorDiag
    intro v
    let J : Iso k.Message Logical := tensorRegisterIso E.outer
    change ⟪v,Φ (oneKraus ((Installed).record.right.pull (unitaryOp d.undo))
      (d.checked.inner.pull X)) v⟫_ℂ =
      ⟪v,sandwich J.toContinuousLinearMap (Ψ.pull X) v⟫_ℂ
    rw [hΦ,sandwichEntry]
    change _ = ⟪tensorRegisterIso E.outer v,Ψ.pull X (tensorRegisterIso E.outer v)⟫_ℂ
    rw [hΨ,B.innerInput_outer,B.bandClock sh sectors basis hx R r T.finish u X]

end StationSharpRows

end QG.Scalar.Measurements.Stations
