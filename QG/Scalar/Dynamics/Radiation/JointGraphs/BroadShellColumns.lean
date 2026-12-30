import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadColumnSquare
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadBandRow
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadShellRow
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadContact

/-! Selected occupation after a dated shell at arbitrary exterior count.
An auxiliary band contains the shell and the tested annulus together.
Its finite count can depend on the shell, even at the same energy. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredSplitting
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

variable {ι : Type} {U H : Set Space3} {m k : ℕ} {c : Constants}

private theorem broad_shell_compression {hH : MeasurableSet H}
    (A : ℕ → Op completedHilbert) (K : Op (bandSpace c H)) (D : ℝ) (S : Op completedHilbert)
    (hAux : broadBandQ hH m * broadEnergyCut c D = broadEnergyCut c D)
    (hLift : ∀ n, bandLift c hH K * broadBandQ hH m * newtonHitQ n =
      A n * (broadBandQ hH m * newtonHitQ n))
    (hClip : ∀ n, broadEnergyCut c D * A n * broadEnergyCut c D = S * newtonHitQ n) :
    S = broadEnergyCut c D * bandLift c hH K * broadEnergyCut c D ∧
      bandLift c hH K * newtonHitQ m = A m * newtonHitQ m := by
  let T := bandLift c hH K
  let P := broadEnergyCut c D
  let B := broadBandQ hH m
  have hBP : B * P = P := hAux
  have hTP (n : ℕ) : T * P * newtonHitQ n = A n * P * newtonHitQ n := by
    let Q := newtonHitQ n
    have hPQ : P * Q = Q * P := (number_energy_commute (base c) n D).symm.eq
    calc
      _ = (T * B * Q) * P := by rw [mul_assoc (T*B),← hPQ,← mul_assoc (T*B),mul_assoc T B P,hBP]
      _ = (A n * (B * Q)) * P := congrArg (· * P) (hLift n)
      _ = _ := by rw [mul_assoc, mul_assoc,← hPQ,← mul_assoc B,hBP,← mul_assoc]
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    have hQ : Tendsto (fun n => newtonHitQ n v) atTop (𝓝 v) :=
      spectrum_Iic_tendsto (base c).F.number v
    apply tendsto_nhds_unique ((S.continuous.tendsto _).comp hQ)
    refine (((P*T*P).continuous.tendsto _).comp hQ).congr fun n => ?_
    change (P * T * P * newtonHitQ n) v = (S * newtonHitQ n) v
    have hId : S * newtonHitQ n = P * A n * P * newtonHitQ n := by
      rw [show P * A n * P = S * newtonHitQ n from hClip n,
        mul_assoc S, (newtonHitQ_mul le_rfl).1]
    rw [hId]
    exact DFunLike.congr_fun (show P * T * P * newtonHitQ n = P * A n * P * newtonHitQ n by
      rw [mul_assoc P T, mul_assoc P, hTP, mul_assoc P (A n), mul_assoc P]) v
  · simpa only [mul_assoc, (broad_band_total_cut hH m).2] using hLift m

/-- On the auxiliary total-count square the action of the lift on the
selected input agrees with the physical unwindowed row. -/
private theorem broad_shell_commutator (A T : Op completedHilbert)
    (hT : T * newtonHitQ m = A * newtonHitQ m)
    {R : Op completedHilbert} (hR : NewtonHitSelected U (k+1) R)
    (h : let K := newtonHitQ m * (A * R - R * A) * newtonHitQ m
      K ∈ newtonHitSpace U m ∧ newtonHitQ k * K = 0) :
    NewtonHitUniform U k (fun _ : ι => newtonHitQ m * (T * R - R * T) * newtonHitQ m) := by
  have he : T * (R * newtonHitQ m) = A * (R * newtonHitQ m) := by
    rw [(hR.count m).eq,← mul_assoc,hT,mul_assoc]
  have eq : newtonHitQ m * (T * R - R * T) * newtonHitQ m =
      newtonHitQ m * (A * R - R * A) * newtonHitQ m := by
    simp only [mul_sub,sub_mul,mul_assoc,hT,he]
  rw [eq]
  exact NewtonHitUniform.square h.1 h.2

/-- A reducing annulus for a colour treats each shell either entirely
inside the annulus or disjoint from it. -/
def BroadReducing {N : ℕ} (w : SplittingWindows N c) (b : Bool) (U : Set Space3) : Prop :=
  (∀ p q : Space3, ‖p‖ = ‖q‖ → (p ∈ U ↔ q ∈ U)) ∧
    ∀ i, Nat.sqrt (w.d+i) % 2 = b.toNat →
      let A := wickVertexDyadic_annulus (r (w.d+i)) (wickVertexDyadicStageLength (w.J i))
      A ⊆ U ∨ Disjoint A U

/-- Only the input and output energy cap is fixed at the meeting dyad.
There is no total number cut and no upper bound on the shell index. -/
theorem broad_shell_columns {N : ℕ} (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {w : SplittingWindows N c},
    Scheduled W j₀ w → 25 ≤ w.d →
    ∀ {A}, NewtonColourWindows C (ramp c) (profile c) w A →
    ∀ {j n : ℕ} {D : ℝ}, 0 ≤ D →
      broadBandQ (nearBand_measurable c j) n * broadEnergyCut c D = broadEnergyCut c D →
    ∀ {U : Set Space3} {b : Bool}, U ⊆ nearBand c j → BroadReducing w b U →
    ∀ i, Nat.sqrt (w.d+i) % 2 = b.toNat →
    ∀ {ι : Type} {k : ℕ} {X : ι → Op completedHilbert},
      BroadColumns U (nearBand_measurable c j) n (k+1) X →
      BroadColumns U (nearBand_measurable c j) n k
        (fun t => w.datedShell completedSectors (A D) i * X t) := by
  filter_upwards [broad_shell_row c C] with j₀ row
  intro W w hW hw A hA j n D hD hP U b hU hReg i hi ι k X hX
  obtain ⟨T,hT,hClip,hAgree,hActs,hContact⟩ := row hW hw hA i
  let s := r (w.d+i)
  let ℓ := wickVertexDyadicStageLength (w.J i)
  let a := min ((r j)^3)⁻¹ (c.length * (1/(24*s*ℓ)))
  let H := {p | a ≤ frequency c p}
  have hs : 0 < s := radialDyad_pos _
  have hℓ : 1 ≤ ℓ :=
    (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) (w.stage i).1 (w.stage i).2).1
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have ha : 0 < a := lt_min (by positivity [radialDyad_pos j]) (by positivity)
  have hH : MeasurableSet H :=
    measurableSet_le measurable_const (measurable_const.mul continuous_norm.measurable)
  have hRad (p q : Space3) (he : ‖p‖ = ‖q‖) : p ∈ H ↔ q ∈ H := by
    change a ≤ c.length * ‖p‖ ↔ a ≤ c.length * ‖q‖
    rw [he]
  have hAnn : wickVertexDyadic_annulus s ℓ ⊆ H :=
    fun p hp => (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hp.1 hLength.le)
  have hUH : U ⊆ H := fun p hp => (min_le_left _ _).trans (hU hp).1
  obtain ⟨m,hAux⟩ := broad_band_energy c hH ha (fun _ hp => hp) D
  obtain ⟨K,hLift⟩ := broad_band_row hH T (hActs H hH hRad hAnn) hAgree m
  let S := w.datedShell completedSectors (A D) i
  obtain ⟨hS,hK⟩ := broad_shell_compression T K D S hAux hLift (hClip D hD)
  apply hX.sandwich hU hUH D (bandLift c hH K) S ⟨K,rfl⟩ hP hAux hS
  intro R hR
  exact broad_shell_commutator (T m) _ hK hR (broad_occupation_contact T hT.symmetric
    (fun l v hv => (hT.step l v hv).1) (hContact U hReg.1 (hReg.2 i hi)) hR m)

end QG.Scalar.Dynamics.Radiation
