import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightReachedReceiverSeam

/-! The native guide expansion on the full varying-inlet coefficient grid. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness
open QG.Canonical.BH.Driven QG.Canonical.RelayBank QG.Canonical.OldExchange

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {ι : Type} [Fintype ι]
variable {E : Base x d R} {T : Ports E t} {P₀ : Tape} {D₀ : Receiver t L P₀}
variable {Y : Engine E} {Z : PortBank T} {U : Lines Y D₀} {counter : Spectrum U.other}
variable {digit : ℕ → U.other.E} {J : Registers Z U counter digit}
variable {oldModes : Amp → Unitary U.guides U.guides} {oldCount : Spectrum U.guides}
variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
variable {C δ : ℝ} {G : Housing M d R s₀ C δ}
variable {hR : 0 < R}

variable (G₀ : Guides U oldModes oldCount) (hgap : 1 < guideWidth d R * gap d R)
variable (tail : FlightReceiverGuideWord t) (old : G₀.old.E) (rest : J.rest.E)

local notation "Labels" => VaryingInletLabel t ι (2 * guard d R)

/-- Extend the fixed resolved tail slice by zero on all other tail labels
of the full coefficient grid. -/
def reachedReceiverGridSpectator (dates : t.Port → ℝ) (z : ReachedPacketLabel t ι) : Z.spectators.E :=
  if ∀ v, (tail.counts v).2 = z.guideTail v then
    reachedReceiverSpectator (hR := hR) G₀ hgap tail old rest dates z
  else 0

/-- A coherent coefficient state uses the original varying-inlet placing
map with every guide spectator evaluated in the full native mode list. -/
def reachedReceiverGridSynthesis (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    (dates : t.Port → ℝ) (level : Option (LevelIndex d R s₀)) (armed : Bool)
    (rotor : E.frame.body.E) : (Register Labels).E →L[ℂ] E.kit.H.E :=
  varyingInletSynthesis S P level armed
    (fun z => reachedReceiverGridSpectator (hR := hR) G₀ hgap tail old rest dates z.val) rotor

/-- Apply the same expansion to any coherent grid vector, including the
unitary coefficient flow during overlapping scheduled pulses. -/
theorem reachedReceiverGridSynthesis_expand (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    (dates : t.Port → ℝ) (level : Option (LevelIndex d R s₀)) (armed : Bool)
    (rotor : E.frame.body.E) (v : (Register Labels).E) :
    reachedReceiverGridSynthesis (hR := hR) G₀ hgap tail old rest S P dates level armed rotor v =
      ∑ z : Labels, v.ofLp z • (varyingInletColumn S P level armed z
        (reachedReceiverGridSpectator (hR := hR) G₀ hgap tail old rest dates z.val) rotor).vector := by
  let B := EuclideanSpace.basisFun Labels ℂ
  conv_lhs => rw [← B.sum_repr v]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [map_smul]
  change v.ofLp z • reachedReceiverGridSynthesis (hR := hR) G₀ hgap tail old rest S P dates level
    armed rotor (B z) = _
  rw [reachedReceiverGridSynthesis, varyingInletSynthesis_basis]

/-- On the fixed reached tail slice every nonzero coefficient has its
literal unmasked physical guide spectator. -/
theorem reachedReceiverGridSynthesis_expand_on_tail (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    (dates : t.Port → ℝ) (level : Option (LevelIndex d R s₀)) (armed : Bool)
    (rotor : E.frame.body.E) (v : (Register Labels).E)
    (h : ∀ z : Labels, v.ofLp z ≠ 0 → ∀ u, (tail.counts u).2 = z.val.guideTail u) :
    reachedReceiverGridSynthesis (hR := hR) G₀ hgap tail old rest S P dates level armed rotor v =
      ∑ z : Labels, v.ofLp z • (varyingInletColumn S P level armed z
        (reachedReceiverSpectator (hR := hR) G₀ hgap tail old rest dates z.val) rotor).vector := by
  rw [reachedReceiverGridSynthesis_expand]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : v.ofLp z = 0
  · simp only [hz, zero_smul]
  · rw [reachedReceiverGridSpectator, ite_eq_left (h z hz)]

/-- At entry from the retained fixed inlet, the native guide spectator
agrees with the varying-inlet grid at every stock and digit basis label. -/
theorem reachedReceiverGridSynthesis_comp_fixed (S : HousingTensor G)
    (P : HousingPacketFamily c R ι) (dates : t.Port → ℝ)
    {u : t.Port} {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (k : ContactBlockIndex u a label) (rotor : E.frame.body.E) :
    let B := EuclideanSpace.basisFun (GuardedReachedLabel t ι u k.val (2 * guard d R)) ℂ
    let fixed := (B.toBasis.constr ℂ (fun z => reachedPacketRow S P ha hl k z.val
      (by simpa only [z.val.onRow_eq_of_inlet u k.val z.property.1] using z.property.2)
      (reachedReceiverGridSpectator (hR := hR) G₀ hgap tail old rest dates z.val) rotor)).toContinuousLinearMap
    (reachedReceiverGridSynthesis (hR := hR) G₀ hgap tail old rest S P dates
      (some (contactRowLevel u ha hl k)) true rotor).comp
      (fixedInletCoefficientIsometry (ι := ι) u k.val (2 * guard d R)).toContinuousLinearMap = fixed := by
  dsimp only
  apply varyingInletSynthesis_comp_fixed S P ha hl k
  intro z
  exact (EuclideanSpace.basisFun _ ℂ).toBasis.constr_basis ℂ _ z

/-- Different cell reference dates give exactly the same grid placement
when they retime to the same physical guide dates. -/
theorem reachedReceiverGridSynthesis_seam (S : HousingTensor G) (P : HousingPacketFamily c R ι)
    (dates₀ dates₁ : t.Port → ℝ) (s₀' s₁' : ℝ) (hdates : ∀ v, dates₀ v + s₀' = dates₁ v + s₁')
    (level : Option (LevelIndex d R s₀)) (armed : Bool) (rotor : E.frame.body.E) :
    varyingInletSynthesis S P level armed
      (fun z : Labels => if ∀ v, (tail.counts v).2 = z.val.guideTail v then
        reachedReceiverRetimedSpectator (hR := hR) G₀ hgap tail old rest dates₀ s₀' z.val else 0)
      rotor =
    varyingInletSynthesis S P level armed
      (fun z : Labels => if ∀ v, (tail.counts v).2 = z.val.guideTail v then
        reachedReceiverRetimedSpectator (hR := hR) G₀ hgap tail old rest dates₁ s₁' z.val else 0)
      rotor := by
  congr 1
  funext z
  rw [reachedReceiverRetimedSpectator_eq, reachedReceiverRetimedSpectator_eq, funext hdates]

end QG.Scalar.Records
