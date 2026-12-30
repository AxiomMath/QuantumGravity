import QG.Scalar.Integration.Propagation.RegisteredFieldMenu
import QG.Scalar.Integration.Propagation.RegisteredSignedPrefix

/-! Actual soft site inputs and whole signed Weyl factors for the
registered continuation lists. -/

noncomputable section

open Set
open scoped NNReal

namespace QG.Scalar.Integration.RegisteredContinuation

open ScalarModel Witness Boson Scattering Scattering.AnnularFrame Scattering.ParticleCalibration

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem wholeFactors_mono {H : Hilbert} (Q : Set (Unitary H H)) {m n : ℕ}
    (h : m ≤ n) : continuationWholeFactors Q m ⊆ continuationWholeFactors Q n := by
  induction n, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ n hn ih => exact fun _ hu => Or.inl (ih hu)

private theorem mem_wholeFactors_one {H : Hilbert} {Q : Set (Unitary H H)} {u : Unitary H H}
    (hu : u ∈ Q) : u ∈ continuationWholeFactors Q 1 := by
  refine Or.inr ⟨u, hu, LinearIsometryEquiv.refl ℂ _, rfl, ?_⟩
  ext v
  rfl

variable {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A) (σ : ℝ) (T : Table c) (B : ℕ → ℝ≥0)
    (F : FactorFamily (elementaryBoundary c)) (extra : ℕ → Set (Unitary completedHilbert completedHilbert))
    (pieces : ℕ → ℕ)

local notation "X" => S.core.fullSignedRealization
local notation "Changes" => (fun i => fieldUnits F ∪ extra i)
local notation "Ops" => factors S σ T B Changes pieces

private theorem scaling_mem_fieldFactors {i : ℕ} (hp : 0 < pieces i) {L : ℝ} (hL : L ∈ scales i) :
    (X).F.scaling L ∈ Ops i := by
  unfold factors
  apply wholeFactors_mono _ hp
  exact mem_wholeFactors_one (Or.inl (Or.inr ⟨L, hL, rfl⟩))

/-- Either sign of the registered stock contains its actual vacuum. -/
theorem vacuum_mem_fieldStock (N : ℕ → ℕ) (i : ℕ) (b : Bool) :
    (X).o ∈ stock S σ T B Changes pieces N i b :=
  vacuum_mem_inputs S.core.fullSignedPackets (field S) (N i) (B i) (Ops i)

/-- The original site input is in either signed stock. The initial
dilation and the regular map occur on their given sides of the raw Weyl. -/
theorem site_mem_fieldStock (N : ℕ → ℕ) {i : ℕ} (hp : 0 < pieces i) (b : Bool)
    {L r : ℝ} (hL : L ∈ scales i) (hr : r ∈ Icc (-(B i : ℝ)) (B i))
    {z : Label} (hz : z ∈ labels c (B i)) {v a : completedHilbert.E}
    (hv : v ∈ fluctuations S.core.fullSignedPackets (N i) (B i))
    (ha : a ∈ fluctuations S.core.fullSignedPackets (N i) (B i)) :
    physicalLayerJoin X r (F.regular.map ((X).θ.boundary.cut.W z ((X).F.scaling L v))) a ∈
      stock S σ T B Changes pieces N i b := by
  have hScale := scaling_mem_fieldFactors S σ T B F extra pieces hp hL
  have hRegular : F.regular.map ∈ Ops i :=
    extra_mem_factors S σ T B Changes pieces hp (Or.inl (regular_mem_fieldUnits F))
  let idU : Unitary (X).H (X).H := LinearIsometryEquiv.refl ℂ (X).H.E
  have hId : idU ∈ Ops i := by
    unfold factors
    exact wholeFactors_mono _ (Nat.zero_le (pieces i)) rfl
  have hSite := site_mem_inputs (x := X) (p := S.core.fullSignedPackets)
    (N := N i) (B := B i) (changes := Ops i) (r := r) (f := z) (v := v) (a := a)
    (i := (X).F.scaling L) (z := idU) (o := F.regular.map)
    (field S) hr hz hv ha hScale hId hRegular
  exact hSite

/-- Each sign of the conjugated Weyl fits as an uncut three-piece
factor, with the inverse first and the forward map last. -/
theorem conjugatedWeyls_mem_fieldFactors {i : ℕ} (hp : 3 ≤ pieces i)
    {U : Unitary completedHilbert completedHilbert}
    (hU : U ∈ fieldUnits F) (hInverse : U.symm ∈ fieldUnits F) {z : Label}
    (hz : z ∈ labels c (B i)) :
    (U.symm.trans ((X).θ.boundary.cut.W z)).trans U ∈ Ops i ∧
      (U.symm.trans ((X).θ.boundary.cut.W (-z))).trans U ∈ Ops i := by
  let Q := Changes i ∪
    particles S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower T ∪
    weyls (field S) (B i) ∪ (X).F.scaling '' scales i ∪
    continuationReferenceWait (x := X) (S.fit.map.trans S.low.apply) '' Icc (-(B i : ℝ)) (B i)
  have hForward : U ∈ Q := Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hU))))
  have hInv : U.symm ∈ Q := Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hInverse))))
  have hWhole (W : Unitary completedHilbert completedHilbert) (hW : W ∈ weyls (field S) (B i)) :
      (U.symm.trans W).trans U ∈ continuationWholeFactors Q (pieces i) := by
    apply wholeFactors_mono Q hp
    exact Or.inr ⟨U, hForward, U.symm.trans W,
      Or.inr ⟨W, Or.inl (Or.inl (Or.inr hW)), U.symm, mem_wholeFactors_one hInv, rfl⟩, rfl⟩
  obtain ⟨hPlus, hMinus⟩ := mem_weyls (field S) hz
  exact ⟨hWhole _ hPlus, hWhole _ hMinus⟩

end QG.Scalar.Integration.RegisteredContinuation
