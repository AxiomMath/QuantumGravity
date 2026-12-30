import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMarkedLayout
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMarkedRotation
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMarkerRead
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateExteriorPair

/-! The physical marking isometry of one moving Bose cell. A secondary
triple corrects the scalar parity, then the shifted primary is attached
with its original total-momentum fibre coefficient. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel.BH QG.Scalar.Laboratory
open QG.ScalarModel hiding assemble
open scoped Classical

namespace QG.Scalar.Binding.PrivateDoubleMarker

open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.BodyPlacement (Supported RotationSinglet)
open MovingBlockSymmetrization (assemble)
open PrivateMarkerRead (Marker)
open PrivateFockMarker (wave scalar radial)
open PrivateMarkedLayout (base inner_zero inner_support assemble_secondary assemble_primary)
open PrivateMarkedRotation (marked_singlet)
open PressureFillingOccupationLocalization (test)
open private primary primary_eq secondary_bounds boundaries from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling

variable {c : Constants} {radius : Radius} (x : Realized c) (p : Body.Calibration radius)
    (a : Cell) {C τ lower r δ ε ℓ : ℝ} {n : ℕ} {H : Hilbert}

/-- The allowed state before appending the two triples. -/
def Input (C τ : ℝ) (e : Bool) (n : ℕ) (v : x.H.E) : Prop :=
  RotationSinglet x v ∧ (∀ j, j ≠ n → x.F.wave j v =ᵐ[volume] 0) ∧
  ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
    base p c a C τ k σ ∧
    Even ((Finset.univ.filter (fun j => σ j = sc)).card + (if e then 3 else 0) + 3)

private theorem secondary (hb : MovingFilling.Bands p a)
    (z : Marker x false a.scale τ lower r δ) (e : Bool) (U : Iso H x.H)
    (hU : ∀ v, Input x p a C τ e n (U v)) :
    ∃ l : ℕ, ∃ V : Iso H x.H, ∀ v,
      RotationSinglet x (V v) ∧
      (∀ j, j ≠ n+l → x.F.wave j (V v) =ᵐ[volume] 0) ∧
      (∀ᵐ k ∂volume, ∀ σ, x.F.wave (n+l) (V v) k σ ≠ 0 →
        PrivateMarkedLayout.inner p c a C τ (n := n) l k σ) ∧
      ((l = 0 ∧ V v = U v) ∨
       (l = 3 ∧ x.F.wave (n+3) (V v) =ᵐ[volume] assemble (n := n) (h := 0) (l := 3)
         (addSlot (x.F.wave n (U v)) (wave c false a.scale τ)))) := by
  cases e
  · refine ⟨0,U,fun v => ⟨(hU v).1,(hU v).2.1,?_,Or.inl ⟨rfl,rfl⟩⟩⟩
    filter_upwards [(hU v).2.2] with k hk σ hn
    exact inner_zero p c a (hk σ hn).1 (hk σ hn).2
  · let S := {k | frequency c k ∈ Body.filling a.scale}
    have hu (v : H.E) : ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (U v) k σ ≠ 0 → ∀ i, k i ∈ S :=
      (hU v).2.2.mono fun _ h σ hn => (h σ hn).1.1
    have hz : ∀ᵐ k ∂volume, ∀ σ, wave c false a.scale τ k σ ≠ 0 → ∀ i, k i ∉ S := by
      refine ae_of_all _ fun k σ hn i hi => ?_
      have h := (secondary_bounds.mp ((z.support k σ hn).2.2 i)).2
      exact (hi.1.trans_lt (h.trans_lt (boundaries p hb).2.1)).false
    obtain ⟨V,hOff,hOn⟩ := oneDate_markedRange_isometry x U _ z.valid z.mass hz hu
      (fun v => (hU v).2.1)
    refine ⟨3,V,fun v => ⟨marked_singlet x _ _ (hU v).1 _ (scalar _ _ _ _) (radial _ _ _ _)
      (hOff v) (hOn v),hOff v,?_,Or.inr ⟨rfl,hOn v⟩⟩⟩
    have hs := assemble_secondary p c a (C := C) (τ := τ) (n := n)
      (f := x.F.wave n (U v)) (g := wave c false a.scale τ) (hU v).2.2 z.support
    filter_upwards [hOn v,hs] with k hk h σ hn
    exact h σ (by rwa [← hk])

/-- The actual single-degree residual remains available before the last
three slots are symmetrized, including its support on the same price cell. -/
def Marked (C τ : ℝ) (n l : ℕ) (v : x.H.E) : Prop :=
  RotationSinglet x v ∧
  (∀ j, j ≠ n+l+3 → x.F.wave j v =ᵐ[volume] 0) ∧
  Supported x v (fun _ k σ => PrivateMarkedShell.conclusions p c a C τ k σ) ∧
  ∃ u : x.H.E, ‖u‖ = ‖v‖ ∧ RotationSinglet x u ∧
    (∀ j, j ≠ n+l → x.F.wave j u =ᵐ[volume] 0) ∧
    (∀ᵐ k ∂volume, ∀ σ, x.F.wave (n+l) u k σ ≠ 0 →
      PrivateMarkedLayout.inner p c a C τ (n := n) l k σ) ∧
    x.F.wave (n+l+3) v =ᵐ[volume] assemble (n := n+l) (h := 0) (l := 3)
      (addSlot (x.F.wave (n+l) u) (wave c true a.scale τ))

private theorem primary_apart (hb : MovingFilling.Bands p a)
    (w : Marker x true a.scale τ lower r ε) :
    ∀ᵐ k ∂volume, ∀ σ, wave c true a.scale τ k σ ≠ 0 → ∀ i,
      ¬ (frequency c (k i) ∈ Body.filling a.scale ∨ Body.secondMarker a.scale (frequency c (k i))) := by
  refine ae_of_all _ fun k σ hn i hi => ?_
  have h : frequency c (k i) ∈ primary a.scale := (w.support k σ hn).2.2 i
  rw [primary_eq hb.scale] at h
  rcases hi with hF | hS
  · exact (hF.1.trans_lt (h.2.trans hb.primaryFilling)).false
  · exact ((secondary_bounds.mp hS).2.trans_lt (hb.secondPrimary.trans h.1)).false

set_option maxHeartbeats 1000000 in
/-- Install both markers with one isometry on the chosen parity space.
All of its vectors satisfy the canonical spectral tests and one common
whole-configuration exterior bound on the original Fock chart. -/
theorem install (hb : MovingFilling.Bands p a) (hscale : 10 ≤ a.scaleIndex)
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2048) (hC : 3 ≤ C)
    (z : Marker x false a.scale τ lower r δ) (w : Marker x true a.scale τ lower r ε)
    (e : Bool) (U : Iso H x.H) (hU : ∀ v, Input x p a C τ e n (U v))
    (hℓ : 0 < ℓ) (hlen : lower*a.scale*c.length ≤ ℓ) {D : ℝ} (hD : 1 ≤ D)
    (hn : (n:ℝ) ≤ D * a.scale ^ 2) (N : ℕ)
    (hδ : δ ≤ D/a.scale^(N+8)) (hε : ε ≤ D/a.scale^(N+8))
    (hTail : ∀ v, ‖test x hℓ r n (U v)‖ ≤ D/a.scale^(N+8) * ‖U v‖) :
    ∃ l : ℕ, l ≤ 3 ∧ ∃ W : Iso H x.H, ∀ v,
      Marked x p a C τ n l (W v) ∧
      ‖test x hℓ r (n+l+3) (W v)‖ ≤ (3*D*(D+6)^4)/a.scale^N * ‖W v‖ := by
  obtain ⟨l,V,hV⟩ := secondary x p a hb z e U hU
  let S := {k | frequency c k ∈ Body.filling a.scale ∨ Body.secondMarker a.scale (frequency c k)}
  have hv (v : H.E) : ∀ᵐ k ∂volume, ∀ σ, x.F.wave (n+l) (V v) k σ ≠ 0 → ∀ i, k i ∈ S :=
    (hV v).2.2.1.mono fun _ h σ hn => inner_support p c a (h σ hn)
  obtain ⟨W,hOff,hOn⟩ := oneDate_markedRange_isometry x V _ w.valid w.mass
    (primary_apart x p a hb w) hv (fun v => (hV v).2.1)
  have hl : l ≤ 3 := by
    rcases (hV 0).2.2.2 with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  refine ⟨l,hl,W,fun v => ?_⟩
  obtain ⟨hSing,hZero,hInner,hMiddle⟩ := hV v
  have hMarked := marked_singlet x _ _ hSing _ (scalar _ _ _ _) (radial _ _ _ _) (hOff v) (hOn v)
  refine ⟨⟨hMarked,hOff v,?_,V v,(V.norm_map v).trans (W.norm_map v).symm,
    hSing,hZero,hInner,hOn v⟩,?_⟩
  · intro j
    by_cases hj : j = n+l+3
    · subst j
      have hs := assemble_primary p c a (g := wave c true a.scale τ) hb hscale hτ hτ' hC
        hInner w.support
      filter_upwards [hOn v,hs] with k hk h σ hne
      exact h σ (by rwa [← hk])
    · filter_upwards [hOff v j hj] with k hk σ hne
      exact (hne (congrFun hk σ)).elim
  · have ha : 1 ≤ a.scale := one_le_pow₀ (Nat.one_le_cast.mpr (by omega : 1 ≤ a.scaleIndex))
    rw [W.norm_map, ← U.norm_map v]
    exact PrivateExteriorPair.exterior x hℓ r ha hD hn N (U v) z.vector (V v) w.vector (W v)
      z.unit w.unit (hTail v) ((z.exterior hℓ hlen).trans hδ) ((w.exterior hℓ hlen).trans hε)
      ((V.norm_map v).trans (U.norm_map v).symm) hMiddle z.sector w.sector (hOn v)


end QG.Scalar.Binding.PrivateDoubleMarker
