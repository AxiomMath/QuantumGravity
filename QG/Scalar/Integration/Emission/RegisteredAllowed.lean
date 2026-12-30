import QG.Scalar.Integration.Placement.RegisteredClockComplement
import QG.Scalar.Integration.Placement.RegisteredOpeningShifts
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockPlacement
import QG.Scalar.Scattering.Reserves.ReserveClosed

/-! The full admitted column satisfies the actual placement tests, on the same spins and
residual particles as the inserted Fock wave. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical Canonical.PolygonView Canonical.EmissionSpace
open Canonical.BH.IdleLaw (Live Feed)
open QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen (ReadsTT ScalarClockBand)
open private occupied_orderedCover splitCoordinates
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction
open private reserve_wave_subsequence from QG.Scalar.Scattering.Reserves.ReserveClosed
open private formSectors from QG.Scalar.Integration.Emission.HardPriceForm

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

namespace RegisteredEmission

variable {c : Constants} {x : Realized c} {b : Radius} {s : IdleLaw.Setting}
    {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}
    {price : Body.Calibration b} {initial : ℕ} {e τ C : ℝ}
    {F : Mat3 × Space3 → x.H.E} {f : ℝ → Shape41 → ℂ} {v : x.H.E}

private theorem all_permutations (hF : Residual x price s μ initial e τ C F)
    (hv : Placed x A f F v) (N : ℕ) :
    ∀ᵐ k : Shell N ∂volume,
      ∀ (odd : Bool) (n : ℕ) (hN : 16 + scalarCount odd + n = N) (π : Equiv.Perm (Fin N)),
        let p := (k ∘ π) ∘ Fin.cast hN
        (splitCoordinates c odd n p).1 ∈ A.momenta '' A.domain odd →
        ∀ (σ : Spins n) t, x.F.wave _ v p (insertSpins odd t σ) ≠ 0 →
          ‖Body.momentum c p‖ ≤ 0.02 * r s.1 ∧
          EmissionRest.Allowed c price s initial e τ C (fun i : Fin n =>
            p (Fin.natAdd (16 + scalarCount odd) i)) σ := by
  refine ae_all_iff.mpr fun odd => ae_all_iff.mpr fun n => ae_all_iff.mpr fun hN => ?_
  subst N
  exact ae_all_iff.mpr fun π =>
    (Boson.shell_perm_preserving π).quasiMeasurePreserving.ae (ordered_support hF hv odd n)

/-- One physical simple tensor at any copy depth, on both the low and
the high branch. The scalar tag is removed if and only if it is present. -/
theorem placed_allowed (hA : ReadsTT A) (hband : ScalarClockBand A)
    (hF : Residual x price s μ initial e τ C F) (hv : Placed x A f F v) :
    IdleLaw.allowed x (r s.1) v := by
  intro N
  have hs : ∀ᵐ k : Shell N ∂volume, ∀ (π : Equiv.Perm (Fin N)) σ,
      x.F.wave N v (k ∘ π) (σ ∘ π) = x.F.wave N v k σ :=
    ae_all_iff.mpr fun π => (x.F.valid N v).2.1 π
  have ho : ∀ᵐ k : Shell N ∂volume, ∀ π : Equiv.Perm (Fin N), ∀ σ,
      x.F.wave N v (k ∘ π) σ ≠ 0 → Occupied A c (k ∘ π) σ :=
    ae_all_iff.mpr fun π => (Boson.shell_perm_preserving π).quasiMeasurePreserving.ae (hv.1 N)
  filter_upwards [hv.1 N, all_permutations hF hv N, hs, ho] with k hk hp he hc σ hn
  obtain ⟨odd, n, hN, π, hm, j, t, hσ⟩ := occupied_orderedCover A (hk σ hn)
  subst N
  change σ ∘ π = insertSpins odd t j at hσ
  have hnπ : x.F.wave _ v (k ∘ π) (σ ∘ π) ≠ 0 := by rw [he π σ]; exact hn
  have hi := residual_indices hA hband π hm hσ (hc π _ hnπ)
  rw [hσ] at hnπ
  have ht := hp odd n rfl π hm j t hnπ
  have hmom : Body.momentum c (k ∘ π) = Body.momentum c k :=
    congrArg (c.length • ·) (Equiv.sum_comp π k)
  refine ⟨clock_count (hk σ hn), ?_, ?_⟩
  · rw [← hmom]; exact ht.1
  change residualTest c (r s.1) k σ (clockParticles c (r s.1) k σ)ᶜ
  rw [hi]
  let ι := (Fin.natAddEmb (16 + scalarCount odd) : Fin n ↪ _).trans π.toEmbedding
  have hspin : σ ∘ ι = j := by
    funext i
    change (σ ∘ π) (Fin.natAdd (16 + scalarCount odd) i) = j i
    rw [hσ, insertSpins, Fin.addCases_right]
  apply residual_test (s := s) (price := price) (initial := initial) (e := e) (τ := τ) (C := C) k σ ι
  rw [hspin]
  exact ht.2

/-- Support survives the closed span. A subsequence can be chosen
separately on each sector. No common conull set over input vectors is used. -/
theorem allowed_closure {R : ℝ} {G : Set x.H.E}
    (hG : ∀ u ∈ G, IdleLaw.allowed x R u)
    (hv : v ∈ closure (Submodule.span ℂ G : Set x.H.E)) : IdleLaw.allowed x R v := by
  have hlin (u : x.H.E) (hu : u ∈ Submodule.span ℂ G) : IdleLaw.allowed x R u := by
    induction hu using Submodule.span_induction with
    | mem w hw => exact hG w hw
    | zero =>
      intro n
      filter_upwards [Fields.wave_zero (formSectors x) n] with k hk σ hn
      exact (hn (congrFun hk σ)).elim
    | add u w _ _ h₁ h₂ =>
      intro n
      filter_upwards [(formSectors x).wave_add n u w, h₁ n, h₂ n] with k hk hu hw σ hn
      by_cases hz : x.F.wave n u k σ = 0
      · apply hw σ
        intro hw₀
        have he := congrFun hk σ
        change x.F.wave n (u + w) k σ = x.F.wave n u k σ + x.F.wave n w k σ at he
        exact hn (by rw [he, hz, hw₀, add_zero])
      · exact hu σ hz
    | smul z w _ h =>
      intro n
      filter_upwards [(formSectors x).wave_smul n z w, h n] with k hk hw σ hn
      apply hw σ
      intro hz
      have he := congrFun hk σ
      change x.F.wave n (z • w) k σ = z • x.F.wave n w k σ at he
      exact hn (by rw [he, hz, smul_zero])
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hv
  intro n
  obtain ⟨a, _, ha⟩ := reserve_wave_subsequence x n ht
  filter_upwards [ha, ae_all_iff.mpr (fun m => hlin (u (a m)) (hu (a m)) n)] with k hk hs σ hn
  obtain ⟨m, hm⟩ := ((tendsto_pi_nhds.mp hk σ).eventually_ne hn).exists
  exact hs m σ hm

end RegisteredEmission

namespace RegisteredOpeningColumns

open Witness Boson QG.Approximation

variable {c : Constants} {N : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration N C τ}
    {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O)
    (H : L.Bounds) (P : PrincipalFactors c) {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan (L.family H P).finalLaws axes m) (o : OperatingData completedHilbert)

local notation "F" => L.family H P
local notation "X" => finalCut F p o

/-- The placement field for every admitted column follows from the same generator equality
already used for the two shift actions. -/
theorem allowedOfCopies {w : Field X} {J : ℝ} {barrier : Barrier}
    {Y : Canonical.BH.System w (registeredFactors F p o) J barrier}
    (W : QG.Scalar.Microscopic.PhysicalStationaryOpening.Family Y)
    {feed : ∀ s : Live Y, Feed QG.Scalar.Binding.radiusCalibration (W.table.atKey s)} {IZ : Iso (X).H (X).H}
    (copies : ∀ s : Live Y, Copies QG.Scalar.Binding.radiusCalibration (W.table.atKey s).initial
      (feed s).bodies.τ (feed s).bodies.C (W.table.atKey s).d (W.table.atKey s).polygonShapes IZ)
    (hgen : L.generators.generators =
      QG.Scalar.Microscopic.PhysicalAdmittedDepths.generators (T := W.table) (feed := feed) copies) (j : ℕ) (v : (X).H.E) :
    IdleLaw.allowed X (r j)
      (QG.Scalar.Microscopic.PhysicalClockFactor.admitted (registeredPhysicalClock (L.clock P) F p o rfl) j v) := by
  refine RegisteredEmission.allowed_closure (G := L.generators.generators 0 j) ?_ (L.read.read j v)
  rw [hgen]
  rintro u ⟨s, rfl, _, hF, _, _, _, hv⟩
  exact RegisteredEmission.placed_allowed (W.readsTT s) (W.scalarClockBand s) hF hv

end RegisteredOpeningColumns
end QG.Scalar.Integration
