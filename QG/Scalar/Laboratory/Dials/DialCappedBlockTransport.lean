import QG.Scalar.Laboratory.Dials.DialOrderedPermutations
import QG.Scalar.Laboratory.Dials.DialRadialAssembly
import QG.Scalar.Laboratory.Dials.DialCappedSectors
import QG.Scalar.Laboratory.Dials.DialOrderedBlockUnion

/-! Apply the assembled radial operation to a block of the original Fock carrier. -/

noncomputable section

set_option maxHeartbeats 1000000

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Scalar.Microscopic
open private AmbientSector sectorRep from QG.Boson.Completion
open private dial_wave_count_iff from QG.Scalar.Laboratory.Dials.DialPacketDensity

variable {c : Constants} (x : Realized c) {ι : Type} [Fintype ι] (a b : ι → ℝ)
  (M : ∀ i, dialRadialSpace (a i) (b i) →L[ℂ] dialRadialSpace (a i) (b i))

/-- For a single symmetric occupation carried by a finite union of radial products, the
assembled map stays on the same original wave carrier and inherits the sharp cap. -/
theorem exists_dialRadialAssembly_cappedSector (n : ℕ) (t : Finset (Fin n → ι)) (v : x.H.E)
    (hDisj : Pairwise fun i j => Disjoint (dialRadialBand (a i) (b i)) (dialRadialBand (a j) (b j)))
    (hSupport : ∀ᵐ k : Shell n ∂volume,
      (∀ p ∈ t, k ∉ univ.pi (fun j => dialRadialBand (a (p j)) (b (p j)))) →
        x.F.wave n v k = 0)
    {d δ D : ℝ} (hδ : 0 ≤ δ) (hD : d + c.hbar * n * δ ≤ D) (hWidth : ∀ i, b i - a i ≤ δ)
    (hLow : ∀ p ∈ t, ∑ j, c.hbar * a (p j) ≤ d) :
    ∃ w, x.F.wave n w =ᵐ[volume]
        sectorRep (dialOrderedMap (dialRadialAssembly a b M) n
          (dialOrderedOfWave (x.F.wave n v) ((visitSectors x).valid n v)) : AmbientSector n) ∧
      (∀ m, m ≠ n → x.F.wave m w =ᵐ[volume] 0) ∧ x.F.energy.P (Iic D) w = w := by
  let A := dialRadialAssembly a b M
  let q := dialOrderedOfWave (x.F.wave n v) ((visitSectors x).valid n v)
  obtain ⟨w, hw, hZero⟩ := exists_dialOrderedMap_singleSector (n := n) (visitSectors x) A v
  refine ⟨w, hw, hZero, ?_⟩
  let S (p : Fin n → ι) (j : Fin n) := dialRadialBand (a (p j)) (b (p j))
  have hM (p : Fin n → ι) (j : Fin n) := (dialRadialBand_isOpen (a (p j)) (b (p j))).measurableSet
  have hOrdered : ∀ᵐ k : Shell n ∂volume,
      (∀ p ∈ t, k ∉ univ.pi (S p)) →
        sectorRep (q : AmbientSector n) k = 0 := by
    filter_upwards [dialOrderedOfWave_rep (x.F.wave n v) ((visitSectors x).valid n v), hSupport]
      with k hq hk hOut
    exact hq.trans (hk hOut)
  have hMapped := dialOrderedMap_preserves_finite_union S hM A
    (fun p j u => dialRadialAssembly_mask a b M hDisj (p j) u) t q hOrdered
  have hc : x.F.number.P (Iic (n : ℝ)) w = w :=
    (dial_wave_count_iff x w n).mpr fun m hm => hZero m hm.ne'
  apply dialEnergyCutoff_of_radialProducts x a b hδ hD hWidth hc
  intro m _
  by_cases hm : m = n
  · subst m
    filter_upwards [hw, hMapped] with k he hk hNonzero
    change x.F.wave n w k = _ at he
    rw [he] at hNonzero
    have hSome : ∃ p ∈ t, k ∈ univ.pi (S p) := by
      by_contra hNone
      exact hNonzero (hk fun p hp hIn => hNone ⟨p, hp, hIn⟩)
    obtain ⟨p, hp, hIn⟩ := hSome
    exact ⟨p, fun j => hIn j (mem_univ j), hLow p hp⟩
  · filter_upwards [hZero m hm] with k hk hNonzero
    exact (hNonzero hk).elim

end QG.Scalar.Laboratory
