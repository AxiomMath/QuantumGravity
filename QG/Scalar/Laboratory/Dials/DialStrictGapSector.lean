import QG.Scalar.Laboratory.Dials.DialSharpPartition
import QG.Scalar.Laboratory.Dials.DialFiniteSmoothRange

/-! Apply a finite smooth radial operation on the closed input energy cut
and recover the resulting wave in the original packet span at the outer cap. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Scalar.Microscopic
open private ambient_eq from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private dialScreenPoint from QG.Scalar.Laboratory.Dials.DialOrderedSector

variable {c : Constants} (x : Realized c) {ι : Type} (e : ι → Amp)

/-- A single finite radial grid and smooth one-leg map send each supported
input wave to the original finite zero-clock packet span at the outer cap. -/
theorem exists_dialStrictGap_mappedSector {d D δ : ℝ} {m n : ℕ}
    (hδ : 0 < δ) (hTop : d < c.hbar * ((m : ℝ) * δ))
    (hD : d + c.hbar * n * δ ≤ D)
    (M : ∀ i : Fin m, dialRadialSpace (dialGridLower δ i) (dialGridUpper δ i) →L[ℂ]
      dialRadialSpace (dialGridLower δ i) (dialGridUpper δ i))
    (W : Submodule ℂ dialScreen) [Module.Finite ℂ W] (he : ∀ i, Amplitude (e i))
    (hW : ∀ u : W, ∃ f : RemainderAmplitude e, Annular f.val.val ∧
      ampLp f.val.val = ((u : dialScreen) : RealFrameAmbient))
    (hM : ∀ f : RemainderAmplitude e,
      dialRadialAssembly (dialGridLower δ) (dialGridUpper δ) M
        (dialScreenPoint f.val.val f.val.property) ∈ W)
    (v : x.H.E) (hv : v ∈ dialOrthogonalCoherentSpan (visitSectors x) e)
    (hCut : x.F.energy.P (Iic d) v = v) :
    ∃ w ∈ dialPhysicalPacketSpace x e,
      x.F.energy.P (Iic D) w = w ∧
      (∀ j, j ≠ n → x.F.wave j w =ᵐ[volume] 0) ∧
      dialFockSectorRead (visitSectors x) n w =
        dialOrderedMap (dialRadialAssembly (dialGridLower δ) (dialGridUpper δ) M) n
          (dialFockSectorRead (visitSectors x) n v) := by
  let a := dialGridLower (m := m) δ
  let b := dialGridUpper (m := m) δ
  let t := dialGridBlocks c.hbar d δ m n
  have hSupport : ∀ᵐ k : Shell n ∂volume,
      (∀ p ∈ t, k ∉ univ.pi (fun j => dialRadialBand (a (p j)) (b (p j)))) →
        x.F.wave n v k = 0 := by
    filter_upwards [(labEnergyCutoff_iff_wave x d v).mp hCut n,
      dialGridBlocks_ae_cover c.quantum hδ m n hTop] with k hk hCover hOut
    by_cases hInside : (freeTotal c.hbar k).1 ≤ d
    · obtain ⟨p, hp, hpIn⟩ := hCover hInside
      exact (hOut p hp (fun j _ => hpIn j)).elim
    · exact hk (lt_of_not_ge hInside)
  obtain ⟨w, hw, hZero, hCap⟩ := exists_dialRadialAssembly_cappedSector x a b M n t v
    (dialGrid_disjoint hδ m) hSupport hδ.le hD (fun i => (dialGrid_width δ i).le)
    (fun _ hp => dialGridBlocks_low hp)
  have hWave : dialFockSectorRead (visitSectors x) n w =
      dialOrderedMap (dialRadialAssembly a b M) n (dialFockSectorRead (visitSectors x) n v) := by
    apply Subtype.ext
    apply ambient_eq
    exact (dialFockSectorRead_rep (visitSectors x) n w).trans hw
  exact ⟨w, dialMappedSector_mem_originalPackets x e W he hW _ hM n v w hv hWave hZero,
    hCap, hZero, hWave⟩

end QG.Scalar.Laboratory
