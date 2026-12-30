import QG.Scalar.Dynamics.Einstein.Transport.OrbitMarkedSet
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedFaces
import QG.Scalar.Dynamics.Einstein.Transport.OrbitTimeCover
import QG.Scalar.Dynamics.Einstein.Transport.OrbitTangentJoint
import QG.Scalar.Dynamics.Einstein.Transport.OrbitWindowEnd

/-! A single finite cover of the moving dates gives a compact set
containing the inverse images of a fixed core test at every marked end. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (AmpCore TangentBound tangentId regularMark xNorm_zero x_zero)
open QG.Scalar.Geometry.DifferenceProof (mapValid normCongr)
open QG.Scalar.Geometry (lower_X)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {U : Set History} {F : Geometry.EinsteinFlow c} {r : ℝ}
    {d h : ℕ → History} {i : ℕ} {R : ℕ → Tangent}

theorem orbit_inverse_images (he : e.flow = F.flow) (hs : OrbitStability e)
    (hr : r ∈ Ioc 0 F.size) (hC : OrbitTangentControl F r)
    (hδ : e.small ≤ r / F.growth) (hτ : e.time ≤ F.time / F.growth / 2)
    (hU : Canonical.GoodFamily e U) (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n))
    (hi : ∀ n, (h n).length ≤ i → R n = tangentId)
    (v : Amp) (hv : AmpCore c v)
    (hInv : ∀ n, i < (h n).length → (R n).inverse (toAmp c v) =ᵐ[volume]
      toAmp c (F.tangent (Canonical.follow e ((h n).take (i+1))) v (-(waitTime (h n) i)))) :
    TotallyBounded (range fun n => ampLp ((R n).inverse (toAmp c v))) := by
  obtain ⟨B,hB⟩ := orbit_wait_bounded e hU i
  obtain ⟨D,hFinite,hD,hCover⟩ := orbit_time_cover hr.1 F.sizes.2.1 B
  let a (p : Amp × ℝ) := ampLp (toAmp c (F.tangent p.1 v p.2))
  let P (δ : ℝ) := orbitMarkedSet e U δ ×ˢ Icc (-(F.time / δ)) (F.time / δ)
  have hImages (δ : ℝ) (hδ : δ ∈ D) :
      (∃ K, ∀ y ∈ orbitMarkedSet e U δ, F.TangentInterval K y (F.time / δ)) ∧
      IsCompact (a '' P δ) := by
    obtain ⟨hCompact,M,hM⟩ := orbit_marked_set hs hU δ
    obtain ⟨hI,hCompact',_⟩ :=
      hC (hD hδ) (fun y hy => ⟨hy.1,hy.2.1⟩) hM hCompact hv
    exact ⟨hI,hCompact'⟩
  have hAll : IsCompact (⋃ δ ∈ D, a '' P δ) :=
    hFinite.isCompact_biUnion fun δ hδ => (hImages δ hδ).2
  apply (hAll.insert (ampLp (toAmp c v))).totallyBounded.subset
  rintro _ ⟨n,rfl⟩
  by_cases hLive : i < (h n).length
  · let y := Canonical.follow e ((h n).take (i+1))
    let t := waitTime (h n) i
    have hRegular := regularMark e (regular_of_goodFamily e hU (hd n)) (hm n)
    obtain ⟨hSize,hTime⟩ := orbit_window_end e he hr hδ hτ hRegular hLive
    obtain ⟨δ,hMem,hy,ht⟩ := hCover (Real.sqrt_nonneg _) hSize (abs_nonneg t)
      (hB _ (hd n) _ (hm n)) hTime
    have hNext := marked_take (hm n) (i+1)
    have hy' : y ∈ orbitMarkedSet e U δ :=
      ⟨(mark_bound e hU (hd n) hNext).1,hy,y,mem_insert_of_mem _
        ⟨d n,hd n,_,hNext,rfl⟩,EventuallyEq.rfl⟩
    obtain ⟨K,hI⟩ := (hImages δ hMem).1
    have ht' : |-t| ≤ F.time / δ := by rwa [abs_neg]
    have hV := ((hI y hy').physical hv).1 _ ht'
    refine mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨δ,hMem,(y,-t),⟨hy',abs_le.mp ht'⟩,?_⟩)
    exact (ampLp_congr (mapValid (R n).continuous.2 hv.2) hV.1.2 (hInv n hLive)).symm
  · dsimp only
    rw [hi n (Nat.le_of_not_gt hLive)]
    exact mem_insert _ _

end QG.Scalar.Dynamics.Einstein
