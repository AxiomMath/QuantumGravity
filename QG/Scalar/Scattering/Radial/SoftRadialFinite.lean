import QG.Scalar.Scattering.Radial.SoftRadialTail
import QG.Scalar.Scattering.Radial.SoftRadialPermutation

/-! The same finite set recovers the stationary entry by the canonical
angular partition and the dated series by its active terms. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel hiding block transform
open Canonical.ActiveBands Canonical.RadialForms Canonical.LogMass

variable {c : Constants} {x : Realized c} {U V : Set (Shell 2)} {r : ℝ}
  {A : CollisionData} {d : Canonical.ActiveBands.Data} {J : Finset ℕ}

private theorem softRadial_entry_sum (p : Packets x) {u : Sector 2} {v : Sector 3}
    (hz : ∀ n ∉ J, contraction (block d A c n 2 3) u v =ᵐ[p.measure 2 3] fun _ => 0)
    (h : ∀ n ∈ J, readable p (block d A c n 2 3) u v) :
    entry p (prescribedBlock A c true 2 3) u v = ∑ n ∈ J, entry p (block d A c n 2 3) u v := by
  have hm : ∀ᵐ z ∂p.measure 2 3, ∀ n ∉ J, contraction (block d A c n 2 3) u v z = 0 :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr (hz n)
  unfold entry
  rw [← integral_finsetSum _ h]
  apply integral_congr_ae
  filter_upwards [hm] with z hz
  have hs : HasSum (fun n => contraction (block d A c n 2 3) u v z)
      (contraction (prescribedBlock A c true 2 3) u v z) := by
    unfold contraction
    exact hasSum_sum fun i _ => hasSum_sum fun j _ =>
      ((reconstruct d A c le_rfl (by decide : 2 ≤ 3) (p := z.1) (q := z.2) trivial i j).mul_left
        (conj (v z.2 j))).mul_right (u z.1 i)
  exact hs.unique (hasSum_sum_of_ne_finset_zero hz)

/-- The cutoff precedes the choice of both dates, all input packets,
the principal-value cutoff and the ordered test. -/
theorem softRadial_finite (p : Packets x) (A : CollisionData) (d : Canonical.ActiveBands.Data)
    (h : Hard U V) (hr : 0 < r) (R : ℝ) :
    let Q := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    ∃ J : Finset ℕ, 0 ∉ J ∧ ∀ᶠ a in 𝓝[>] (0:ℝ),
      ∀ {u : Sector 2} {v : Sector 3}, (∀ k ∉ U, ∀ i, u k i = 0) →
      (∀ k ∉ Q, ∀ j, v k j = 0) → Ordered (cartesian c v) →
      let X := rescalePacket a u
      let Y := softPacket a v
      ((∀ n ∈ J, readable p (block d A c n 2 3) X Y) →
        entry p (prescribedBlock A c true 2 3) X Y = ∑ n ∈ J, entry p (block d A c n 2 3) X Y) ∧
      ∀ ϑ t,
        let f := fun n => active p ϑ (some (width d n)) (block d A c n 2 3)
          (labTimedSector t X) (labTimedSector t (symmetrize Y))
        HasSum f (∑ n ∈ J, f n) := by
  intro Q
  obtain ⟨N,hN⟩ := softRadial_tail p A d h hr R
  let J := (Finset.range N).erase 0
  have hcut (n) (hn : n ∉ J) : n = 0 ∨ N ≤ n := by
    simp only [J,Finset.mem_erase,Finset.mem_range] at hn
    omega
  refine ⟨J,Finset.notMem_erase _ _,?_⟩
  filter_upwards [self_mem_nhdsWithin,hN] with a ha ht u v hu hv ho X Y
  refine ⟨softRadial_entry_sum p (fun n hn => ht n (hcut n hn) hu hv
    (.refl (width_bounds d n).1.le _) (.refl (width_bounds d n).1.le _)),?_⟩
  intro ϑ t f
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  have hw := width_bounds d n
  have hl := ht n (hcut n hn) hu hv (.lab hw.1.le t X) (.timed ϑ hw.1 t Y)
  have hr' := ht n (hcut n hn) hu hv (.timed ϑ hw.1 t X) (.lab hw.1.le t Y)
  have hs : SoftOutputPermutation (block d A c n 2 3) := softBand_permutation A c d n
  dsimp only [f]
  rw [hs.active p ϑ (w := some (width d n)) hw (labTimedSector t X) (ordered_softPacket c ha v ho) t
    ((integrable_zero _ _ _).congr hl.symm) ((integrable_zero _ _ _).congr hr'.symm)]
  unfold active entry
  rw [integral_congr_ae hl,integral_congr_ae hr',integral_zero,sub_zero,zero_div]

end QG.Scalar.Scattering
