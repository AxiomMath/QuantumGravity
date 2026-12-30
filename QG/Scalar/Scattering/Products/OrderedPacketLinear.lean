import QG.Scalar.Scattering.Products.OrderedColumns
import QG.Scalar.Scattering.Products.OrderedProductMotion
import QG.Scalar.Scattering.Collision.Angular.PairHardLeading
import QG.Scalar.Scattering.Gram

/-! Linearity and a uniform norm bound for the difference of the ordered end and free columns. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private fockSectorCoordinates from QG.Scalar.Scattering.Radial.FockRadialAssembly

private theorem cartesian_packet_linear (c : Constants) {n : ℕ} (u v : Sector n) (a : ℂ) :
    cartesian c (a • u + v) = a • cartesian c u + cartesian c v := by
  funext k i
  simp only [cartesian, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc]

private theorem symmetrize_packet_linear {n : ℕ} (u v : Sector n) (a : ℂ) :
    symmetrize (a • u + v) = a • symmetrize u + symmetrize v := by
  funext k i
  simp only [symmetrize, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, add_div, mul_div_assoc]

private theorem rescale_packet_linear {n : ℕ} (u v : Sector n) (a : ℝ) (d : ℂ) :
    rescalePacket a (d • u + v) = d • rescalePacket a u + rescalePacket a v := by
  funext k i
  simp only [rescalePacket, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
  ring

/-- The zero sector satisfies the ordered Cartesian conditions. -/
theorem ordered_packet_zero (c : Constants) (n : ℕ) : Ordered (cartesian c (0 : Sector n)) := by
  have hZero : cartesian c (0 : Sector n) = 0 := by
    funext k i
    simp only [cartesian, Pi.zero_apply, zero_div]
  rw [hZero]
  exact ⟨fun _ => MemLp.zero, Eventually.of_forall fun k _ j => screen_zero (k j)⟩

/-- Ordered Cartesian packets are closed under complex linear combinations. -/
theorem ordered_packet_linear (c : Constants) {n : ℕ} {u v : Sector n}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) (a : ℂ) :
    Ordered (cartesian c (a • u + v)) := by
  rw [cartesian_packet_linear]
  refine ⟨fun i => ((hu.1 i).const_smul a).add (hv.1 i), ?_⟩
  filter_upwards [hu.2, hv.2] with k hk hl
  intro i j
  exact screen_add (screen_smul a (hk i j)) (hl i j)

variable {c : Constants} {x : Realized c}

/-- The packet injection is complex-linear on ordered Cartesian packets. -/
theorem ordered_inject_linear (p : Packets x) {n : ℕ} {u v : Sector n}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) (a : ℂ) :
    p.inject n (a • u + v) = a • p.inject n u + p.inject n v := by
  let S := fockSectorCoordinates x.F
  have huv := ordered_packet_linear c hu hv a
  apply wave_extensionality x.F
  intro m
  have hWave : x.F.wave m (a • p.inject n u + p.inject n v) =ᵐ[volume]
      a • x.F.wave m (p.inject n u) + x.F.wave m (p.inject n v) :=
    (S.wave_add m (a • p.inject n u) (p.inject n v)).trans
      ((S.wave_smul m a (p.inject n u)).add EventuallyEq.rfl)
  by_cases hm : n = m
  · subst m
    filter_upwards [p.same n _ huv, p.same n _ hu, p.same n _ hv, hWave]
      with k hSum hU hV hLin
    simp only [hSum, hLin, cartesian_packet_linear, symmetrize_packet_linear,
      Pi.add_apply, Pi.smul_apply, hU, hV]
  · filter_upwards [p.others n _ huv m hm, p.others n _ hu m hm,
      p.others n _ hv m hm, hWave] with k hSum hU hV hLin
    simp only [hSum, hLin, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, hU, hV, smul_zero, add_zero]

variable {p : Packets x} {f : Factors x} {w : Field x} {z : Residues p f w} {n : ℕ}

/-- The rescaled end column minus the rescaled free column transported by the field identification. -/
def orderedError (M : Ends z) (j : Fin n → MarkKind) (t a : ℝ) (u : Sector n) : x.H.E :=
  M.C n j t (rescalePacket a u) - x.J (x.F.free t (p.inject n (rescalePacket a u)))

/-- The column difference is complex-linear on ordered Cartesian packets at each positive scale. -/
theorem orderedError_linear (M : Ends z) (j : Fin n → MarkKind) (t : ℝ) {a : ℝ} (ha : 0 < a)
    {u v : Sector n} (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) (d : ℂ) :
    orderedError M j t a (d • u + v) = d • orderedError M j t a u + orderedError M j t a v := by
  have hu' := ordered_rescale c a ha u hu
  have hv' := ordered_rescale c a ha v hv
  obtain ⟨_, hLinear⟩ := M.extendsBy n j t
  simp only [orderedError, rescale_packet_linear, (hLinear _ hu').2 _ hv' d,
    ordered_inject_linear p hu' hv' d, map_add, map_smul, smul_sub]
  abel

/-- The error is bounded uniformly in time and positive scale on each sector and mark sequence. -/
theorem OrderedColumns.error_bound {S : Sectors x.H} {T : Op x.H} {M : Ends z}
    (hm : OrderedColumns S T M) (j : Fin n → MarkKind) :
    ∃ B : ℝ, 0 < B ∧ ∀ t a, 0 < a → ∀ u, Ordered (cartesian c u) →
      ‖orderedError M j t a u‖ ≤ B * normSector (cartesian c u) := by
  obtain ⟨B, hB, hBound⟩ := hm.uniform n j
  refine ⟨B + 1, by linarith, ?_⟩
  intro t a ha u hu
  have hu' := ordered_rescale c a ha u hu
  have hFree : ‖x.J (x.F.free t (p.inject n (rescalePacket a u)))‖ ≤
      normSector (cartesian c (rescalePacket a u)) := by
    rw [x.J.norm_map, free_norm]
    exact inject_norm_le_normSector p hu'
  calc
    _ ≤ ‖M.C n j t (rescalePacket a u)‖ + ‖x.J (x.F.free t (p.inject n (rescalePacket a u)))‖ :=
      norm_sub_le _ _
    _ ≤ B * normSector (cartesian c (rescalePacket a u)) +
        normSector (cartesian c (rescalePacket a u)) :=
      add_le_add (hBound t _ hu') hFree
    _ = _ := by rw [ordered_rescale_norm c u ha, add_mul, one_mul]

end QG.Scalar.Scattering
