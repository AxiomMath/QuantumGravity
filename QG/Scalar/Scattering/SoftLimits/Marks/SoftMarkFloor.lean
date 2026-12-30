import QG.Scalar.Scattering.DatedPackets.DatedShearFloor
import QG.Scalar.Fields.Operators.MomentumFlights

/-! The hard incident floor for annular packets with arbitrary spin components. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition

open private datedAnnular_scale_mem from QG.Scalar.Scattering.DatedPackets.DatedAnnularDense
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private cartesian_packet_linear from QG.Scalar.Scattering.Products.OrderedPacketLinear

private def annularMask (c : Constants) (r R : ℝ) {n : ℕ} : Sector n →ₗ[ℂ] Sector n where
  toFun u k := if ∀ i, ‖k i‖ ∈ Icc (c.hbar * r) (c.hbar * R) then u k else 0
  map_add' u v := by
    funext k
    by_cases hk : ∀ i, ‖k i‖ ∈ Icc (c.hbar * r) (c.hbar * R)
    · simp only [ite_eq_left hk, Pi.add_apply]
    · simp only [ite_eq_right hk, Pi.add_apply, add_zero]
  map_smul' a u := by
    funext k
    by_cases hk : ∀ i, ‖k i‖ ∈ Icc (c.hbar * r) (c.hbar * R)
    · simp only [ite_eq_left hk, Pi.smul_apply, RingHom.id_apply]
    · simp only [ite_eq_right hk, Pi.smul_apply, smul_zero]

private theorem annularMask_apply (c : Constants) (r R : ℝ) {n : ℕ}
    (u : Sector n) (k : Shell n) :
    annularMask c r R u k =
      if ∀ i, ‖k i‖ ∈ Icc (c.hbar * r) (c.hbar * R) then u k else 0 := rfl

private theorem annularMask_cartesian (c : Constants) (r R : ℝ) {n : ℕ} (u : Sector n) :
    cartesian c (annularMask c r R u) =
      fun k => if ∀ i, ‖k i‖ ∈ Icc r R then cartesian c u k else 0 := by
  funext k s
  simp only [cartesian, annularMask_apply, Pi.smul_apply, datedAnnular_scale_mem]
  split
  · rfl
  · simp only [Pi.zero_apply, zero_div]

private theorem annularShell_measurable (r R : ℝ) (n : ℕ) :
    MeasurableSet {k : Shell n | ∀ i, ‖k i‖ ∈ Icc r R} := by
  have hSet : {k : Shell n | ∀ i, ‖k i‖ ∈ Icc r R} =
      ⋂ i : Fin n, {k | ‖k i‖ ∈ Icc r R} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hSet]
  exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (measurable_pi_apply i).norm

private theorem annularMask_ordered {c : Constants} {r R : ℝ} {n : ℕ} {u : Sector n}
    (hu : Ordered (cartesian c u)) : Ordered (cartesian c (annularMask c r R u)) := by
  rw [annularMask_cartesian]
  refine ⟨fun s => ?_, ?_⟩
  · let V : Set (Shell n) := {k | ∀ i, ‖k i‖ ∈ Icc r R}
    have hIndicator : V.indicator (fun k => cartesian c u k s) =
        fun k => (if ∀ i, ‖k i‖ ∈ Icc r R then cartesian c u k else 0) s := by
      funext k
      simp only [V, Set.indicator_apply, Set.mem_ofPred_eq, ite_apply, Pi.zero_apply]
    rw [← hIndicator]
    exact (hu.1 s).indicator (annularShell_measurable r R n).nullMeasurableSet
  · filter_upwards [hu.2] with k hk s i
    by_cases h : ∀ j, ‖k j‖ ∈ Icc r R
    · simpa only [ite_eq_left h] using hk s i
    · simp only [ite_eq_right h]
      exact screen_zero (k i)

private theorem annularMask_norm_le {c : Constants} {r R : ℝ} {n : ℕ} {u : Sector n}
    (hu : Ordered (cartesian c u)) :
    normSector (cartesian c (annularMask c r R u)) ≤ normSector (cartesian c u) := by
  have hMask := annularMask_ordered (r := r) (R := R) hu
  simp only [normSector, sectorInner_diag_re]
  apply Real.sqrt_le_sqrt
  refine integral_mono
    (integrable_finsetSum _ fun s _ => (hMask.1 s).integrable_norm_pow (by decide))
    (integrable_finsetSum _ fun s _ => (hu.1 s).integrable_norm_pow (by decide)) fun k => ?_
  rw [annularMask_cartesian]
  by_cases hk : ∀ i, ‖k i‖ ∈ Icc r R
  · simp only [ite_eq_left hk, le_refl]
  · simp only [ite_eq_right hk, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero]
    exact Finset.sum_nonneg (fun (s : Spins n) _ => sq_nonneg ‖cartesian c u k s‖)

private theorem annularMask_product (c : Constants) (r R : ℝ) {n : ℕ}
    (g : Fin n → Amp) :
    annularMask c r R (invariant c (productLabel g)) =
      invariant c (productLabel fun i => {k : Space3 | ‖k‖ ∈ Icc r R}.indicator (g i)) := by
  funext k s
  have hScale (i : Fin n) :
      ‖k i‖ ∈ Icc (c.hbar * r) (c.hbar * R) ↔ ‖(c.hbar⁻¹ • k) i‖ ∈ Icc r R := by
    simpa only [Pi.smul_apply, smul_inv_smul₀ c.quantum.ne'] using
      datedAnnular_scale_mem c r R (c.hbar⁻¹ • k i)
  simp only [annularMask_apply, hScale, invariant, productLabel, Set.indicator_apply,
    Set.mem_ofPred_eq, ite_apply, Pi.zero_apply, Fintype.prod_ite_zero]
  by_cases h : ∀ i, ‖(c.hbar⁻¹ • k) i‖ ∈ Icc r R
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

private theorem annularMask_cartesian_ae {c : Constants} {r R : ℝ} {n : ℕ} {u : Sector n}
    (hs : ∀ᵐ k ∂volume, cartesian c u k ≠ 0 → ∀ i, ‖k i‖ ∈ Icc r R) :
    cartesian c (annularMask c r R u) =ᵐ[volume] cartesian c u := by
  rw [annularMask_cartesian]
  filter_upwards [hs] with k hk
  by_cases h : ∀ i, ‖k i‖ ∈ Icc r R
  · exact ite_eq_left h
  · rw [ite_eq_right h]
    exact (not_ne_iff.mp (mt hk h)).symm

private theorem annular_vanish {c : Constants} {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (G : Sector n → E) {B r R : ℝ}
    (hb : ∀ v, Ordered (cartesian c v) → ‖G v‖ ≤ B * normSector (cartesian c v))
    (hl : ∀ v d, Ordered (cartesian c v) → Ordered (cartesian c d) →
      ∀ a : ℂ, G (a • v + d) = a • G v + G d)
    (hp : ∀ g : Fin n → Amp, (∀ i, Amplitude (g i)) → (∀ i, inBand r R (g i)) →
      G (invariant c (productLabel g)) = 0)
    {u : Sector n} (hu : Ordered (cartesian c u))
    (hs : ∀ᵐ k ∂volume, cartesian c u k ≠ 0 → ∀ i, ‖k i‖ ∈ Icc r R) : G u = 0 := by
  let mask := annularMask (n := n) c r R
  have hMask : G (mask u) = 0 := by
    apply datedFlight_vanish (fun v => G (mask v)) (B := max B 0) _ _ _ hu
    · intro v hv
      refine (hb _ (annularMask_ordered hv)).trans ?_
      refine (mul_le_mul_of_nonneg_right (le_max_left B 0) (Real.sqrt_nonneg _)).trans ?_
      exact mul_le_mul_of_nonneg_left (annularMask_norm_le hv) (le_max_right B 0)
    · intro v d hv hd a
      rw [map_add, map_smul]
      exact hl _ _ (annularMask_ordered hv) (annularMask_ordered hd) a
    · intro g hg
      change G (annularMask c r R (invariant c (productLabel g))) = 0
      rw [annularMask_product]
      refine hp _ (fun i => amplitude_indicator (hg i)
        (measurableSet_Icc.preimage measurable_norm)) fun i => ?_
      exact ae_of_all _ fun k hk => Set.indicator_of_notMem (s := {k : Space3 | ‖k‖ ∈ Icc r R}) hk _
  have hOrdered : Ordered (cartesian c (mask u)) := annularMask_ordered hu
  have hZero : cartesian c ((-1 : ℂ) • mask u + u) =ᵐ[volume] 0 := by
    rw [cartesian_packet_linear]
    filter_upwards [annularMask_cartesian_ae hs] with k hk
    change ((-1 : ℂ) • cartesian c (mask u) k + cartesian c u k) = 0
    rw [show cartesian c (mask u) k = cartesian c u k from hk, neg_one_smul, neg_add_cancel]
  have hNorm : normSector (cartesian c ((-1 : ℂ) • mask u + u)) = 0 := by
    rw [normSector, sectorInner_congr hZero hZero]
    simp [sectorInner]
  have hBound := hb _ (ordered_packet_linear c hOrdered hu (-1))
  rw [hNorm, mul_zero, hl _ _ hOrdered hu (-1), hMask, smul_zero, zero_add] at hBound
  exact norm_eq_zero.mp (le_antisymm hBound (norm_nonneg _))

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {A : Shear c}
    {n : ℕ} {j : Fin n → MarkKind}

/-- The dated incident floor fixes each residue piece of an ordered annular packet. -/
theorem DatedFlightColumns.piece_annular_floor (D : DatedFlightColumns z S T j)
    (hT : OrderedVertex S A T) (hF : x.F = S.fock c.hbar) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {r R : ℝ}, L^(-1+ε) < r →
      ∀ {M σ : ℝ} (Y : DatedResidueMaps z j M σ) (J : Finset (Fin n))
        (u : Sector n), Ordered (cartesian c u) →
      (∀ᵐ k ∂volume, cartesian c u k ≠ 0 → ∀ i, ‖k i‖ ∈ Icc r R) → ∀ t k,
      let v := D.C k t ((Y.piece J).act u)
      datedLegFloor S (1/L) v = v := by
  filter_upwards [datedFlightProduct_floor (n := n) z hT hF hε]
    with L hfloor r R hr M σ Y J u hu hs t k
  let P := Y.piece J
  let F := datedLegFloor S (1/L) - ContinuousLinearMap.id ℂ x.H.E
  apply sub_eq_zero.mp
  refine annular_vanish (fun v => F (D.C k t (P.act v)))
    (B := ‖F‖ * |D.price k| * (2^n * σ^(2*J.card))) ?_ ?_ ?_ hu hs
  · intro a ha
    rw [mul_assoc, mul_assoc]
    refine (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (D.bound _ _ _ (P.ordered _ ha)).trans (mul_le_mul
      (le_abs_self _) (P.bound _ ha) (Real.sqrt_nonneg _) (abs_nonneg _))
  · intro a b ha hb e
    rw [D.congr k t (P.ordered _ (ordered_packet_linear c ha hb e))
      (ordered_packet_linear c (P.ordered _ ha) (P.ordered _ hb) e) (P.linear _ _ ha hb e),
      D.linear _ _ _ _ (P.ordered _ ha) (P.ordered _ hb), map_add, map_smul]
  · intro g hg hband
    let d := fun i => (if i ∈ J then datedResidueError z M (j i) else z.z (j i)) (g i)
    have hd (i) : Amplitude (d i) ∧ inBand r R (d i) :=
      datedResidue_band z (j i) M (hg i) (hband i) (i ∈ J)
    have hprod := D.congr k t (P.ordered _ (ordered_productPacket c hg))
      (ordered_productPacket c (g := d) (fun i => (hd i).1))
      ((P.product g hg).trans (ae_cartesian_invariant c _).symm)
    rw [hprod, D.product k t d (fun i => (hd i).1)]
    exact sub_eq_zero.mpr (hfloor hr j t d (fun i => (hd i).1) (fun i => (hd i).2) k)

end QG.Scalar.Scattering
