import QG.Scalar.Scattering.DatedPackets.DatedIncidentFloor
import QG.Scalar.Scattering.DatedPackets.DatedAnnularDense
import QG.Scalar.Scattering.DatedPackets.DatedResidueCancel

/-! Exclude the small ball for the physical incident slots on a general
annular packet. The residue slot is selected before the shear. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {A : Shear c}
    {n : ℕ} {j : Fin n → MarkKind}

/-- Extend a linear vanishing test from pure annular products to the ordered packet. -/
theorem datedAnnular_vanish {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : Sector n → E) {r R K : ℝ} (tensor : Bool)
    (hb : ∀ v, Ordered (cartesian c v) → ‖G v‖ ≤ K * normSector (cartesian c v))
    (hl : ∀ v d, Ordered (cartesian c v) → Ordered (cartesian c d) →
      ∀ a : ℂ, G (a • v + d) = a • G v + G d)
    (hp : ∀ g : Fin n → Amp, (∀ i, Amplitude (g i)) → (∀ i, inBand r R (g i)) →
      (∀ i, if tensor then TensorOnly (g i) else ScalarOnly (g i)) →
      G (invariant c (productLabel g)) = 0)
    {u : Sector n} (hu : Ordered (cartesian c u))
    (hs : ∀ᵐ k ∂volume, cartesian c u k ≠ 0 → ∀ i, ‖k i‖ ∈ Icc r R)
    (ht : ∀ᵐ k ∂volume, ∀ s, cartesian c u k s ≠ 0 →
      ∀ i, if tensor then s i ≠ sc else s i = sc) :
    G u = 0 := by
  obtain ⟨v,hv,hSum⟩ := datedAnnular_dense tensor hu hs ht
  have hzero : Ordered (cartesian c (0 : Sector n)) ∧ G 0 = 0 := by
    have h := ordered_packet_zero c n
    have he := hl _ _ h h 1
    simp only [one_smul,add_zero] at he
    exact ⟨h,(add_eq_left.mp he.symm)⟩
  have hadd {a b : Sector n} (ha : Ordered (cartesian c a) ∧ G a = 0)
      (hb : Ordered (cartesian c b) ∧ G b = 0) (z : ℂ) :
      Ordered (cartesian c (z • a + b)) ∧ G (z • a + b) = 0 := by
    exact ⟨ordered_packet_linear c ha.1 hb.1 z,by rw [hl _ _ ha.1 hb.1,ha.2,hb.2,smul_zero,add_zero]⟩
  have good (l : ℕ) : Ordered (cartesian c (v l)) ∧ G (v l) = 0 := by
    have hl := hv l
    generalize v l = a at hl ⊢
    induction hl using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨g,hg,hband,htensor,rfl⟩ := ha
      exact ⟨ordered_productPacket c hg,hp g hg hband htensor⟩
    | zero => exact hzero
    | add _ _ _ _ ha hb => simpa only [one_smul] using hadd ha hb 1
    | smul z _ _ ha => simpa only [add_zero] using hadd ha hzero z
  suffices h : Summable (fun _ : ℕ => ‖G u‖) by
    exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero)
  refine (hSum.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro l
  obtain ⟨ho,h₀⟩ := good l
  have hsub : u - v l = (-1 : ℂ) • v l + u := by rw [neg_one_smul,add_comm,sub_eq_add_neg]
  rw [hsub]
  have h := hb _ (ordered_packet_linear c ho hu (-1))
  rw [hl _ _ ho hu,h₀,smul_zero,zero_add] at h
  exact h

theorem DatedFlightColumns.piece_floor (D : DatedFlightColumns z S T j)
    (hT : OrderedVertex S A T) (hF : x.F = S.fock c.hbar) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {r R : ℝ}, L^(-1+ε) < r →
      ∀ {M σ : ℝ} (Y : DatedResidueMaps z j M σ) (J : Finset (Fin n))
        (tensor : Bool) (u : Sector n), Ordered (cartesian c u) →
      (∀ᵐ k ∂volume, cartesian c u k ≠ 0 → ∀ i, ‖k i‖ ∈ Icc r R) →
      (∀ᵐ k ∂volume, ∀ s, cartesian c u k s ≠ 0 →
        ∀ i, if tensor then s i ≠ sc else s i = sc) → ∀ t k,
      let v := D.C k t ((Y.piece J).act u)
      datedLegFloor S (1/L) v = v := by
  filter_upwards [datedFlightProduct_floor (n := n) z hT hF hε]
    with L hfloor r R hr M σ Y J tensor u hu hs ht t k
  let P := Y.piece J
  let F := datedLegFloor S (1/L) - ContinuousLinearMap.id ℂ x.H.E
  apply sub_eq_zero.mp
  refine datedAnnular_vanish (fun v => F (D.C k t (P.act v)))
    (K := ‖F‖ * |D.price k| * (2^n * σ^(2*J.card))) tensor ?_ ?_ ?_ hu hs ht
  · intro a ha
    rw [mul_assoc,mul_assoc]
    refine (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (D.bound _ _ _ (P.ordered _ ha)).trans (mul_le_mul
      (le_abs_self _) (P.bound _ ha) (Real.sqrt_nonneg _) (abs_nonneg _))
  · intro a b ha hb e
    rw [D.congr k t (P.ordered _ (ordered_packet_linear c ha hb e))
      (ordered_packet_linear c (P.ordered _ ha) (P.ordered _ hb) e) (P.linear _ _ ha hb e),
      D.linear _ _ _ _ (P.ordered _ ha) (P.ordered _ hb),map_add,map_smul]
  · intro g hg hband _
    let d := fun i => (if i ∈ J then datedResidueError z M (j i) else z.z (j i)) (g i)
    have hd (i) : Amplitude (d i) ∧ inBand r R (d i) :=
      datedResidue_band z (j i) M (hg i) (hband i) (i ∈ J)
    have hprod := D.congr k t (P.ordered _ (ordered_productPacket c hg))
      (ordered_productPacket c (g := d) (fun i => (hd i).1))
      ((P.product g hg).trans (ae_cartesian_invariant c _).symm)
    rw [hprod,D.product k t d (fun i => (hd i).1)]
    exact sub_eq_zero.mpr (hfloor hr j t d (fun i => (hd i).1) (fun i => (hd i).2) k)

end QG.Scalar.Scattering
