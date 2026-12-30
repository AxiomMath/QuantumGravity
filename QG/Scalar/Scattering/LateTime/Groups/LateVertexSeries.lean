import QG.Scalar.Scattering.LateTime.Groups.LateFullVertex
import QG.Scalar.Scattering.LateTime.Waves.LateSharedVertex
import QG.Scalar.Scattering.LateTime.Groups.LateFiniteVertex

/-! The entire physical band series on the pair of occupied sectors.
The spectator sum is taken inside each band, in canonical order. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

variable {c : Constants} {x : Realized c} {r s : ℕ} {P : Set (Shell r)} {Q : Set (Shell s)}
  {F : Set (Sector r)} {G : Set (Sector s)}

private theorem late_shared_at (p : Packets x) (A : CollisionData) (d : ActiveBands.Data)
    (ϑ : Cutoff) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    {m l n : ℕ} (hr : 2 ≤ m) (hs : 2 ≤ l) (hn : 0 < n) (he : m+n = r) (he' : l+n = s)
    (hard : Hard P Q) (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ v ∈ G,
      ∀ (t N : ℝ), 1 ≤ N → N^3 ≤ |t/c.hbar| →
      ∃ y, HasSum (fun j => RadialForms.lifted x
        (RadialForms.active p ϑ (some (ActiveBands.width d j)) (ActiveBands.block d A c j m l))
        n (x.F.free t (p.trial a u)) (x.F.free t (p.trial a v))) y ∧
        ‖y‖ ≤ C / (a^8 * N) := by
  subst r
  subst s
  exact late_shared_vertex p A d ϑ hA hS hrows hr hs hn hard hF hG

theorem late_vertex_series (p : Packets x) (A : CollisionData) (d : ActiveBands.Data)
    (ϑ : Cutoff) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hard : Hard P Q) (hF : SmoothPackets c F P)
    (hG : SmoothPackets c G Q) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ v ∈ G,
      ∀ (t N : ℝ), 1 ≤ N → N^3 ≤ |t/c.hbar| →
      let U := p.trial a u
      let V := p.trial a v
      let σ := if 0 < t then Complex.I else -Complex.I
      ∃ y, HasSum (fun j => ∑ n ∈ Finset.range (min r s - 1),
        RadialForms.lifted x (RadialForms.active p ϑ (some (ActiveBands.width d j))
          (ActiveBands.block d A c j (r-n) (s-n))) n (x.F.free t U) (x.F.free t V)) y ∧
        ‖y - (-σ/2) * RadialForms.lifted x
          (RadialForms.entry p (prescribedBlock A c true r s)) 0 U V‖ ≤ C / (a^8 * N) := by
  let I := F × G × {z : ℝ × ℝ // 1 ≤ z.2 ∧ z.2^3 ≤ |z.1/c.hbar|}
  let t (i : I) := i.2.2.val.1
  let N (i : I) := i.2.2.val.2
  let U (a : ℝ) (i : I) := p.trial a i.1.val
  let V (a : ℝ) (i : I) := p.trial a i.2.1.val
  let S := Finset.range (min r s - 1)
  have hS₀ : 0 ∈ S := Finset.mem_range.mpr (by omega)
  let f (a : ℝ) (i : I) (n j : ℕ) := RadialForms.lifted x
    (RadialForms.active p ϑ (some (ActiveBands.width d j))
      (ActiveBands.block d A c j (r-n) (s-n))) n (x.F.free (t i) (U a i)) (x.F.free (t i) (V a i))
  let g (a : ℝ) (i : I) :=
    let σ := if 0 < t i then Complex.I else -Complex.I
    (-σ/2) * RadialForms.lifted x (RadialForms.entry p (prescribedBlock A c true r s)) 0
      (U a i) (V a i)
  let w (a : ℝ) (i : I) := (a^8 * N i)⁻¹
  have hw (a : ℝ) (i : I) : 0 ≤ w a i :=
    inv_nonneg.mpr (mul_nonneg (by positivity) (zero_le_one.trans i.2.2.property.1))
  have h : ∀ n ∈ S, ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ i : I, ∃ y,
      HasSum (f a i n) y ∧ ‖y - (if n = 0 then g a i else 0)‖ ≤ C * w a i := by
    intro n hn
    by_cases hzero : n = 0
    · subst n
      obtain ⟨C,hC,h₀⟩ := late_hard_full_vertex p A d ϑ hA hS hrows hr hs hard hF hG
      refine ⟨C,hC,?_⟩
      filter_upwards [h₀] with a ha i
      rw [ite_eq_left rfl]
      exact ha _ i.1.property _ i.2.1.property (t i) (N i) i.2.2.property.1 i.2.2.property.2
    have hn' := Finset.mem_range.mp hn
    obtain ⟨C,hC,h₁⟩ := late_shared_at p A d ϑ hA hS hrows
      (show 2 ≤ r-n by omega) (show 2 ≤ s-n by omega) (Nat.pos_of_ne_zero hzero)
      (by omega : r-n+n = r) (by omega : s-n+n = s) hard hF hG
    refine ⟨C,hC,?_⟩
    filter_upwards [h₁] with a ha i
    simp only [ite_eq_right hzero,sub_zero]
    exact ha _ i.1.property _ i.2.1.property (t i) (N i) i.2.2.property.1 i.2.2.property.2
  obtain ⟨C,hC,hc⟩ := late_finite_vertex (ι := fun _ => I) S hS₀ f g w hw h
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with a ha u hu v hv t N hN ht
  exact ha (⟨u,hu⟩,⟨v,hv⟩,⟨(t,N),hN,ht⟩)

end QG.Scalar.Scattering
