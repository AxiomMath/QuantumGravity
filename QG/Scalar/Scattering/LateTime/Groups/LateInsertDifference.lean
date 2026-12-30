import QG.Scalar.Scattering.LateTime.Groups.LateVertexSeries
import QG.Scalar.Scattering.LowerClock.LateInsertEntry
import QG.Scalar.Scattering.LateTime.Angles.LatePhysicalGraph
import QG.Scalar.Scattering.LowerClock.LowerClockDataEnds

/-! Signed derivatives of the actual inserted group, including all
angular bands and all common spectator counts. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ} {r s : ℕ}
    {P : Set (Shell r)} {Q : Set (Shell s)} {F : Set (Sector r)} {G : Set (Sector s)}

/-- The lower-clock derivative at any signed date on the physical hard
trials. Its main term is the signed half generator on the given graph. -/
theorem late_insert_derivative (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (core : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hard : Hard P Q) (hF : SmoothPackets c F P)
    (hG : SmoothPackets c G Q) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ v ∈ G,
      let U := p.trial a u
      let V := p.trial a v
      ∃ y, Graph x.K.operator U y ∧ ∀ (t N : ℝ), 1 ≤ N → N^3 ≤ |t/c.hbar| →
        let σ := if 0 < t then Complex.I else -Complex.I
        let X := fun q => L.insert.run q (x.F.free t U)
        HasDerivAt X (deriv X 0) 0 ∧
          ‖⟪x.F.free t V,deriv X 0⟫_ℂ - (-σ/2) * ⟪V,y⟫_ℂ‖ ≤ C / (a^8 * N) := by
  obtain ⟨C,hC,h⟩ := late_vertex_series p A d ϑ core.ratio_eq core.mark_radius hp.rows
    hr hs hard hF hG
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,h,late_insert_entry L hr hs hard] with a ha he hL
  intro u hu v hv U V
  obtain ⟨hu',huo,_⟩ := hF.1 u hu
  obtain ⟨hv',hvo,_⟩ := hG.1 v hv
  obtain ⟨y,hy,hg⟩ := late_physical_graph g hr hs hard hu' hv' (a := a) ha
  refine ⟨y,hy,?_⟩
  intro t N hN ht σ X
  obtain ⟨w,_,hw,_,hsum,_⟩ := hL u v hu' hv' huo hvo t
  obtain ⟨z,hz,hbound⟩ := he u hu v hv t N hN ht
  have hder : deriv X 0 = w := hw.deriv
  rw [hder]
  rw [← hsum.unique hz,← hg] at hbound
  exact ⟨hw,hbound⟩

/-- A common polynomial date floor for the two independent signs.
The error order k can be higher than the sum of the arities. -/
theorem late_insert_difference (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (core : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hard : Hard P Q) (hF : SmoothPackets c F P)
    (hG : SmoothPackets c G Q) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ v ∈ G,
      let U := p.trial a u
      let V := p.trial a v
      let e (t : ℝ) := ⟪x.F.free t V,deriv (fun q => L.insert.run q (x.F.free t U)) 0⟫_ℂ
      ∃ y, Graph x.K.operator U y ∧ ∀ H : ℝ, 3*((k : ℝ)+8)+1 ≤ H →
        ∀ t : Dates, a^(-H) ≤ t.length →
          ‖e t.incoming - e t.outgoing - Complex.I * ⟪V,y⟫_ℂ‖ ≤ C * a^k := by
  obtain ⟨C,hC,h⟩ := late_insert_derivative L hp core g hr hs hard hF hG
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h,late_date_power c k 8] with a ha hdate
  intro u hu v hv U V e
  obtain ⟨y,hy,he⟩ := ha u hu v hv
  refine ⟨y,hy,?_⟩
  intro H hH t ht
  obtain ⟨N,hN,hi,ho,hpow⟩ := hdate H (by simpa using hH) t ht
  have h₁ := (he t.incoming N hN hi).2
  have h₂ := (he t.outgoing N hN ho).2
  simp only [ite_eq_right (not_lt_of_gt t.order.1),neg_neg,hpow] at h₁
  simp only [ite_eq_left t.order.2,hpow] at h₂
  have heq (x y w : ℂ) : x - y - Complex.I*w =
      (x - Complex.I/2*w) - (y - -Complex.I/2*w) := by ring
  rw [heq]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end QG.Scalar.Scattering
