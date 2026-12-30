import QG.Scalar.Scattering.Products.LateWickApprox
import QG.Scalar.Scattering.Products.LateDatedCut
import QG.Scalar.Scattering.LateTime.Angles.LateCutLow
import QG.Scalar.Scattering.LateTime.Groups.LateGroupFloor
import QG.Scalar.Scattering.Products.MarkCutBound

/-! The physical ordered product at a late date. Both protected energy
tests are discharged at this date. Each surviving leg has a floor on
the input to the finite chronological polynomial. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical

variable {c : Constants} {x : Realized c} {p : Packets x}
    {S : Sectors x.H} {T : Op x.H} {f : Factors x} {w : Field x}
    {z : Residues p f w} {M : Ends z} {A : CollisionData}
    {Z Q : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}

/-- Each factor carries its own group momentum. -/
def lateWickInput (x : Realized c) (S : Sectors x.H) (B : WhiteBasis)
    {n : ℕ} (j : Fin n → MarkKind) (g : Fin n → Amp) (t : ℝ) : x.H.E :=
  fieldNormalized (x := x) S 2 (fun i => cutMark (lateShear c) S B (j i) (g i)) t

/-- The joined Wick terms, inverse residue approximation and Taylor
remainder are paid before comparing any two dates. -/
theorem OrderedColumns.late_wick_dated (hm : OrderedColumns S T M)
    (hT : OrderedVertex S (lateShear c) T) (B : WhiteBasis)
    (hx : x.θ.boundary = (lateShear c).boundary S B) (h : DatedRotation x S Z Γ)
    (R : RadialProduct.Data p A f) (ha : Assigned x f) (hreg : f.regular = Z.trans Q)
    (n k : ℕ) {E : ℝ} (hE : 0 < E)
    (hfix : ∀ U ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q],
      ∀ v, boundedEnergy x E v → finiteCount x (2*n+k) v → U v = v)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {δ b D ε e t : ℝ},
      δ ∈ Ioc (0 : ℝ) 1 → b ∈ Ioc (0 : ℝ) 1 →
      (n : ℝ)*(2*(c.hbar*b)) ≤ c.hbar*(1/L) →
      0 ≤ D → ε ∈ Ioc (0 : ℝ) 1 → 1 ≤ |t| * ε^24 → e ∈ Icc (0 : ℝ) 1 →
      ∀ (j : Fin n → MarkKind) (a g : Fin n → Amp),
      (∀ i, Amplitude (a i)) → (∀ i, normAmp (a i) ≤ K) →
      (∀ i, LateLeg (g i) δ D) → (∀ i, normAmp (g i) ≤ K) →
      (∀ i q, g i q ≠ 0 → ‖q‖ ∈ Icc δ (b^2/32)) →
      (∀ i, normAmp (a i - z.z (j i) (g i)) ≤ e) →
      let v := lateWickInput x S B j g t
      v ∈ orderedLow S (2*n) ∧ boundedEnergy x (c.hbar*(1/L)) v ∧
      datedLegFloor S (δ^2/32) v = v ∧
      ‖datedEnergyColumn M (some j) t (invariant c (productLabel a)) -
        datedLower R.low t (x.F.free (-t) (datedColourSum c Γ k v))‖ ≤
          C*(e+D*ε/δ^15+(L ^ (-1/2 : ℝ))^(k+1)) := by
  have hF : x.F = S.fock c.hbar := congrArg BoundaryData.fock hx
  obtain ⟨P,hP,hWick⟩ := hm.late_wick_approx hT B hx n K hK
  obtain ⟨B₀,hB₀,hBound⟩ := late_group_bound (x := x) S 2 n
    (K := 17/16*K) (by positivity)
  let N : ℝ := ((2*n : ℕ) + 1 : ℝ)*((k : ℝ)+2)
  have hN : 0 ≤ N := by unfold N; positivity
  let C := P+N*B₀
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [h.late_cut hF M R ha hreg (2*n) k hE hfix,
    eventually_gt_atTop (0 : ℝ)] with L hcut hL
  intro δ b D ε e t hδ hb hscale hD hε ht he j a g ha' hK' hg hNg hsupport hdiff v
  let u := fun i => cutMark (lateShear c) S B (j i) (g i)
  have hlow (i) := late_cut_low p hT B hF hδ hb (j i) (hg i).valid (hsupport i)
  obtain ⟨hc,hen,hfloor⟩ := late_group_floor p S hF 2 u
    (fun i => (hlow i).2) (fun i => (hlow i).1) t
  have hv : boundedEnergy x (c.hbar*(1/L)) v := boundedEnergy_mono hscale hen
  have hsize : ‖v‖ ≤ B₀ := (hBound u (fun i =>
    (cutMark_norm p S B hF (j i) (hg i).valid).trans
      (mul_le_mul_of_nonneg_left (hNg i) (by norm_num))) t).1
  refine ⟨hc,hv,hfloor,(hcut v hc hv j t _).trans ?_⟩
  rw [mul_add C]
  have hε' := hε.1
  have hδ' := hδ.1
  have he' := he.1
  refine add_le_add ((hWick hδ hD hε ht he j a g ha' hK' hg hdiff).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hN hB₀)) (by positivity))) ?_
  change N * (_ * ‖v‖) ≤ C * _
  rw [mul_comm _ ‖v‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hsize hN).trans (le_add_of_nonneg_left hP)) (by positivity)

end QG.Scalar.Scattering
