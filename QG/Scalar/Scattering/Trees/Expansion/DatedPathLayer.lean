import QG.Scalar.Scattering.Trees.Expansion.DatedPathSum

/-! Truncate by actual weight, counting a residue difference as two.
A fixed coefficient has no dependence on the final truncation degree. -/

noncomputable section

open Filter MeasureTheory Finset
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {M : Ends z}
    {n : ℕ} {j : Fin n → MarkKind}
variable {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H} {σ : Shear c} {A : CollisionData}

variable {L r : ℝ}

namespace DatedPath

def layer (n k : ℕ) := (paths n (max n k)).filter fun e => e.weight = k

theorem mem_layer {k : ℕ} (e : DatedPath n) :
    e ∈ layer n k ↔ e.shear ≤ n ∧ e.weight = k := by
  rw [layer, mem_filter, mem (le_max_left _ _)]
  unfold weight
  omega

theorem layer_zero (n : ℕ) : layer n 0 = {base n} := by
  ext e
  rw [mem_layer, weight_zero, mem_singleton]
  exact and_iff_right_of_imp fun h => by rw [h]; exact Nat.zero_le _

private theorem layer_eq {k d : ℕ} (hd : n ≤ d) (hk : k ≤ d) :
    layer n k = (paths n d).filter fun e => e.weight = k := by
  ext e
  rw [mem_layer, mem_filter, mem hd]
  unfold weight
  omega

private theorem tail {E : Type} [AddCommGroup E] (F : DatedPath n → E)
    {d : ℕ} (hd : n ≤ d) :
    (∑ e ∈ paths n d, F e) - (∑ k ∈ range (d+1), ∑ e ∈ layer n k, F e) =
      ∑ e ∈ paths n d with ¬e.weight ≤ d, F e := by
  let R := (paths n d).filter fun e => e.weight ≤ d
  have hr : ∀ e ∈ R, e.weight ∈ range (d+1) :=
    fun _ he => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp he).2)
  have hsum : (∑ k ∈ range (d+1), ∑ e ∈ layer n k, F e) = ∑ e ∈ R, F e := by
    rw [← sum_fiberwise_of_maps_to hr F]
    refine sum_congr rfl fun k hk => ?_
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    apply sum_congr _ fun _ _ => rfl
    ext e
    rw [layer_eq hd hk', mem_filter, mem_filter, show e ∈ R ↔ _ from mem_filter]
    exact ⟨fun ⟨he,h⟩ => ⟨⟨he,h.trans_le hk'⟩,h⟩,fun ⟨⟨he,_⟩,h⟩ => ⟨he,h⟩⟩
  rw [hsum, sub_eq_iff_eq_add, add_comm]
  exact (sum_filter_add_sum_filter_not _ (fun e => e.weight ≤ d) F).symm

private theorem bound_sum {E : Type} [NormedAddCommGroup E]
    {d k : ℕ} {C : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hC : 0 ≤ C)
    (F : DatedPath n → E) (hF : ∀ e ∈ paths n d, ‖F e‖ ≤ r^e.weight * C)
    {I : Finset (DatedPath n)} (hI : I ⊆ paths n d) (hk : ∀ e ∈ I, k ≤ e.weight) :
    ‖∑ e ∈ I, F e‖ ≤ r^k * ((paths n d).card * C) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ I, r^k * C :=
      sum_le_sum fun e he => (hF e (hI he)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr' (hk e he)) hC)
    _ = r^k * (I.card * C) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by gcongr

end DatedPath

namespace DatedFlightColumns

def coefficient (D : DatedFlightColumns z S T j) (Γ : Fin 2 → Spectrum x.H)
    (P : DatedResidueMaps z j L r) (t : ℝ) (u : Sector n) (k : ℕ) : x.H.E :=
  ∑ e ∈ DatedPath.layer n k, e.column D Γ P t u

theorem coefficient_zero (D : DatedFlightColumns z S T j) (Γ : Fin 2 → Spectrum x.H)
    (P : DatedResidueMaps z j L r) (hF : x.F = S.fock c.hbar)
    (t : ℝ) {u : Sector n} (hu : Ordered (cartesian c u)) :
    D.coefficient Γ P t u 0 = p.inject n u := by
  rw [coefficient, DatedPath.layer_zero, sum_singleton, DatedPath.base_column D Γ P hF t hu]

theorem truncate (D : DatedFlightColumns z S T j) (hT : OrderedVertex S σ T)
    (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (h : DatedRotation x S Z Γ)
    {d : ℕ} (hd : n ≤ d) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ (P : DatedResidueMaps z j L (L ^ (-1+ε))),
      ∀ t u, Ordered (cartesian c u) →
      (∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ i, ‖q i‖ ≤ 1/L) →
        (∀ k ≤ d, ‖D.coefficient Γ P t u k‖ ≤
          (L ^ (-1+ε))^k * (K * normSector (cartesian c u))) ∧
        ‖D.comoving Γ d t u - ∑ k ∈ range (d+1), D.coefficient Γ P t u k‖ ≤
          (L ^ (-1+ε))^(d+1) * (K * normSector (cartesian c u)) := by
  obtain ⟨K,hK,hb⟩ := D.path_price hT B hF h hd hε
  refine ⟨(DatedPath.paths n d).card * K, by positivity, ?_⟩
  filter_upwards [D.decompose hT B hF h d, hb, eventually_ge_atTop (1 : ℝ)]
    with L he hbound hL P t u hu hs
  have hr := Real.rpow_nonneg (zero_le_one.trans hL) (-1+ε)
  have hr' : L ^ (-1+ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  let F (e : DatedPath n) := e.column D Γ P t u
  have hPrice (e) (hmem : e ∈ DatedPath.paths n d) := (hbound P e hmem t u hu hs).2.2
  have hn := mul_nonneg hK (show 0 ≤ normSector (cartesian c u) from Real.sqrt_nonneg _)
  simp only [mul_assoc ((DatedPath.paths n d).card : ℝ), coefficient]
  constructor
  · intro k hk
    rw [DatedPath.layer_eq hd hk]
    exact DatedPath.bound_sum hr hr' hn F hPrice (filter_subset _ _)
      (fun e hmem => (mem_filter.mp hmem).2.ge)
  · rw [he P t u hu hs, DatedPath.tail _ hd]
    exact DatedPath.bound_sum hr hr' hn F hPrice (filter_subset _ _)
      (fun e hmem => Nat.lt_of_not_ge (mem_filter.mp hmem).2)

end DatedFlightColumns
end QG.Scalar.Scattering
