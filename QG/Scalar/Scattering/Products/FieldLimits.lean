import QG.Scalar.Scattering.Products.FieldWeak
import QG.Scalar.Scattering.Products.FieldOverlap
import QG.Scalar.Scattering.Products.FieldRemainder
import QG.Scalar.Scattering.Products.OrderedPairUniform

/-! Reduction of the physical field limits to products with marks on
both sides. The opposite dates have independent rates of divergence. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
  {w : Field x} {z : Residues p f w} {M : Ends z}
  {S : Sectors x.H} {T : Op x.H} {n r s : ℕ}

/-- Pointwise tests on independent annular products. The first limit is
weak, the second only pairs two residuals from opposite ends. -/
structure AnnularFieldLimits (M : Ends z) : Prop where
  weak : ∀ n (j : Fin n → MarkKind) (out : Bool) (g : Fin n → Amp), (∀ a, Annular (g a)) →
    ∀ v, Tendsto (fun t => ⟪v, fieldError M (some j) out t (invariant c (productLabel g))⟫_ℂ)
      (times out) (𝓝 0)
  pair : ∀ r s (i : Fin r → MarkKind) (j : Fin s → MarkKind) (g : Fin r → Amp)
    (k : Fin s → Amp), (∀ a, Annular (g a)) → (∀ a, Annular (k a)) →
    ∀ A : Four → ℂ, IsBoundedBorel A →
      Tendsto (fun t : ℝ × ℝ => ⟪fieldError M (some j) true t.2 (invariant c (productLabel k)),
        x.F.charge.bounded A (fieldError M (some i) false t.1 (invariant c (productLabel g)))⟫_ℂ)
        (atBot ×ˢ atTop) (𝓝 0)

private theorem weak_product (hw : CompleteWaves p f) (h : AnnularFieldLimits M)
    (j : EndKind n) (out : Bool) {g : Fin n → Amp} (hg : ∀ a, Annular (g a)) (v : x.H.E) :
    Tendsto (fun t => ⟪v, fieldError M j out t (invariant c (productLabel g))⟫_ℂ)
      (times out) (𝓝 0) := by
  cases j with
  | some j => exact h.weak n j out g hg v
  | none =>
    simpa only [inner_zero_right] using (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ)
      (fieldError_none M hw out (invariant c (productLabel g)))

private theorem error_product_bound (hm : OrderedColumns S T M)
    (j : EndKind n) (out : Bool) {g : Fin n → Amp} (hg : ∀ a, Annular (g a)) :
    ∃ B, ∀ t, ‖fieldError M j out t (invariant c (productLabel g))‖ ≤ B := by
  obtain ⟨C,_,hC⟩ := hm.fieldError_bound j
  exact ⟨_,fun t => hC out t _ (ordered_productPacket c fun a => (hg a).1)⟩

private theorem overlap_product (hm : OrderedColumns S T M)
    (hw : CompleteWaves p f) (h : AnnularFieldLimits M)
    (i : EndKind r) (j : EndKind s) {A : Four → ℂ} (hA : IsBoundedBorel A)
    (g : Fin r → Amp) (k : Fin s → Amp) (hg : ∀ a, Annular (g a)) (hk : ∀ a, Annular (k a)) :
    Tendsto (fun t => fieldOverlap M i j (x.F.charge.bounded A) t
      (invariant c (productLabel g)) (invariant c (productLabel k))) (atBot ×ˢ atTop) (𝓝 0) := by
  let u := invariant c (productLabel g)
  let v := invariant c (productLabel k)
  refine field_remainder (x.F.charge.bounded A)
    (fun t => datedEnergyColumn M i t u) (fun t => datedEnergyColumn M j t v)
    (fieldReference p false u) (fieldReference p true v)
    (weak_product hw h i false hg) (weak_product hw h j true hk) ?_
  have hr := field_remainder_strong (x.F.charge.bounded A)
    (fun t => fieldError M i false t u) (fun t => fieldError M j true t v)
    (error_product_bound hm i false hg) (error_product_bound hm j true hk)
  cases i with
  | none => exact hr (.inl (fieldError_none M hw false u))
  | some i =>
    cases j with
    | none => exact hr (.inr (fieldError_none M hw true v))
    | some j => exact h.pair r s i j g k hg hk A hA

/-- Works for the adjusted fit and the independent original-mark fit. -/
theorem OrderedColumns.field_waves (hm : OrderedColumns S T M)
    {D : CollisionData} {full : Bool} (hD : GeneratorLaw p D full)
    (hw : CompleteWaves p f) (h : AnnularFieldLimits M) : FieldWaves M := by
  refine ⟨hm.field_weak hw h.weak, ?_⟩
  intro r s i j U V hU hV A hA ε hε
  let B := x.F.charge.bounded A
  have he := ordered_pair_uniform (atBot ×ˢ atTop) (fieldOverlap M i j B)
    (fun t v _ _ hu hu' => fieldOverlap_left M i j B t v hu hu')
    (fun t u _ _ hv hv' => fieldOverlap_right M i j B t u hv hv')
    (hm.overlap_bound i j B) (overlap_product hm hw h i j hA) hU hV ε hε
  obtain ⟨_,ha,_,hb,hpair⟩ := eventually_prod_iff.mp he
  obtain ⟨a,ha⟩ := eventually_atBot.mp ha
  obtain ⟨b,hb⟩ := eventually_atTop.mp hb
  refine ⟨max (-a) b, ?_⟩
  intro t ht t' ht' u hu v hv
  have hs : t ≤ a := by linarith [le_max_left (-a) b]
  have hl : b ≤ t' := (le_max_right (-a) b).trans ht'
  rw [field_pairing x hA, ← field_pairing_limit hD hA]
  exact hpair (ha t hs) (hb t' hl) u hu v hv

end QG.Scalar.Scattering
