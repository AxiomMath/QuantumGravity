import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPortLayout
import QG.Canonical.BlackHoles.PartnerCode

/-! The full unordered frequency profile determines all of the paired
base digits even on distinct physical meshes within the same dyad. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.PartnerPorts
open scoped Classical

namespace QG.Scalar.Microscopic

open private PortRole roleBand digitBand roleLine portRoles lineList_roles digitRoles
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerPortLayout

private theorem code_eq_of_digits_eq {b k n m : ℕ} (hb : 0 < b)
    (hn : n < b^k) (hm : m < b^k)
    (h : ∀ i : Fin k, (n / b^i.val) % b = (m / b^i.val) % b) : n = m := by
  induction k generalizing n m with
  | zero => simp only [pow_zero] at hn hm; omega
  | succ k ih =>
    have hdiv (z : ℕ) (hz : z < b^(k+1)) : z / b < b^k := by
      apply (Nat.div_lt_iff_lt_mul hb).mpr
      simpa only [pow_succ] using hz
    have hq := ih (hdiv n hn) (hdiv m hm) (fun i => by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
      exact h i.succ)
    have hr : n % b = m % b := by simpa only [Fin.val_zero, pow_zero, Nat.div_one] using h 0
    calc
      n = n % b + b * (n / b) := (Nat.mod_add_div n b).symm
      _ = m % b + b * (m / b) := by rw [hr,hq]
      _ = m := Nat.mod_add_div m b

section CommonBands

variable {s t : IdleLaw.Setting} {d : Mesh s} {d' : Mesh t}
variable (g : PartnerPortIntegers s) (g' : PartnerPortIntegers t)
variable {pairs code code' : ℕ} (hp : 0 < pairs)
variable (hc : code < codeBase s ^ pairs) (hc' : code' < codeBase t ^ pairs)

private theorem first_mem_lineList (a : PartnerFrame.Signs) (j : Fin pairs) :
    (partnerPortLayout g hp hc).first j ∈ (partnerPortLayout g hp hc).lineList a := by
  rw [lineList_roles]
  apply List.mem_map.mpr
  refine ⟨.inr (j,true),?_,rfl⟩
  rw [portRoles]
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange _,by simp⟩

private theorem profile_match_role {n : ℕ} {ω : Fin n → ℝ}
    {a a' : PartnerFrame.Signs} (h : PartnerCode.Profile d ((partnerPortLayout g hp hc).lineList a) ω)
    (h' : PartnerCode.Profile d' ((partnerPortLayout g' hp hc').lineList a') ω)
    (j : Fin pairs) :
    ∃ q : PortRole pairs, ∃ z : ℝ,
      z ∈ portBand d ((partnerPortLayout g hp hc).first j) ∧
      z ∈ portBand d' (roleLine g' hp hc' q) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨e',he'⟩ := h'
  obtain ⟨i,hi⟩ := List.get_of_mem (first_mem_lineList g hp hc a j)
  let k := e'.symm (e i)
  have hk := he' k
  let l := ((partnerPortLayout g' hp hc').lineList a').get k
  have hk' : l ∈ ((partnerPortLayout g' hp hc').lineList a') := List.get_mem _ _
  rw [lineList_roles] at hk'
  obtain ⟨q,_,hq⟩ := List.mem_map.mp hk'
  refine ⟨q,ω (e i),hi ▸ he i,?_⟩
  change ω (e' k) ∈ portBand d' l at hk
  simpa only [k, Equiv.apply_symm_apply, ← hq] using hk

/-- Separation of the literal profiles using common physical role
intervals and exact digit subintervals. Each subinterval is allowed
to contain rounded port bands from different setting meshes. -/
theorem partnerProfiles_disjoint_of_role_bands (hbase : codeBase s = codeBase t)
    (hcode : code ≠ code') (R : PortRole pairs → Set ℝ) (V : Fin pairs → ℕ → Set ℝ)
    (hR : Pairwise fun a b => Disjoint (R a) (R b))
    (hV : ∀ j, Pairwise fun m n => Disjoint (V j m) (V j n))
    (hb : ∀ a, portBand d (roleLine g hp hc a) ⊆ R a)
    (hb' : ∀ a, portBand d' (roleLine g' hp hc' a) ⊆ R a)
    (hd : ∀ j, portBand d ((partnerPortLayout g hp hc).first j) ⊆
      V j ((code / codeBase s ^ j.val) % codeBase s))
    (hd' : ∀ j, portBand d' ((partnerPortLayout g' hp hc').first j) ⊆
      V j ((code' / codeBase t ^ j.val) % codeBase t))
    (n : ℕ) :
    Disjoint {ω : Fin n → ℝ | ∃ a, PartnerCode.Profile d ((partnerPortLayout g hp hc).lineList a) ω}
      {ω : Fin n → ℝ | ∃ a, PartnerCode.Profile d' ((partnerPortLayout g' hp hc').lineList a) ω} := by
  apply Set.disjoint_left.mpr
  rintro ω ⟨a,ha⟩ ⟨a',ha'⟩
  apply hcode
  apply code_eq_of_digits_eq (show 0 < codeBase s from zero_lt_two.trans_le g.base) hc
    (hbase.symm ▸ hc')
  intro j
  obtain ⟨q,z,hz,hz'⟩ := profile_match_role g g' hp hc hc' ha ha' j
  have he : q = .inr (j,true) := by
    by_contra hne
    exact Set.disjoint_left.mp (hR hne) (hb' q hz') (hb (.inr (j,true)) hz)
  subst q
  rw [← hbase] at hd'
  by_contra hne
  exact Set.disjoint_left.mp (hV j hne) (hd j hz) (hd' j hz')

end CommonBands

end QG.Scalar.Microscopic
