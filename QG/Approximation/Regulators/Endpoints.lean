import QG.Approximation.Regulators.Advance

/-! Freeze every completed block. Arity induction yields one series, one schedule and all the previously attained estimates, including the intermediate degrees and every chosen derivative floor. -/

noncomputable section
open Filter Finset
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {c : Constants} {P : WeightedAxes} {C : Chart c} {r : Permanent c}
    {t : BlockTests} {i : ℕ}

structure Endpoint (r : Permanent c) (P : WeightedAxes) (C : Chart c) (i : ℕ) where
  J : ℕ
  series : Series
  even : Even J
  floor : 4 ≤ J
  through : Through J series
  active : Active r P C series i J

namespace Endpoint

def start (r : Permanent c) (P : WeightedAxes) (C : Chart c) : Endpoint r P C 0 :=
  ⟨4,startSeries,by decide,le_rfl,fun _ _ => rfl,fun A ha => (A.pos.not_ge ha).elim⟩

structure Follows (t : BlockTests) (m : ℕ) (x : Endpoint r P C i)
    (y : Endpoint r P C (i+1)) : Prop where
  grows : x.J < y.J
  agrees : AgreesThrough x.J y.series.coeff x.series.coeff
  price : (∑ d ∈ Ioc x.J y.J, blockPrice (y.series.coeff d)) < allowance i
  floor : ∀ d ∈ Ioc x.J y.J, permitted m (y.series.coeff d)
  attained : Reached r P C t y.series i x.J y.J

theorem next (hi : Interpolates P c) (h : CanCompare r P C t) (m : ℕ)
    (x : Endpoint r P C i) : ∃ y, Follows t m x y := by
  obtain ⟨D,he,hd,γ,hb,ha,hp,hf,hr⟩ := advance hi h x.active x.even x.floor x.through m
  exact ⟨⟨D,γ,he,x.floor.trans hd.le,hb,hr.active he hd⟩,hd,ha,hp,hf,hr⟩

theorem chain (hi : Interpolates P c) (h : CanCompare r P C t) (m : ℕ → ℕ) :
    ∃ x : ∀ i, Endpoint r P C i, x 0 = start r P C ∧ ∀ i, Follows t (m i) (x i) (x (i+1)) := by
  choose f hf using fun (i : ℕ) (x : Endpoint r P C i) => next hi h (m i) x
  let x : ∀ i, Endpoint r P C i := Nat.rec (motive := Endpoint r P C) (start r P C) f
  exact ⟨x,rfl,fun i => hf i (x i)⟩

end Endpoint

structure Built (r : Permanent c) (P : WeightedAxes) (C : Chart c) (t : BlockTests)
    (m : ℕ → ℕ) (q : Degrees) (β : Series) : Prop where
  start : q.J 0 = 4
  threshold : β.threshold = q.threshold
  price : (∑' j, blockPrice (β.coeff j)) ≤ 1/2
  floor : ∀ i d, d ∈ q.block i → permitted (m i) (β.coeff d)
  reached : ∀ i, Reached r P C t β i (q.J i) (q.J (i+1))

theorem Degrees.block_eq (q : Degrees) (i : ℕ) : q.block i = Ioc (q.J i) (q.J (i+1)) := by
  ext d
  rw [q.mem_block,mem_Ioc]

theorem construct_series (hi : Interpolates P c) (h : CanCompare r P C t) (m : ℕ → ℕ) :
    ∃ q β, Built r P C t m q β := by
  obtain ⟨x,hx,hf⟩ := Endpoint.chain hi h m
  let q : Degrees := ⟨fun i => (x i).J,(x 0).floor,fun i => (x i).even,
    strictMono_nat_of_lt_succ (fun i => (hf i).grows)⟩
  let ar : ArityInduction q := {
    blocks := fun i => (x i).series.coeff
    start := fun j _ => by rw [hx]; rfl
    freeze := fun i => (hf i).agrees
    price := fun i => by rw [q.block_eq]; exact (hf i).price.le }
  let β := ar.series startSeries.wall startSeries.confine
  have he (i : ℕ) : AgreesThrough (q.J (i+1)) β.coeff (x (i+1)).series.coeff := ar.agree (i+1)
  refine ⟨q,β,?_,rfl,ar.price_bound.2,?_,fun i =>
    (hf i).attained.freeze (he i) (hf i).grows.le⟩
  · change (x 0).J = 4
    rw [hx]; rfl
  intro i d hd
  rw [q.block_eq] at hd
  rw [he i d (mem_Ioc.mp hd).2]
  exact (hf i).floor d hd

end QG.Approximation
