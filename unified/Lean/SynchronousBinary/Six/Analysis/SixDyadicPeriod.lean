import SynchronousBinary.Six.Analysis.SixOrderReduction
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! Separate all sites by their residues in Z[γ].  Use cofinally many periods
k = ord(α mod 2) * 2^(j+1). The pulse is nonzero in the binary residue field.
Reduction detects the odd part, and a putative half-period would make the
pulse divisible by 1+α^(k/2), which reduces to zero. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial Finset Function
open scoped Polynomial Classical

lemma lanes_smul (t : ℕ) (x s : ℝ) (a : ℕ → ℝ) : lanes t x (fun i=>s*a i)=s*lanes t x a := by unfold lanes; rw [mul_sum]; exact sum_congr rfl (fun i _=>by ring)
lemma lanes_sub (t : ℕ) (x : ℝ) (a b : ℕ → ℝ) : lanes t x (fun i=>a i-b i)=lanes t x a-lanes t x b := by simp only [lanes,mul_sub,sum_sub_distrib]

lemma lanes_span (x : ℝ) {n : ℕ} (pos : 0<n) {z : ℝ} (hz : z∈valueRing x) : ∃ b : ℕ → ℝ,(∀ i<n,b i∈valueRing (x^n)) ∧ lanes n x b=z := by
  obtain ⟨p,rfl⟩ := hz; change ∃ b, _ ∧ lanes n x b=realValue p x
  induction p using Polynomial.induction_on' with
  | add p q h j =>
    obtain ⟨a,ha,ea⟩ := h; obtain ⟨b,hb,eb⟩ := j; refine ⟨fun i=>a i+b i,fun i hi=>(valueRing _).add_mem (ha i hi) (hb i hi),?_⟩
    rw [realValue,eval₂_add,←realValue,←realValue,←ea,←eb]; simp only [lanes,mul_add,sum_add_distrib]
  | monomial k c =>
    let z := (c:ℝ)*(x^n)^(k/n)
    have m : z∈valueRing (x^n) := (valueRing _).mul_mem (show (c:ℝ)∈valueRing (x^n) from ⟨C c,by simp [atReal]⟩) ((valueRing _).pow_mem (value_X _) _)
    refine ⟨fun i=>if i=k%n then z else 0,fun i _ => by dsimp only; split_ifs; exact m; exact (valueRing _).zero_mem,?_⟩
    simp only [lanes,mul_ite,mul_zero,sum_ite_eq',mem_range,if_pos (Nat.mod_lt _ pos),realValue,eval₂_monomial,z,Int.coe_castRingHom]
    rw [←pow_mul,show x^k=x^(k%n)*x^(n*(k/n)) from (congrArg (x^·) (Nat.mod_add_div k n).symm).trans (pow_add ..)]; ring

/-- Additive cosets of the integral order, with their multiplication-by-γ map. -/
def residues (x : ℝ) : Setoid ℝ where
  r a b := a-b∈valueRing x
  iseqv := ⟨fun a=>by simp [(valueRing x).zero_mem],fun {a b} h=>show b-a∈valueRing x by simpa only [neg_sub] using (valueRing x).neg_mem h,
    fun {a b c} h j=>show a-c∈valueRing x by simpa only [sub_add_sub_cancel] using (valueRing x).add_mem h j⟩
def siteClass (x y : ℝ) := Quotient.mk (residues x) y
def advance (x : ℝ) : Quotient (residues x) → Quotient (residues x) := Quotient.map (x*·) (fun a b h => by change x*a-x*b∈valueRing x; rw [←mul_sub]; exact (valueRing x).mul_mem (value_X x) h)
lemma advance_n (x y : ℝ) (n : ℕ) : (advance x)^[n] (siteClass x y)=siteClass x (x^n*y) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih]; change siteClass x (x*(x^n*y))=_; rw [←mul_assoc,←pow_succ']
lemma site_return (x y : ℝ) (n : ℕ) : IsPeriodicPt (advance x) n (siteClass x y) ↔ (x^n-1)*y∈valueRing x := by
  change (advance x)^[n] (siteClass x y)=siteClass x y ↔ _; rw [advance_n,sub_mul,one_mul]; exact Quotient.eq

namespace AlgebraicWord
variable {m N : ℕ} (W : AlgebraicWord m N)
def residueOrder := orderOf (Units.map W.reduction.toMonoidHom W.root_unit.unit)
private def redUnit : W.residueFieldˣ := Units.map W.reduction.toMonoidHom W.root_unit.unit
lemma redOrder_pos : 0<W.residueOrder := orderOf_pos W.redUnit
lemma red_power {j : ℕ} : W.reduction (W.root^j)=1 ↔ W.residueOrder∣j := by
  have h : (W.redUnit : W.residueField)=W.reduction W.root := by change W.reduction ↑W.root_unit.unit=_; rw [IsUnit.unit_spec]
  rw [map_pow,←h,←Units.val_pow_eq_pow_val,←Units.val_one,Units.val_inj]; exact orderOf_dvd_iff_pow_eq_one.symm

def rounds (j : ℕ) := W.residueOrder*2^(j+1)
lemma rounds_unbounded (B : ℕ) : ∃ j,B<W.rounds j := ⟨B,by
  have p := W.redOrder_pos; have grow := Nat.lt_two_pow_self (n := B+1); dsimp only [rounds]; nlinarith⟩

private lemma whole_round {k t : ℕ} {a : ℕ → ℝ} {y : ℝ} (code : ∀ i<8,a i∈W.order) (origin : (W.α^k-1)*y=lanes 8 W.gamma a)
    (ret : IsPeriodicPt (advance W.gamma) (8*t) (siteClass W.gamma y)) : ∀ i<8, ∃ z∈W.order,(W.α^t-1)*a i=(W.α^k-1)*z := by
  obtain ⟨_,power,free⟩ := W.gamma_spec
  have h := (site_return ..).mp ret; rw [pow_mul,power] at h
  obtain ⟨b,hb,hz⟩ := lanes_span W.gamma (n := 8) (by decide) h
  rw [power] at hb
  let u := W.α^t-1; let v := W.α^k-1
  have mem (s : ℕ) : W.α^s-1∈W.order := W.order.sub_mem (W.order.pow_mem (value_X _) _) W.order.one_mem
  have e : lanes 8 W.gamma (fun i=>u*a i-v*b i)=0 := by rw [lanes_sub,lanes_smul,lanes_smul,←origin,hz]; dsimp only [u,v]; ring
  have zero := free _ (fun i hi=>W.order.sub_mem (W.order.mul_mem (mem t) (code i hi)) (W.order.mul_mem (mem k) (hb i hi))) e
  exact fun i hi=>⟨b i,hb i hi,sub_eq_zero.mp (zero i hi)⟩

/-- A single surviving pulse lane suffices: no complex embedding or
number-field asymptotic is used as an axiom to distinguish the residues. -/
theorem period_exact (j : ℕ) {a : ℕ → ℝ} {y : ℝ} (code : ∀ i<8,a i∈W.order) (origin : (W.α^(W.rounds j)-1)*y=lanes 8 W.gamma a)
    (hit : ∃ i : Fin 8,W.reduction ⟨a i.val,code _ i.isLt⟩≠0) : minimalPeriod (advance W.gamma) (siteClass W.gamma y)=8*W.rounds j := by
  let v := W.residueOrder; let k := W.rounds j; let half := v*2^j
  let x := siteClass W.gamma y; let F := advance W.gamma; let m := minimalPeriod F x
  have v0 : 0<v := W.redOrder_pos; have halfPos : 0<half := mul_pos v0 (by positivity)
  have twice : k=half+half := by dsimp [k,rounds,half,v]; ring
  obtain ⟨i,ip⟩ := hit; let C : W.order := ⟨a i.val,code _ i.isLt⟩
  have nc : W.reduction C≠0 := ip
  have spec {t : ℕ} (ret : IsPeriodicPt F (8*t) x) : ∃ z : W.order,(W.root^t-1)*C=(W.root^k-1)*z := by
    obtain ⟨z,mem,eq⟩ := W.whole_round code origin ret i.val i.isLt; exact ⟨⟨z,mem⟩,Subtype.ext eq⟩
  have reduceHalf : W.reduction (W.root^half)=1 := (W.red_power).mpr (dvd_mul_right ..)
  have reduceK : W.reduction (W.root^k)=1 := W.red_power.mpr (dvd_mul_right ..)
  have nohalf : ¬IsPeriodicPt F (8*half) x := by
    intro ret; obtain ⟨z,e⟩ := spec ret
    have h : W.root^half≠1 := by intro eq; have q := congrArg Subtype.val eq; change W.α^half=1 at q; exact (one_lt_pow₀ W.gt_one halfPos.ne').ne' q
    rw [twice,pow_add,show W.root^half*W.root^half-1=(W.root^half-1)*(W.root^half+1) by ring,mul_assoc] at e
    have c := congrArg W.reduction (mul_left_cancel₀ (sub_ne_zero.mpr h) e)
    rw [map_mul,map_add,reduceHalf,map_one,show (1:W.residueField)+1=0 by simpa only [Nat.cast_ofNat,one_add_one_eq_two] using (CharP.cast_eq_zero W.residueField 2),zero_mul] at c; exact nc c
  have full : IsPeriodicPt F (8*k) x := by
    apply (site_return ..).mpr; rw [pow_mul,W.gamma_spec.2.1,origin]
    exact (valueRing W.gamma).sum_mem (fun i hi=>(valueRing _).mul_mem ((valueRing _).pow_mem (value_X _) i) (values_pow W.gamma 8 (W.gamma_spec.2.1 ▸ code i (mem_range.mp hi))))
  have period : IsPeriodicPt F m x := isPeriodicPt_minimalPeriod F x
  obtain ⟨z,e⟩ := spec (period.const_mul 8)
  have mod := congrArg W.reduction e; simp only [map_mul,map_sub,map_one,reduceK,sub_self,zero_mul,mul_eq_zero,nc,or_false,sub_eq_zero] at mod
  have div := W.red_power.mp mod
  obtain ⟨u,hu⟩ := div; have mult : m∣8*k := full.minimalPeriod_dvd
  have ss : 8*k=v*2^(j+4) := by dsimp [k,rounds,v]; ring
  have hh : 8*half=v*2^(j+3) := by dsimp only [half]; ring
  rw [ss,hu] at mult; have powd : u∣2^(j+4) := (Nat.dvd_of_mul_dvd_mul_left v0 mult)
  obtain ⟨b,le,shape⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp powd
  change m=8*k; rw [ss,hu,shape]; by_cases eq : b=j+4; · rw [eq]
  exfalso; apply nohalf; apply isPeriodicPt_iff_minimalPeriod_dvd.mpr; change m∣8*half
  rw [hh,hu,shape]; exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))

end AlgebraicWord
end SynchronousBinary.Six.Word
