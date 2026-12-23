import SynchronousBinary.Six.Analysis.SixAlgebraicWord

/-! Twisting three times by a real square root separates the eight clock
lanes. At each step, equality at a negative real conjugate forces both parity
parts of a vanishing polynomial to vanish separately. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial Finset
open scoped Polynomial Classical

abbrev atReal (x : ℝ) : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) x
def valueRing (x : ℝ) : Subring ℝ := (atReal x).range
lemma mem_value (x : ℝ) (p : ℤ[X]) : realValue p x∈valueRing x := ⟨p,rfl⟩
lemma value_X (x : ℝ) : x∈valueRing x := ⟨X,eval₂_X ..⟩
lemma values_pow (x : ℝ) (n : ℕ) : valueRing (x^n)≤valueRing x := by
  rintro y ⟨p,rfl⟩; refine ⟨p.comp (X^n),?_⟩; change (p.comp (X^n)).eval₂ _ x=_; rw [eval₂_comp,eval₂_X_pow]; rfl

def conjugate (x y : ℝ) : Prop := ∀ p : ℤ[X],realValue p x=0 ↔ realValue p y=0

/-- Existence of an integral even/odd decomposition valid at every real point. -/
private lemma parity_polys (p : ℤ[X]) : ∃ e o : ℤ[X], ∀ z : ℝ,realValue p z=realValue e (z^2)+z*realValue o (z^2) := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh =>
    obtain ⟨a,b,eq⟩ := ih; obtain ⟨c,d,f⟩ := jh; refine ⟨a+c,b+d,fun z=>?_⟩
    simp only [realValue,eval₂_add]; change realValue p z+realValue q z=_; rw [eq,f]; dsimp only [realValue]; ring
  | monomial i a =>
    rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
    · refine ⟨monomial j a,0,fun z=>?_⟩; simp [realValue,eval₂_monomial,show i=2*j by omega,pow_mul]
    · refine ⟨0,monomial j a,fun z=>?_⟩; rw [show i=2*j+1 by omega]; simp [realValue,eval₂_monomial,pow_succ (n := 2*j),pow_mul]; ring

lemma separate_pair {α β γ : ℝ} (neg : β<0) (conj : conjugate α β) (sq : γ^2=α) {a b : ℝ}
    (ha : a∈valueRing α) (hb : b∈valueRing α) (eq : a+γ*b=0) : a=0 ∧ b=0 := by
  obtain ⟨p,rfl⟩ := ha; obtain ⟨q,rfl⟩ := hb
  let P := p^2-X*q^2
  have hx : realValue P α=0 := by dsimp only [P,realValue]; rw [eval₂_sub,eval₂_pow,eval₂_mul,eval₂_X,eval₂_pow]; change (atReal α p)^2-α*(atReal α q)^2=0; nth_rw 2 [←sq]; linear_combination ((atReal α p)-γ*(atReal α q))*eq
  have hy := (conj P).mp hx; simp only [P,realValue,eval₂_sub,eval₂_pow,eval₂_mul,eval₂_X] at hy
  have e : realValue p β=0 ∧ realValue q β=0 := by
    change (realValue p β)^2-β*(realValue q β)^2=0 at hy
    constructor
    · nlinarith only [hy,sq_nonneg (realValue p β),mul_nonpos_of_nonpos_of_nonneg neg.le (sq_nonneg (realValue q β))]
    · by_contra v; have := mul_neg_of_neg_of_pos neg (sq_pos_of_ne_zero v); nlinarith [sq_nonneg (realValue p β)]
  exact ⟨(conj p).mpr e.1,(conj q).mpr e.2⟩

lemma conjugate_sqrt {α β γ : ℝ} (neg : β<0) (conj : conjugate α β) (sq : γ^2=α) : conjugate γ (-γ) := by
  intro p; obtain ⟨e,o,h⟩ := parity_polys p
  rw [h γ,h (-γ),neg_sq,sq]
  have eh := mem_value α e; have oh := mem_value α o
  constructor
  · intro z; obtain ⟨ez,oz⟩ := separate_pair neg conj sq eh oh z; rw [ez,oz,mul_zero,add_zero]
  · intro z; obtain ⟨ez,oz⟩ := separate_pair (γ := -γ) neg conj (by rwa [neg_sq]) eh oh z; rw [ez,oz,mul_zero,add_zero]

/-- Evaluation of a finite lane polynomial. The coefficients live in the
actual integral order Z[α], not its fraction field. -/
def lanes (t : ℕ) (x : ℝ) (b : ℕ → ℝ) := ∑ i∈range t,x^i*b i
lemma lanes_split (t : ℕ) (x : ℝ) (b : ℕ → ℝ) : lanes (2*t) x b=lanes t (x^2) (fun i=>b (2*i))+x*lanes t (x^2) (fun i=>b (2*i+1)) := by
  induction t with
  | zero => simp [lanes]
  | succ n ih => rw [Nat.mul_succ,lanes,show 2*n+2=(2*n+1)+1 from rfl,sum_range_succ,sum_range_succ]; change lanes (2*n) x b+_+_= _; rw [ih]; simp only [lanes,sum_range_succ,pow_succ x (2*n),←pow_mul]; ring

def FreeLanes (t : ℕ) (γ α : ℝ) : Prop := ∀ b : ℕ → ℝ,(∀ i<t,b i∈valueRing α) → lanes t γ b=0 → ∀ i<t,b i=0
lemma double_free {t : ℕ} {α β θ γ : ℝ} (neg : β<0) (conj : conjugate θ β) (sq : γ^2=θ) (base : θ^t=α) (free : FreeLanes t θ α) : FreeLanes (2*t) γ α := by
  intro b hb eq
  let e i := b (2*i); let o i := b (2*i+1)
  have oe (i) (hi : i<t) : e i∈valueRing α := hb _ (by omega); have oo (i) (hi : i<t) : o i∈valueRing α := hb _ (by omega)
  have mem (a : ℕ → ℝ) (ha : ∀ i<t,a i∈valueRing α) : lanes t θ a∈valueRing θ := (valueRing θ).sum_mem (fun i hi=>(valueRing θ).mul_mem ((valueRing θ).pow_mem (value_X θ) i) (values_pow θ t (base ▸ ha i (mem_range.mp hi))))
  rw [lanes_split,sq] at eq
  obtain ⟨ze,zo⟩ := separate_pair neg conj sq (mem e oe) (mem o oo) eq
  intro i hi; rcases Nat.even_or_odd i with ⟨j,jh⟩|⟨j,jh⟩
  · rw [show i=2*j by omega]; exact free e oe ze j (by omega)
  · rw [show i=2*j+1 by omega]; exact free o oo zo j (by omega)

namespace AlgebraicWord
variable {m N : ℕ} (W : AlgebraicWord m N)
def gamma := ((W.α.sqrt).sqrt).sqrt
lemma gamma_spec : 1<W.gamma ∧ W.gamma^8=W.α ∧ FreeLanes 8 W.gamma W.α := by
  obtain ⟨β,neg,rt⟩ := W.neg_root
  have conj : conjugate W.α β := fun p=>(W.divides_iff p _ W.positive_root).symm.trans (W.divides_iff p _ rt)
  let a := Real.sqrt W.α; let b := Real.sqrt a; let c := Real.sqrt b
  have p := zero_lt_one.trans W.gt_one; have pa : 0<a := Real.sqrt_pos.mpr p; have pb : 0<b := Real.sqrt_pos.mpr pa
  have a2 : a^2=W.α := Real.sq_sqrt p.le; have b2 : b^2=a := Real.sq_sqrt pa.le; have c2 : c^2=b := Real.sq_sqrt pb.le
  have b4 : b^4=W.α := by rw [show 4=2*2 from rfl,pow_mul,b2,a2]
  have c8 : c^8=W.α := by rw [show 8=2*4 from rfl,pow_mul,c2,b4]
  have one : FreeLanes 1 W.α W.α := by
    intro f _ z i hi
    have e : i=0 := by omega
    subst i; simpa only [lanes,sum_range_one,pow_zero,one_mul] using z
  have two := double_free neg conj a2 (pow_one _) one
  have four := double_free (neg_lt_zero.mpr pa) (conjugate_sqrt neg conj a2) b2 a2 two
  have eight := double_free (neg_lt_zero.mpr pb) (conjugate_sqrt (neg_lt_zero.mpr pa) (conjugate_sqrt neg conj a2) b2) c2 b4 four
  refine ⟨?_,c8,eight⟩; change 1<c; by_contra! le; exact (not_le_of_gt W.gt_one) (c8 ▸ pow_le_one₀ (Real.sqrt_nonneg b) le (n := 8))
end AlgebraicWord
end SynchronousBinary.Six.Word
