import SynchronousBinary.Six.Geometry.SixReciprocalIrreducible
import Mathlib.Algebra.Polynomial.OfFn

/-! Finite degree slices of binary polynomials coprime to X.  The sieve below
removes a single irreducible by a genuine multiplication bijection. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial Finset
open scoped Polynomial Classical
abbrev Poly := Bit[X]

def good (p : Poly) : Prop := p.coeff 0=1
lemma good_one : good 1 := by simp [good]
lemma good_mul {p q : Poly} : good (p*q) ↔ good p ∧ good q := by
  unfold good; rw [mul_coeff_zero]; exact (by decide : ∀ x y : Bit,x*y=1 ↔ x=1 ∧ y=1) _ _
lemma good_ne {p : Poly} (hp : good p) : p≠0 := by rintro rfl; simp [good] at hp
lemma monic_binary {p : Poly} (hp : p≠0) : p.Monic := ((by decide : ∀ z : Bit, z≠0 → z=1) _ (leadingCoeff_ne_zero.mpr hp))
lemma unit_binary {p : Poly} (u : IsUnit p) : p=1 := (monic_binary u.ne_zero).isUnit_iff.mp u

def box (n : ℕ) : Finset Poly := Finset.univ.image (ofFn (R := Bit) (n+1))
lemma mem_box {p : Poly} {n : ℕ} : p∈box n ↔ p.natDegree≤n := by
  classical
  constructor
  · rintro h; obtain ⟨v,_,rfl⟩ := mem_image.mp h; exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)
  · intro h; exact mem_image.mpr ⟨toFn (n+1) p,mem_univ _,ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega)⟩

def layer (n : ℕ) : Finset Poly := (box n).filter fun p=>p.natDegree=n ∧ good p
lemma mem_layer {n : ℕ} {p : Poly} : p∈layer n ↔ p.natDegree=n ∧ good p := by rw [layer,mem_filter,mem_box]; constructor; exact And.right; intro h; exact ⟨h.1.le,h⟩
lemma layer_zero : layer 0={1} := by
  ext p; rw [mem_layer,mem_singleton]; constructor
  · rintro ⟨d,h⟩; rw [eq_C_of_natDegree_eq_zero d,show p.coeff 0=1 from h,C_1]
  · rintro rfl; exact ⟨natDegree_one,good_one⟩

/-- A degree n+1 polynomial with unit ends is parametrized by its n interior bits. -/
def wordOf (n : ℕ) (a : Fin n → Bit) : Poly := X^(n+1)+ofFn n a*X+1
lemma wordOf_coeff (n : ℕ) (a : Fin n → Bit) (k : ℕ) : (wordOf n a).coeff (k+1)=if k=n then 1 else if h : k<n then a ⟨k,h⟩ else 0 := by
  simp only [wordOf,coeff_add,coeff_X_pow,coeff_mul_X,coeff_one,Nat.succ_ne_zero,ite_false,add_zero,Nat.add_right_cancel_iff]
  by_cases e : k=n
  · subst k; simp [ofFn_coeff_eq_zero_of_ge]
  · by_cases h : k<n
    · simp [e,h]
    · simp [e,h,ofFn_coeff_eq_zero_of_ge a (Nat.le_of_not_gt h)]
lemma wordOf_good (n : ℕ) (a : Fin n → Bit) : good (wordOf n a) := by simp [wordOf,good,mul_coeff_zero,coeff_add,coeff_X_pow]
lemma wordOf_degree (n : ℕ) (a : Fin n → Bit) : (wordOf n a).natDegree=n+1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]; intro m hm; obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0); rw [wordOf_coeff,if_neg (by omega),dif_neg (by omega)]
  · simp [wordOf_coeff]
lemma wordOf_inj (n : ℕ) : Function.Injective (wordOf n) := by
  intro f g h; funext i; simpa only [wordOf_coeff,if_neg i.isLt.ne,dif_pos i.isLt] using congrArg (fun p : Poly=>p.coeff (i.val+1)) h
lemma wordOf_layer (n : ℕ) : (Finset.univ.image (wordOf n))=layer (n+1) := by
  classical
  ext p; rw [mem_image,mem_layer]; constructor
  · rintro ⟨a,_,rfl⟩; exact ⟨wordOf_degree n a,wordOf_good n a⟩
  · rintro ⟨hd,hp⟩; refine ⟨fun i=>p.coeff (i.val+1),mem_univ _,?_⟩; ext k
    cases k with
    | zero => exact (wordOf_good ..).trans hp.symm
    | succ k => rw [wordOf_coeff]; split_ifs with e lt
                · subst k; rw [←hd]; exact (monic_binary (good_ne hp)).coeff_natDegree.symm
                · rfl
                · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
lemma layer_card (n : ℕ) : (layer (n+1)).card=2^n := by rw [←wordOf_layer,card_image_of_injective _ (wordOf_inj n)]; simp [Fintype.card_pi,ZMod.card]

/-- Irreducibles of degree at most n other than X. -/
def primes (n : ℕ) : Finset Poly := by classical exact (box n).filter (fun p=>Irreducible p ∧ good p)
lemma mem_primes {p : Poly} {n : ℕ} : p∈primes n ↔ p.natDegree≤n ∧ Irreducible p ∧ good p := by classical simp [primes,mem_box]

def sift (S : Finset Poly) (n : ℕ) := by classical exact (layer n).filter fun p=>∀ t∈S,¬t∣p
lemma mem_sift {p : Poly} {S : Finset Poly} {n : ℕ} : p∈sift S n ↔ p.natDegree=n ∧ good p ∧ ∀ t∈S,¬t∣p := by classical simp [sift,mem_layer,and_assoc]
lemma sift_small {N n : ℕ} (h : n≤N) (hn : n≠0) : sift (primes N) n=∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr; intro p hp
  obtain ⟨d,ok,avoid⟩ := mem_sift.mp hp
  obtain ⟨f,irr,dvd⟩ := exists_irreducible_of_natDegree_pos (f := p) (d ▸ Nat.pos_of_ne_zero hn)
  have okf := (good_mul.mp ((Classical.choose_spec dvd) ▸ ok)).1
  exact avoid f (mem_primes.mpr ⟨(natDegree_le_of_dvd dvd (good_ne ok)).trans (d ▸ h),irr,okf⟩) dvd

lemma sift_zero (S : Finset Poly) (hS : ∀ t∈S,Irreducible t) : sift S 0={1} := by
  classical
  ext p; rw [mem_sift,mem_singleton]; constructor
  · rintro ⟨d,ok,_⟩; exact mem_singleton.mp (layer_zero ▸ mem_layer.mpr ⟨d,ok⟩)
  · rintro rfl; exact ⟨natDegree_one,good_one,fun t ht h=>(hS t ht).not_isUnit (isUnit_of_dvd_one h)⟩

lemma sift_divisible {S : Finset Poly} {p : Poly} (hS : ∀ t∈S,Irreducible t) (np : p∉S) (ip : Irreducible p) (ok : good p)
    {n : ℕ} (h : p.natDegree≤n) : ((sift S n).filter fun a=>p∣a)=(sift S (n-p.natDegree)).image (p*·) := by
  classical
  have disj {t} (ht : t∈S) : ¬t∣p := by
    intro dv; have eq := eq_of_monic_of_associated (monic_binary (hS t ht).ne_zero) (monic_binary ip.ne_zero) ((hS t ht).associated_of_dvd ip dv)
    exact np (eq ▸ ht)
  ext a; rw [mem_filter,mem_image,mem_sift]; constructor
  · rintro ⟨⟨d,ok',avoid⟩,b,rfl⟩; have hv := (good_mul.mp ok').2
    have db := natDegree_mul ip.ne_zero (good_ne hv); refine ⟨b,mem_sift.mpr ⟨by omega,hv,fun t ht dv=>avoid t ht (dvd_mul_of_dvd_right dv p)⟩,rfl⟩
  · rintro ⟨b,hb,rfl⟩; obtain ⟨d,hb,avoid⟩ := mem_sift.mp hb
    exact ⟨⟨by rw [natDegree_mul ip.ne_zero (good_ne hb),d]; omega,good_mul.mpr ⟨ok,hb⟩,fun t ht dv=>((hS t ht).prime.dvd_or_dvd dv).elim (disj ht) (avoid t ht)⟩,dvd_mul_right ..⟩

end SynchronousBinary.Six.Word
