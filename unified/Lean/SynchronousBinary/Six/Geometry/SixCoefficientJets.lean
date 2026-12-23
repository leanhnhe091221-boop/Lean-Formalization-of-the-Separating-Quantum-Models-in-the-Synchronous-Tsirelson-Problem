import SynchronousBinary.Six.Analysis.SixPrimeInClass
import SynchronousBinary.Six.Geometry.SixReciprocalPrefix
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Nilpotent.Basic

/-! Low-coefficient jets in F₂[X]/(X^(l+1)). Their group of units is
parametrized by exactly l freely chosen bits. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial Finset
open scoped Polynomial Classical
abbrev JetRing (l : ℕ) := AdjoinRoot ((X:Poly)^(l+1))
abbrev jetMap (l : ℕ) := AdjoinRoot.mk ((X:Poly)^(l+1))
lemma jet_eq_iff (l : ℕ) (p q : Poly) : jetMap l p=jetMap l q ↔ ∀ k≤l,p.coeff k=q.coeff k := by
  rw [AdjoinRoot.mk_eq_mk,Polynomial.X_pow_dvd_iff]; simp only [coeff_sub,sub_eq_zero,Nat.lt_succ_iff]

private lemma unit_of_good (l : ℕ) (p : Poly) (hp : good p) : IsUnit (jetMap l p) := by
  have h : IsNilpotent (jetMap l p.divX * jetMap l X) := ⟨l+1,by rw [mul_pow,←map_pow]; change _*AdjoinRoot.mk _ ((X:Poly)^(l+1))=0; rw [AdjoinRoot.mk_self,mul_zero]⟩
  have e : p.divX*X+1=p := by simpa only [show p.coeff 0=1 from hp,C_1] using divX_mul_X_add p
  rw [←e,map_add,map_mul,map_one]; exact h.isUnit_add_one

def jet (l : ℕ) (p : Poly) (hp : good p) : (JetRing l)ˣ := (unit_of_good l p hp).unit
lemma jet_val (l : ℕ) (p : Poly) (hp : good p) : (jet l p hp : JetRing l)=jetMap l p := IsUnit.unit_spec _

def jetBits (l : ℕ) (v : Fin l → Bit) : Poly := 1+ofFn l v*X
lemma jetBits_good (l : ℕ) (v : Fin l → Bit) : good (jetBits l v) := by simp [jetBits,good,mul_coeff_zero]
lemma jetBits_coeff (l : ℕ) (v : Fin l → Bit) (i : Fin l) : (jetBits l v).coeff (i.val+1)=v i := by simp [jetBits,coeff_add,coeff_one,coeff_mul_X]

def encodeJet (l : ℕ) (v : Fin l → Bit) : (JetRing l)ˣ := jet l (jetBits l v) (jetBits_good l v)
lemma encodeJet_bijective (l : ℕ) : Function.Bijective (encodeJet l) := by
  constructor
  · intro u v eq; funext i
    have e := congrArg Units.val eq; change (jet l _ _ : JetRing l)=(jet l _ _ : JetRing l) at e; simp only [jet_val] at e
    simpa only [jetBits_coeff] using (jet_eq_iff l _ _).mp e (i.val+1) i.isLt
  · intro u
    obtain ⟨p,eq⟩ := AdjoinRoot.mk_surjective (g := (X:Poly)^(l+1)) (u:JetRing l)
    obtain ⟨q,eq'⟩ := AdjoinRoot.mk_surjective (g := (X:Poly)^(l+1)) (↑u⁻¹:JetRing l)
    have unit : jetMap l (p*q)=jetMap l 1 := by rw [map_mul,map_one,show jetMap l p=_ from eq,show jetMap l q=_ from eq',Units.mul_inv]
    have hg : good (p*q) := ((jet_eq_iff l _ _).mp unit 0 (Nat.zero_le _)).trans coeff_one_zero
    let v (i : Fin l) := p.coeff (i.val+1)
    refine ⟨v,Units.ext ?_⟩; change (jet l (jetBits l v) _ : JetRing l)=↑u; rw [jet_val,←eq]; apply (jet_eq_iff ..).mpr
    intro k hk; cases k with
    | zero => exact (jetBits_good _ _).trans (good_mul.mp hg).1.symm
    | succ i => exact jetBits_coeff l v ⟨i,by omega⟩

def jetEquiv (l : ℕ) := Equiv.ofBijective (encodeJet l) (encodeJet_bijective l)
abbrev Class (l : ℕ) := Additive (JetRing l)ˣ × Bit
instance jetUnitFintype (l : ℕ) : Fintype (JetRing l)ˣ := Fintype.ofEquiv _ (jetEquiv l)
lemma jet_card (l : ℕ) : Fintype.card (JetRing l)ˣ=2^l := by rw [←Fintype.card_congr (jetEquiv l)]; simp [Fintype.card_pi,ZMod.card]
lemma twist_good {p : Poly} (hp : good p) : good (twist p.natDegree p) := (twist_const p.natDegree p).trans (monic_binary (good_ne hp)).coeff_natDegree

def clockTag (l : ℕ) (p : Poly) : Class l := if hp : good p then (Additive.ofMul (jet l (twist p.natDegree p) (twist_good hp)),p.coeff 1) else 0

def clockCode (l : ℕ) : Code (Class l) where
  tag := clockTag l
  unit := by
    rw [clockTag,dif_pos good_one]; apply Prod.ext
    · apply Additive.toMul.injective; apply Units.ext; change (jet l (twist _ 1) (twist_good good_one) : JetRing l)=1
      rw [jet_val,natDegree_one,twist]; simp
    · simp [coeff_one]
  mul {p q} hp hq := by
    simp only [clockTag,dif_pos hp,dif_pos hq,dif_pos (good_mul.mpr ⟨hp,hq⟩)]; apply Prod.ext
    · apply Additive.toMul.injective; apply Units.ext
      change (jet l (twist _ (p*q)) (twist_good (good_mul.mpr ⟨hp,hq⟩)) : JetRing l)=(jet l (twist _ p) (twist_good hp) : JetRing l)*(jet l (twist _ q) (twist_good hq) : JetRing l)
      rw [jet_val,jet_val,jet_val,natDegree_mul (good_ne hp) (good_ne hq),twist_mul p q _ _ le_rfl le_rfl,map_mul]
    · change (p*q).coeff 1=p.coeff 1+q.coeff 1
      rw [mul_coeff_one,show p.coeff 0=1 from hp,show q.coeff 0=1 from hq,mul_one,one_mul,add_comm]

end SynchronousBinary.Six.Word
