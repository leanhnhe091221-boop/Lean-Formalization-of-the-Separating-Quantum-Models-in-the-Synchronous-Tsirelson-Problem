import SynchronousBinary.Six.Analysis.SixEightLanes
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.Basic

/-! Reduction of the actual integral order Z[α] modulo the irreducible binary
polynomial. A pulse of length strictly below the degree has nonzero reduction. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word.AlgebraicWord
open Polynomial Finset
open scoped Polynomial Classical
variable {m N : ℕ} (W : AlgebraicWord m N)
abbrev order := valueRing W.α
abbrev modPoly : Poly := W.f.map (Int.castRingHom Bit)
abbrev residueField : Type := AdjoinRoot W.modPoly
instance irredFact : Fact (Irreducible W.modPoly) := ⟨W.irreducible_mod2⟩
instance finiteResidue : Finite W.residueField := Finite.of_equiv (Fin W.modPoly.natDegree → Bit) (AdjoinRoot.powerBasisAux' (W.monic.map (Int.castRingHom Bit))).equivFun.toEquiv.symm
instance charTwo : CharP W.residueField 2 := CharP.of_ringHom_of_ne_zero (algebraMap Bit W.residueField) 2 (by decide)

def root : W.order := ⟨W.α,value_X _⟩
def ofPoly (p : ℤ[X]) : W.order := ⟨realValue p W.α,mem_value _ _⟩
private def rep (x : W.order) := x.property.choose
private lemma represents (x : W.order) : realValue (W.rep x) W.α=x.val := x.property.choose_spec
private def redPoly : ℤ[X] →+* W.residueField := (AdjoinRoot.mk W.modPoly).comp (mapRingHom (Int.castRingHom Bit))
private lemma red_sound {p q : ℤ[X]} (hpq : realValue p W.α=realValue q W.α) : W.redPoly p=W.redPoly q := by
  obtain ⟨c,eq⟩ := (W.divides_iff (p-q) _ W.positive_root).mpr (by rw [realValue,eval₂_sub,←realValue,←realValue,hpq,sub_self])
  apply sub_eq_zero.mp; rw [←map_sub,eq,map_mul]; change AdjoinRoot.mk W.modPoly W.modPoly*_=0; rw [AdjoinRoot.mk_self,zero_mul]

/-- Specialization is well defined on numbers, not just on polynomial strings. -/
def reduction : W.order →+* W.residueField where
  toFun z := W.redPoly (W.rep z)
  map_one' := (W.red_sound (q := 1) (by rw [W.represents]; exact (eval₂_one ..).symm)).trans (map_one _)
  map_zero' := (W.red_sound (q := 0) (by rw [W.represents]; exact (eval₂_zero ..).symm)).trans (map_zero _)
  map_add' a b := (W.red_sound (q := W.rep a+W.rep b) (by rw [W.represents,realValue,eval₂_add]; change _=realValue _ _+realValue _ _; rw [W.represents,W.represents]; rfl)).trans (map_add ..)
  map_mul' a b := (W.red_sound (q := W.rep a*W.rep b) (by rw [W.represents,realValue,eval₂_mul]; change _=realValue _ _*realValue _ _; rw [W.represents,W.represents]; rfl)).trans (map_mul ..)
lemma reduction_value (p : ℤ[X]) : W.reduction (W.ofPoly p)=AdjoinRoot.mk W.modPoly (p.map (Int.castRingHom Bit)) := W.red_sound (W.represents _)
lemma inv_mem : W.α⁻¹∈W.order := by
  have zero : (0:ℕ)∉W.s := fun h=>(W.interior 0 h).1.false
  have d := W.degree_large
  have c : W.f.coeff 0=1 := by rw [f,signed_coeff,if_pos rfl,if_neg (by omega),if_neg zero]; norm_num
  let p := W.f.divX
  have e : W.f=p*X+1 := by simpa only [c,C_1] using (divX_mul_X_add W.f).symm
  have h := W.positive_root; change realValue W.f W.α=0 at h; rw [e,realValue,eval₂_add,eval₂_mul,eval₂_one,eval₂_X] at h
  refine ⟨-p,?_⟩; change (-p).eval₂ _ W.α=W.α⁻¹; rw [eval₂_neg]; apply (mul_right_cancel₀ (zero_lt_one.trans W.gt_one).ne'); rw [inv_mul_cancel₀ (zero_lt_one.trans W.gt_one).ne']; linarith only [h]
lemma root_unit : IsUnit W.root := ⟨⟨W.root,⟨W.α⁻¹,W.inv_mem⟩,Subtype.ext (mul_inv_cancel₀ (zero_lt_one.trans W.gt_one).ne'),Subtype.ext (inv_mul_cancel₀ (zero_lt_one.trans W.gt_one).ne')⟩,rfl⟩

/-- The consecutive pulse word remains nonzero in the residue field, even if
it is translated by arbitrarily many whole rounds. -/
lemma pulse_nonzero {H : ℕ} (pos : 0<H) (short : H≤2*W.n) : W.reduction (W.ofPoly (binary (range H)))≠0 := by
  rw [W.reduction_value]; intro hz; have h := AdjoinRoot.mk_eq_zero.mp hz
  let p := (binary (range H)).map (Int.castRingHom Bit)
  have c : p.coeff 0=1 := by simp only [p,coeff_map,binary_coeff,Finset.mem_range,if_pos pos,map_one]
  have nz : p≠0 := fun eq=>one_ne_zero (c.symm.trans (by rw [eq,coeff_zero]))
  have de : p.natDegree≤H-1 := natDegree_map_le.trans (binary_degree _ (fun k hk=>by have := mem_range.mp hk; omega))
  have deg : W.modPoly.natDegree=2*W.n := (W.monic.natDegree_map _).trans W.degree_eq
  have bound := natDegree_le_of_dvd h nz; rw [deg] at bound; change 2*W.n≤p.natDegree at bound; omega
end SynchronousBinary.Six.Word.AlgebraicWord
