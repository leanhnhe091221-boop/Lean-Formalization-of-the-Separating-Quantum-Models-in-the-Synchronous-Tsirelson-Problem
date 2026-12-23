import SynchronousBinary.Six.Geometry.SixReciprocalTransform
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The characteristic-two nonsplit condition for reciprocal irreducibles.
A quadratic norm eliminates the need to enumerate roots in extension fields:
over F₂[Y], a norm with constant coefficient one has zero linear coefficient. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial
open scoped Polynomial
abbrev Bit := ZMod 2
private abbrev Quad := QuadraticAlgebra Bit[X] (-1) X
private abbrev w : Quad := QuadraticAlgebra.omega
private abbrev η := (algebraMap Bit[X] Quad).comp (Polynomial.C : Bit →+* Bit[X])
private def inQuad := eval₂RingHom η w
private def qnorm : Bit[X] →* Bit[X] := QuadraticAlgebra.norm.comp inQuad.toMonoidHom

private lemma norm_twist (p : Bit[X]) : qnorm (twist p.natDegree p)=p^2 := by
  let Y := algebraMap Bit[X] Quad X
  have eq : w^2+1=w*Y := by rw [sq,QuadraticAlgebra.omega_mul_omega_eq_algebraMap,map_neg,map_one]; dsimp [Y]; ring
  have ev : p.eval₂ η Y=algebraMap Bit[X] Quad p := by
    rw [←hom_eval₂ p C (algebraMap Bit[X] Quad) X,eval₂_C_X]
  have wn : (QuadraticAlgebra.norm w : Bit[X])=1 := by simp [QuadraticAlgebra.norm_def,w]
  change QuadraticAlgebra.norm ((twist p.natDegree p).eval₂ η w)=_
  rw [twist_eval η w Y eq _ p le_rfl,ev,map_mul,map_pow,wn,one_pow,one_mul,QuadraticAlgebra.norm_algebraMap]

private lemma norm_tag (z : Quad) (h : z.norm.coeff 0=1) : z.norm.coeff 1=0 := by
  have eq : z.norm=z.re*z.re+X*z.re*z.im+z.im*z.im := by rw [QuadraticAlgebra.norm_def]; ring
  rw [eq] at h ⊢
  simp only [coeff_add,mul_coeff_zero,coeff_X_zero,zero_mul,add_zero] at h
  simp only [coeff_add,mul_coeff_one,mul_coeff_zero,coeff_X_zero,zero_mul,zero_add,coeff_X_one,one_mul]
  generalize z.re.coeff 0=a at h ⊢; generalize z.im.coeff 0=b at h ⊢; generalize z.re.coeff 1=c; generalize z.im.coeff 1=e
  revert h; decide +revert

private def specialize {L : Type*} [Field L] (ι : Bit →+* L) (z : L) (nz : z≠0) : Quad →+* L :=
  let y := z+z⁻¹; let g := eval₂RingHom ι y
  { toFun a := g a.re + g a.im*z
    map_zero' := by change g 0+g 0*z=0; simp
    map_one' := by change g 1+g 0*z=1; simp
    map_add' a b := by simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,map_add]; ring
    map_mul' a b := by
      have yz : y*z=z^2+1 := by rw [show y=z+z⁻¹ from rfl,add_mul,inv_mul_cancel₀ nz,sq]
      simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,map_add,map_mul,map_neg,map_one]
      rw [show g X=y from eval₂_X ..]
      linear_combination g a.im * g b.im * yz }

private lemma unit_of_unit_norm (p : Bit[X]) (h0 : p.coeff 0≠0) (h : IsUnit (qnorm p)) : IsUnit p := by
  by_contra hn
  have pn : p≠0 := fun eq=>h0 (by rw [eq,coeff_zero])
  have d : 0<p.natDegree := by
    by_contra! n; have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero n)
    rw [eq] at hn; exact hn (isUnit_C.mpr (isUnit_iff_ne_zero.mpr h0))
  let L := AlgebraicClosure Bit; let ι := algebraMap Bit L
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (p.map ι) (by rw [degree_map_eq_of_injective ι.injective]; exact (natDegree_pos_iff_degree_pos.mp d).ne')
  change (p.map ι).eval z=0 at hz; rw [←eval₂_eq_eval_map] at hz
  have nz : z≠0 := by intro e; subst z; rw [eval₂_at_zero] at hz; exact h0 (ι.injective (hz.trans (map_zero ι).symm))
  let g := specialize ι z nz
  have un : IsUnit (inQuad p) := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr h
  have eval : g (inQuad p)=0 := by
    change g (p.eval₂ η w)=0; rw [hom_eval₂]
    have e : g.comp η=ι := by apply RingHom.ext; intro a; change (C a).eval₂ ι (z+z⁻¹) + (0:Bit[X]).eval₂ ι (z+z⁻¹)*z=ι a; simp
    have w' : g w=z := by simp [g,specialize,w]
    rwa [e,w']
  exact not_isUnit_zero (eval ▸ un.map g)

private lemma unit_one {q : Bit[X]} (u : IsUnit q) : q=1 := by
  obtain ⟨c,uc,e⟩ := Polynomial.isUnit_iff.mp u
  have h := (by decide : ∀ e : Bit,e=0 ∨ e=1) c
  exact e ▸ (h.resolve_left (isUnit_iff_ne_zero.mp uc)) ▸ C_1

/-- Irreducibility of the binary reciprocal lift follows from irreducibility
and two trailing coefficients of the ordinary polynomial. -/
theorem twist_irreducible {p : Bit[X]} (mon : p.Monic) (irr : Irreducible p) (c0 : p.coeff 0=1) (c1 : p.coeff 1=1) : Irreducible (twist p.natDegree p) := by
  let q := twist p.natDegree p
  have q0 : q.coeff 0=1 := (twist_const _ _).trans mon.coeff_natDegree
  have deg := (twist_monic p mon).2.1
  have pd := irr.natDegree_pos
  refine ⟨not_isUnit_of_natDegree_pos _ (deg ▸ (by omega : 0<2*p.natDegree)),?_⟩
  intro a b hab; by_contra! nu
  change q=a*b at hab
  have nz : a.coeff 0*b.coeff 0≠0 := (by rw [←mul_coeff_zero,←hab,q0]; exact one_ne_zero)
  have na : ¬IsUnit (qnorm a) := fun h=>nu.1 (unit_of_unit_norm a (left_ne_zero_of_mul nz) h)
  have nb : ¬IsUnit (qnorm b) := fun h=>nu.2 (unit_of_unit_norm b (right_ne_zero_of_mul nz) h)
  have eq : p*p=qnorm a*qnorm b := by rw [←sq,←norm_twist,show twist p.natDegree p=a*b from hab,map_mul]
  have no (c : Bit[X]) (e : qnorm c=p) : False := by
    have h : (inQuad c).norm=p := e
    exact one_ne_zero (c1.symm.trans (h ▸ norm_tag (inQuad c) (h ▸ c0)))
  have choose (a b : Bit[X]) (nonunit : ¬IsUnit (qnorm b)) (eq : p*p=qnorm a*qnorm b) (dvd : p ∣ qnorm a) : False := by
    obtain ⟨k,hk⟩ := dvd
    rw [hk,mul_assoc] at eq; have fac := mul_left_cancel₀ irr.ne_zero eq
    have ku := (irr.isUnit_or_isUnit fac).resolve_right nonunit
    exact no a (by rw [hk,unit_one ku,mul_one])
  exact (irr.prime.dvd_or_dvd (eq ▸ dvd_mul_right p p)).elim (choose a b nb eq) (choose b a na (eq.trans (mul_comm ..)))

end SynchronousBinary.Six.Word
