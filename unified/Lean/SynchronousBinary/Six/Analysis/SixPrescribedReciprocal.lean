import SynchronousBinary.Six.Geometry.SixCoefficientJets

/-! Existence, not a counting asymptotic, for the prescribed-coefficient
reciprocal prime in the clock-word construction. We use only unbounded degrees,
which is sufficient after b, the sites, and every degree threshold have been fixed. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
noncomputable section
namespace SynchronousBinary.Six.Word
open Polynomial Finset
open scoped Polynomial Classical

private lemma read_tag (l : ℕ) {p q : Poly} (hp : good p) (hq : good q) (eq : clockTag l p=clockTag l q) :
    (∀ i≤l,(twist p.natDegree p).coeff i=(twist q.natDegree q).coeff i) ∧ p.coeff 1=q.coeff 1 := by
  rw [clockTag,clockTag,dif_pos hp,dif_pos hq] at eq
  have first := congrArg (fun v : Class l => (v.1.toMul : JetRing l)) eq
  change (jet l _ (twist_good hp):JetRing l)=(jet l _ (twist_good hq):JetRing l) at first
  rw [jet_val,jet_val] at first
  exact ⟨(jet_eq_iff l _ _).mp first,congrArg Prod.snd eq⟩

private def encode (l t : ℕ) (v : Fin (l+t+1) → Bit) : Class l × (Fin t → Bit) :=
  let p := wordOf (l+t+1) v
  (clockTag l p,fun i=>p.coeff (i.val+2))

private lemma encode_bijective (l t : ℕ) : Function.Bijective (encode l t) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr; constructor
  · intro v w eq; let p := wordOf (l+t+1) v; let q := wordOf (l+t+1) w
    let n := (l+t+1)+1
    have dp : p.natDegree=n := wordOf_degree _ _; have dq : q.natDegree=n := wordOf_degree _ _
    obtain ⟨pref,tail⟩ := read_tag l (p := p) (q := q) (wordOf_good ..) (wordOf_good ..) (congrArg Prod.fst eq)
    rw [dp,dq] at pref
    have high := twist_prefix (p := p) (q := q) (by dsimp only [n]; omega : l≤n) pref
    have mid (i : Fin t) : p.coeff (i.val+2)=q.coeff (i.val+2) := congrArg (fun k=>k.2 i) eq
    have entry (i : Fin (l+t+1)) : p.coeff (i.val+1)=q.coeff (i.val+1) := by
      by_cases z : i.val=0; · rw [z]; exact tail
      by_cases m : i.val≤t
      · have h := mid ⟨i.val-1,by omega⟩; change p.coeff (i.val-1+2)=q.coeff (i.val-1+2) at h; rwa [show i.val-1+2=i.val+1 by omega] at h
      · have bound : n-(i.val+1)≤l := by dsimp only [n]; omega
        have H := high _ bound; rw [show n-(n-(i.val+1))=i.val+1 by dsimp only [n]; omega] at H; exact H
    funext i; simpa only [p,q,wordOf_coeff,if_neg i.isLt.ne,dif_pos i.isLt] using entry i
  · have e : Fintype.card (Class l)=(2^l)*2 := by change Fintype.card (Additive (JetRing l)ˣ × Bit)=_; rw [Fintype.card_prod]; rw [Fintype.card_congr (Additive.toMul : Additive (JetRing l)ˣ ≃ (JetRing l)ˣ),jet_card,ZMod.card]
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,e,ZMod.card,Bit,pow_add,pow_one]; ring

/-- All binary reciprocal jet classes with both choices of the linear
coefficient have exactly the same number of preimages in each large degree. -/
lemma clock_uniform (l : ℕ) (χ : AddChar (Class l) ℂ) (ne : χ≠0) (n : ℕ) (large : l+2≤n) : ∑ p∈layer n,χ ((clockCode l).tag p)=0 := by
  let t := n-(l+2); have d : n=(l+t+1)+1 := by dsimp [t]; omega
  let e := Equiv.ofBijective (encode l t) (encode_bijective l t)
  rw [d,←wordOf_layer,sum_image (fun _ _ _ _ h=>wordOf_inj _ h)]
  calc _ = ∑ p : Class l × (Fin t → Bit),χ p.1 := Fintype.sum_equiv e _ _ (fun _=>rfl)
       _ = 0 := by simp only [Fintype.sum_prod_type,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,(AddChar.sum_eq_zero_iff_ne_zero).mpr ne,mul_zero]

/-- Arbitrarily large monic self-reciprocal irreducibles in characteristic two,
with *arbitrary* prescribed l interior coefficients at either end. -/
theorem reciprocal_prime (l N : ℕ) (v : Fin l → Bit) : ∃ n : ℕ, N<n ∧ ∃ q : Poly,q.Monic ∧ q.natDegree=2*n ∧ q.reverse=q ∧ Irreducible q ∧ q.coeff 0=1 ∧ ∀ i : Fin l,q.coeff (i.val+1)=v i := by
  let g : Class l := (Additive.ofMul (encodeJet l v),1)
  obtain ⟨p,pr,hp,deg,eq⟩ := (clockCode l).exists_prime_above (l+2) (clock_uniform l) g N
  change clockTag l p=g at eq; rw [clockTag,dif_pos hp] at eq
  have c1 : p.coeff 1=1 := congrArg Prod.snd eq
  let q := twist p.natDegree p; have m := monic_binary (good_ne hp)
  obtain ⟨qm,qd,qr⟩ := twist_monic p m
  refine ⟨p.natDegree,deg,q,qm,qd,qr,twist_irreducible m pr hp c1,twist_good hp,?_⟩
  have j := congrArg (fun x : Class l=>(x.1.toMul:JetRing l)) eq
  change (jet l q (twist_good hp):JetRing l)=(jet l (jetBits l v) (jetBits_good l v):JetRing l) at j
  rw [jet_val,jet_val] at j; intro i
  exact ((jet_eq_iff _ _ _).mp j (i.val+1) i.isLt).trans (jetBits_coeff l v i)

end SynchronousBinary.Six.Word
