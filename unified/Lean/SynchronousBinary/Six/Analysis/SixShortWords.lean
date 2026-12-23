import SynchronousBinary.Six.Analysis.SixLaurentWords
import SynchronousBinary.Six.Analysis.SixEightLanes

/-! Translation and reflection of binary Laurent words. Short words are rigid;
the two marked families, including the reversed one, may use the very same
algebraic unit. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word
open Finset Polynomial
open scoped Polynomial Classical

def translate (a : ℤ) (s : Finset ℤ) := s.image (a+·)
def reflectWord (a : ℤ) (s : Finset ℤ) := s.image (a-·)
lemma translate_add (a b : ℤ) (s : Finset ℤ) : translate a (translate b s)=translate (a+b) s := by unfold translate; rw [image_image]; apply image_congr; intro i _; dsimp; omega
lemma translate_zero (s : Finset ℤ) : translate 0 s=s := by simp [translate]
lemma reflect_twice (a : ℤ) (s : Finset ℤ) : reflectWord a (reflectWord a s)=s := by simp [reflectWord,image_image]
lemma translate_value (a : ℤ) (s : Finset ℤ) {x : ℝ} (hx : x≠0) : laurent (translate a s) x=x^a*laurent s x := by rw [laurent,translate,sum_image (fun _ _ _ _ eq=>Int.add_left_cancel eq),laurent,mul_sum]; exact sum_congr rfl (fun i _=>zpow_add₀ hx _ _)
lemma reflect_value (a : ℤ) (s : Finset ℤ) {x : ℝ} (hx : x≠0) : laurent (reflectWord a s) x=x^a*laurent s x⁻¹ := by rw [laurent,reflectWord,sum_image (fun i _ j _ eq=>by change a-i=a-j at eq; omega),laurent,mul_sum]; exact sum_congr rfl (fun i _=>by rw [sub_eq_add_neg,zpow_add₀ hx,inv_zpow'])
lemma casts_clear (s : Finset ℤ) (low : ∀ j∈s,0≤j) : integral (clearWord s 0)=s := by
  unfold integral clearWord; rw [image_image]
  have e : (Int.ofNat ∘ fun j : ℤ=>(j+(0:ℕ)).toNat) = fun j=>(j.toNat:ℤ) := by simp [Function.comp_def]
  rw [e]
  ext j; rw [mem_image]; constructor
  · rintro ⟨i,hi,eq⟩; rw [Int.toNat_of_nonneg (low _ hi)] at eq; exact eq ▸ hi
  · intro h; exact ⟨j,h,Int.toNat_of_nonneg (low _ h)⟩
lemma binary_inj : Function.Injective binary := by intro s t eq; ext i; have e := congrArg (fun p : ℤ[X]=>p.coeff i) eq; simp only [binary_coeff] at e; split_ifs at e <;> simp_all

namespace AlgebraicWord
variable {m N : ℕ} (W : AlgebraicWord m N)
lemma laurent_conjugate (s t : Finset ℤ) : laurent s W.α=laurent t W.α ↔ laurent s W.α⁻¹=laurent t W.α⁻¹ := by
  let a := s.sup Int.natAbs+t.sup Int.natAbs
  have lo {w : Finset ℤ} (h : w.sup Int.natAbs≤a) (j : ℤ) (hj : j∈w) : 0≤j+a := by have q : j.natAbs≤w.sup Int.natAbs := le_sup hj; omega
  have lx (x : ℝ) (nz : x≠0) : realValue (binary (clearWord s a)-binary (clearWord t a)) x=0 ↔ laurent s x=laurent t x := by
    rw [realValue,eval₂_sub,sub_eq_zero]; change realValue _ x=realValue _ x ↔ _
    rw [binary_value,binary_value,clear_value _ _ (lo (Nat.le_add_right ..)) nz,clear_value _ _ (lo (Nat.le_add_left ..)) nz,mul_right_inj' (pow_ne_zero _ nz)]
  have p := (zero_lt_one.trans W.gt_one).ne'
  exact (lx _ p).symm.trans ((W.conjugate_value _).trans (lx _ (inv_ne_zero p)))

lemma reflection_eq (a : ℤ) (s t : Finset ℤ) : laurent (reflectWord a s) W.α=laurent (reflectWord a t) W.α ↔ laurent s W.α=laurent t W.α := by
  have p := (zero_lt_one.trans W.gt_one).ne'; rw [reflect_value _ _ p,reflect_value _ _ p,mul_right_inj' (zpow_ne_zero _ p)]; exact (W.laurent_conjugate s t).symm

/-- Any alternative representation of a short word is equal to it, as soon
as the expanded interval has width less than the minimal polynomial degree.
Applies to the pulse and to the *omitted* mask digits before complementation. -/
theorem short_unique (s t : Finset ℤ) {a b : ℤ} {l : ℕ} (range : ∀ i∈s,a ≤ i ∧ i ≤ b)
    (count : (s.card:ℝ)≤W.α^l) (width : b-a+2*(l:ℤ)<(2*W.n:ℕ)) (eq : laurent t W.α=laurent s W.α) : t=s := by
  let x := W.α; have p : 0<x := zero_lt_one.trans W.gt_one; have x1 : 1≤x := W.gt_one.le
  have upper : laurent s x≤x^(b+l) := by
    calc laurent s x ≤ ∑ _i∈s,x^b := sum_le_sum (fun i hi=>zpow_le_zpow_right₀ x1 (range i hi).2)
         _ = (s.card:ℝ)*x^b := by simp
         _ ≤ x^l*x^b := mul_le_mul_of_nonneg_right count (zpow_nonneg p.le _)
         _ = _ := by rw [zpow_add₀ p.ne',zpow_natCast,mul_comm]
  have lower : laurent s x⁻¹≤x^(-a+l) := by
    calc laurent s x⁻¹ ≤ ∑ _i∈s,x^(-a) := sum_le_sum (fun i hi=>by rw [inv_zpow']; exact zpow_le_zpow_right₀ x1 (neg_le_neg (range i hi).1))
         _ = (s.card:ℝ)*x^(-a) := by simp
         _ ≤ x^l*x^(-a) := mul_le_mul_of_nonneg_right count (zpow_nonneg p.le _)
         _ = _ := by rw [zpow_add₀ p.ne',zpow_natCast,mul_comm]
  have bounds (i) (mem : i∈t) : a-l ≤ i ∧ i ≤ b+l := by
    have hu := (single_le_sum (f := fun j=>x^j) (fun j _=>zpow_nonneg p.le j) mem).trans (eq ▸ upper)
    have e := (W.laurent_conjugate t s).mp eq
    have hl := (single_le_sum (f := fun j : ℤ=>x⁻¹^j) (fun j _=>zpow_nonneg (inv_nonneg.mpr p.le) j) mem).trans (e ▸ lower)
    rw [inv_zpow'] at hl; have xg : 1<x := W.gt_one; have lo := (zpow_le_zpow_iff_right₀ xg).mp hl; exact ⟨by omega,(zpow_le_zpow_iff_right₀ xg).mp hu⟩
  let v := (l:ℤ)-a; let Wd := (b-a+2*l).toNat
  have trange {w : Finset ℤ} (wmem : ∀ i∈w,a-l ≤ i ∧ i ≤ b+l) (i) (hi : i∈translate v w) : 0 ≤ i ∧ i ≤ Wd := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi; have bound := wmem j hj; dsimp only [v,Wd]; omega
  have hr := trange bounds; have hs := trange (w := s) (fun i hi=>by have b := range i hi; omega)
  let T := clearWord (translate v t) 0; let S := clearWord (translate v s) 0
  have dv {w : Finset ℤ} (bd : ∀ i∈w,0 ≤ i ∧ i ≤ Wd) : (binary (clearWord w 0)).natDegree≤Wd := binary_degree _ (fun j mem =>by obtain ⟨i,hi,rfl⟩ := mem_image.mp mem; have val := bd i hi; omega)
  have E (w : Finset ℤ) (hw : ∀ i∈translate v w,0 ≤ i ∧ i ≤ Wd) : realValue (binary (clearWord (translate v w) 0)) x=x^v*laurent w x := by rw [binary_value,clear_value _ 0 (fun i hi=>by simpa using (hw i hi).1) p.ne',pow_zero,one_mul,translate_value _ _ p.ne']
  have van : realValue (binary T-binary S) x=0 := by rw [realValue,eval₂_sub,sub_eq_zero]; change realValue (binary T) x=realValue (binary S) x; rw [E t hr,E s hs,eq]
  have dvd := (W.divides_iff _ _ W.positive_root).mpr van
  have zero : binary T-binary S=0 := by by_contra no; have h := natDegree_le_of_dvd dvd no; rw [W.degree_eq] at h; have small := (natDegree_sub_le (binary T) (binary S)).trans (max_le (dv hr) (dv hs)); have big := W.degree_large; dsimp only [Wd] at small; omega
  have e := congrArg integral (binary_inj (sub_eq_zero.mp zero))
  change integral (clearWord (translate v t) 0)=integral (clearWord (translate v s) 0) at e
  rw [casts_clear _ (fun i hi=>(hr i hi).1),casts_clear _ (fun i hi=>(hs i hi).1)] at e
  have e' := congrArg (translate (-v)) e; simpa only [translate_add,neg_add_cancel,translate_zero] using e'

/-- The fixed-length classification data, including the endpoint unit and
the reflected complement bit used for the independent linear marginals. -/
theorem selectable (hm : 2≤m) {S : Finset ℕ} {J : ℕ} (ne : S.Nonempty) (max : ∀ j∈S,j≤J) (room : J<m^120) (size : 2*S.card+2≤m) :
    let h := m^120; let D := 2*W.n; let code := allowed W.s S h J D
    (∀ b : Finset ℤ,laurent b W.α=realValue (marker W.s S h J) W.α ↔ ∃ s∈S,b=integral (code s)) ∧
    ∀ s∈S,(∀ k≤J,(k∈code s ↔ k=s) ∧ (D+k∈code s ↔ k=s)) ∧ ∀ t∈S,(D-160*h+t∈code s ↔ s≠t) := by
  let L := W.layout hm ne max room
  exact ⟨W.classify hm L size,fun _ hs=>⟨L.end_slots hs,fun _ ht=>L.reflected_slot hs ht⟩⟩
end AlgebraicWord
end SynchronousBinary.Six.Word
