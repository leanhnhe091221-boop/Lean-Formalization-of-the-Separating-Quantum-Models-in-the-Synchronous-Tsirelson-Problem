import SynchronousBinary.Six.Analysis.SixIntegerWord
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-! Elementary sign tests at positive and negative reciprocal radii. Only the
specified end mask is used; the arbitrary binary interior is bounded uniformly. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word
open Finset Polynomial Set
open scoped Polynomial Classical

def packet (s : Finset ℕ) (x : ℝ) := ∑ j∈s,x^j
lemma signed_eval (s : Finset ℕ) (D : ℕ) (x : ℝ) : ((signedWord D s).map (Int.castRingHom ℝ)).eval x=1+x^D-packet s x := by rw [←eval₂_eq_eval_map]; simp [signedWord,binary,packet,eval₂_finsetSum]

private lemma finite_geom (s : Finset ℕ) {t : ℝ} (p : 0≤t) (u : t≤1) {h : ℕ} (dec : t^h≤1/2) : (∑ j∈s,t^j)≤2*h := by
  let N := s.sup id+1
  have full (k : ℕ) : ∑ j∈range k,t^j≤k := by
    calc _ ≤ ∑ _j∈range k,(1:ℝ) := sum_le_sum (fun j _=>pow_le_one₀ p u)
         _ = _ := by simp
  have h0 := mul_neg_geom_sum t h; have n0 := mul_neg_geom_sum t N
  have bd := mul_le_mul_of_nonneg_left (full h) (sub_nonneg.mpr u)
  have nn : 0<1-t := by
    by_contra! ht
    have e : t=1 := by linarith
    norm_num [e] at dec
  have small : s⊆range N := fun j hj=>mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
  apply (sum_le_sum_of_subset_of_nonneg small (fun j _ _=>pow_nonneg p j)).trans
  apply le_of_mul_le_mul_left (a := 1-t) _ nn; rw [n0]; nlinarith only [h0,dec,bd,pow_nonneg p N]

lemma packet_tail (s : Finset ℕ) {t : ℝ} (p : 0≤t) (u : t≤1) {h l : ℕ} (dec : t^h≤1/2) (lo : ∀ j∈s,l≤j) :
    packet s t≤2*h*t^l := by
  let z := s.image (·-l); have re : packet s t=t^l*∑ j∈z,t^j := by
    dsimp only [z]; rw [sum_image (fun i hi j hj eq=>by have := lo i hi; have := lo j hj; omega),mul_sum]
    exact sum_congr rfl (fun i hi=>by rw [←pow_add,Nat.add_sub_cancel' (lo i hi)])
  rw [re,mul_comm (2*(h:ℝ))]; exact mul_le_mul_of_nonneg_left (finite_geom z p u dec) (pow_nonneg p l)

lemma packet_sample (s : Finset ℕ) {t : ℝ} (p : 0≤t) (u : t≤1) (f : ℕ → ℕ) (inj : Function.Injective f) (n l : ℕ)
    (b : ∀ j<n,f j∈s ∧ f j≤l) : (n:ℝ)*t^l≤packet s t := by
  let z := (range n).image f
  have small : z⊆s := by rintro j hj; obtain ⟨i,hi,rfl⟩ := mem_image.mp hj; exact (b i (mem_range.mp hi)).1
  calc _ = ∑ _i∈range n,t^l := by simp
       _ ≤ ∑ i∈range n,t^(f i) := sum_le_sum (fun i hi=>pow_le_pow_of_le_one p u (b i (mem_range.mp hi)).2)
       _ = ∑ j∈z,t^j := by dsimp only [z]; rw [sum_image inj.injOn]
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg small (fun i _ _=>pow_nonneg p i)

private lemma split_packet (s : Finset ℕ) (t : ℝ) : packet s (-t)=packet (s.filter Even) t-packet (s.filter (¬Even ·)) t := by
  rw [packet,←sum_filter_add_sum_filter_not s Even]; unfold packet
  rw [sub_eq_add_neg,←sum_neg_distrib]; congr 1
  · exact sum_congr rfl (fun i hi=>(mem_filter.mp hi).2.neg_pow _)
  · exact sum_congr rfl (fun i hi=>(Nat.not_even_iff_odd.mp (mem_filter.mp hi).2).neg_pow _)

/-- For the end mask b=40h, the full interval tests the positive branch and
the short even interval tests the negative branch. -/
theorem root_tests (n h : ℕ) (s : Finset ℕ) (pos : ∀ i : ℕ, i ∈ s → 0 < i) (localMask : ∀ k : ℕ, 0 < k → k≤8*(40*h) → (k∈s ↔ mask (40*h) k))
    {t u : ℝ} (u0 : 0<u) (ut : u<t) (t1 : t<1) (th : t^h≤1/2) (uh : u^h≤1/2)
    (left : 2<(20*h:ℕ)*t^(60*h)) (negative : 2+(2*(h:ℝ))*t^(40*h)<(5*h:ℕ)*t^(30*h)) (right : (2*(h:ℝ))*u^(20*h)<1) :
    let F := (signedWord (2*n) s).map (Int.castRingHom ℝ)
    (∃ z∈Ioo u t,F.eval z=0) ∧ ∃ z∈Ioo (-t) (-u),F.eval z=0 := by
  let F := (signedWord (2*n) s).map (Int.castRingHom ℝ)
  have t0 := u0.trans ut; have u1 := ut.trans t1
  have mask' (k : ℕ) : mask (40*h) k ↔ (20*h≤k ∧ k≤30*h ∧ Even k) ∨ (40*h≤k ∧ k≤80*h) ∨ k=160*h ∨ k=280*h := by
    simp only [mask,show 40*h/2=20*h by omega,show 3*(40*h)/4=30*h by omega,show 2*(40*h)=80*h by omega,show 4*(40*h)=160*h by omega,show 7*(40*h)=280*h by omega]
  have hpos : 0<h := by
    by_contra! hh
    have e : h=0 := by omega
    norm_num [e] at left
  have lo (k) (mem : k∈s) : 20*h≤k := by by_contra! lt; have h := (mask' k).mp ((localMask k (pos k mem) (by omega)).mp mem); rcases h with h|h|h|h <;> omega
  have oddlo (i) (mem : i∈s.filter (¬Even ·)) : 40*h ≤ i := by
    obtain ⟨is,ne⟩ := mem_filter.mp mem; by_contra! lt; have h := (mask' i).mp ((localMask i (pos i is) (by omega)).mp is); rcases h with h|h|h|h
    · exact ne h.2.2
    all_goals omega
  have evenlo := packet_sample (s.filter Even) t0.le t1.le (fun i=>20*h+2*i) (fun a b e=>by dsimp at e; omega) (5*h) (30*h) (fun i hi=>by
    have ev : Even (20*h+2*i) := ⟨10*h+i,by omega⟩
    exact ⟨mem_filter.mpr ⟨(localMask _ (by omega) (by omega)).mpr ((mask' _).mpr (Or.inl ⟨by omega,by omega,ev⟩)),ev⟩,by omega⟩)
  have negsum := packet_tail (s.filter (¬Even ·)) t0.le t1.le th oddlo
  have pl := packet_sample s t0.le t1.le (fun i=>40*h+i) (fun _ _=>Nat.add_left_cancel) (20*h) (60*h) (fun i hi=>by
    exact ⟨(localMask _ (by omega) (by omega)).mpr ((mask' _).mpr (Or.inr (Or.inl ⟨by omega,by omega⟩))),by omega⟩)
  have tail := packet_tail s u0.le u1.le uh lo
  have tN := pow_le_one₀ t0.le t1.le (n := 2*n)
  have powneg (z : ℝ) : (-z)^(2*n)=z^(2*n) := (even_two_mul n).neg_pow _
  have fl : F.eval t<0 := by rw [show F=_ from rfl,signed_eval]; linarith only [left,pl,tN]
  have fr : 0<F.eval u := by rw [show F=_ from rfl,signed_eval]; linarith only [tail,right,pow_nonneg u0.le (2*n)]
  have nl : F.eval (-t)<0 := by rw [show F=_ from rfl,signed_eval,powneg,split_packet]; linarith only [evenlo,negsum,negative,tN]
  have nr : 0<F.eval (-u) := by
    have absle : |packet s (-u)|≤packet s u := (Finset.abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl (fun i _=>by rw [abs_pow,abs_neg,abs_of_nonneg u0.le]))
    rw [show F=_ from rfl,signed_eval,powneg]; linarith only [(le_abs_self _).trans absle,tail,right,pow_nonneg u0.le (2*n)]
  obtain ⟨x,⟨lx,rx⟩,zx⟩ := intermediate_value_Icc' ut.le F.continuousOn (show 0∈Icc (F.eval t) (F.eval u) from ⟨fl.le,fr.le⟩)
  obtain ⟨y,⟨ly,ry⟩,zy⟩ := intermediate_value_Icc (neg_le_neg ut.le) F.continuousOn (show 0∈Icc (F.eval (-t)) (F.eval (-u)) from ⟨nl.le,nr.le⟩)
  refine ⟨⟨x,⟨lt_of_le_of_ne lx (fun e=>by subst x; linarith),lt_of_le_of_ne rx (fun e=>by subst x; linarith)⟩,zx⟩,
    y,⟨lt_of_le_of_ne ly (fun e=>by rw [←e] at zy; linarith),lt_of_le_of_ne ry (fun e=>by rw [e] at zy; linarith)⟩,zy⟩

end SynchronousBinary.Six.Word
