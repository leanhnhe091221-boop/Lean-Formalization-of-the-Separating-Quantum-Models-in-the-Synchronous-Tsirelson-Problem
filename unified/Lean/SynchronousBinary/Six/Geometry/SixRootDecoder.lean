import SynchronousBinary.Six.Analysis.SixCyclicWords
import SynchronousBinary.Six.Analysis.SixGraphWords

/-! Decode after rotating to a safe root. A candidate may use any bits of
the period; *only the reference sparse lanes* are known not to wrap. The
translation of a competing ordinary word is allowed arbitrary Laurent exponents. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Six.Word
open Finset
open scoped Classical

lemma integral_slide (s : Finset ℕ) (d : ℕ) : integral (slide s d)=translate d (integral s) := by
  unfold integral slide translate; rw [image_image,image_image]; apply image_congr; intro i _; change ((d+i:ℕ):ℤ)=d+i; exact Nat.cast_add ..

private lemma lifted_select {x : ℝ} (nz : x≠0) {I : Type*} (code : I → Finset ℕ) (ref : I)
    (cl : ∀ b : Finset ℤ,laurent b x=packet (code ref) x → ∃ i,b=integral (code i)) {b : Finset ℕ} (d : ℕ)
    (eq : packet b x=packet (slide (code ref) d) x) : ∃ i,b=slide (code i) d := by
  let t := translate (-(d:ℤ)) (integral b)
  have e : laurent t x=packet (code ref) x := by
    rw [show t=_ from rfl,translate_value _ _ nz,laurent_integral,eq,packet_slide,zpow_neg,zpow_natCast,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ nz),one_mul]
  obtain ⟨i,hi⟩ := cl t e; refine ⟨i,integral_inj ?_⟩; rw [integral_slide,←hi,show t=_ from rfl,translate_add,add_neg_cancel,translate_zero]

namespace AlgebraicWord
variable {m N : ℕ} (W : AlgebraicWord m N)

/-- Scalar graph words of root weight (not round-boundary weight) select
exactly one permitted word on each active side and no spurious mask/pulse bits. -/
theorem decoded_at_cut (hm : 2≤m) (bigD : (32*m^120)^2≤W.n) {S T : Finset ℕ} {J P : ℕ} (LL : Layout W.s S (m^120) J (2*W.n)) (RR : Layout W.s T (m^120) P (2*W.n))
    (sSize : 2*S.card+2≤m) (tSize : 2*T.card+2≤m) (i₀ : S) (j₀ : T) (axis k a : ℕ) (big : 2*W.n+J≤axis) (ak : a≤8*k)
    (pulse omitBits : Finset ℕ) (short : ∀ Z∈({pulse,omitBits}:Finset (Finset ℕ)),∃ e : ℕ,∀ i∈Z,e ≤ i ∧ i ≤ e+W.n)
    (omitIn : omitBits⊆range k) (earlyOmit : ∀ t∈omitBits,8*t<a)
    (b : Finset ℕ) (bsub : b⊆range (8*k)) :
    let R := allowed W.s T (m^120) P (2*W.n); let L := fun i=>backwardsWord axis (allowed W.s S (m^120) J (2*W.n) i)
    let sched := fun (i : S) (j : T)=>eightRows (R j.val) (L i.val) pulse (range k\omitBits)
    (∀ (i : S) (j : T) t, t≠0 → ∀ v∈sched i j t,8*v+t.val<a) →
    packet b W.gamma=packet (spin (8*k) a (pack (sched i₀ j₀))) W.gamma → ∃ (i : S) (j : T),b=spin (8*k) a (pack (sched i j)) := by
  let R (j : T) := allowed W.s T (m^120) P (2*W.n) j.val; let A (i : S) := allowed W.s S (m^120) J (2*W.n) i.val; let L i := backwardsWord axis (A i)
  let s (i : S) (j : T) := eightRows (R j) (L i) pulse (range k\omitBits)
  let rot (i : S) (j : T) := spin (8*k) a (pack (s i j)); let d := 8*k-a; let f := laneTurn d
  dsimp only; intro early eq
  have sub (i j) (t : Fin 8) : s i j t⊆range k := by
    by_cases z : t=0; · subst t; exact sdiff_subset
    intro v mem; have h := early i j t z v mem; apply mem_range.mpr; omega
  have rotSub (i j) : rot i j⊆range (8*k) := spin_sub (fun e mem=>by obtain ⟨t,_,h⟩ := mem_biUnion.mp mem; obtain ⟨v,m,rfl⟩ := mem_image.mp h; have k := mem_range.mp (sub i j t m); apply mem_range.mpr; omega) ak
  have sparse (i j) (t : Fin 8) (z : t≠0) : unpack (rot i j) (f t)=slide (s i j t) (carry d t) := early_lane ak _ (sub i j) t (early i j t z)
  have hole (i j) : range k\unpack (rot i j) (f 0)=slide omitBits (carry d 0) := holes_lane ak _ (sub i j) 0 omitBits rfl omitIn (by simpa using earlyOmit)
  have equal := W.lane_values (s := unpack b) (t := unpack (rot i₀ j₀)) |>.mp (by simpa only [pack_unpack] using eq)
  have nz := (zero_lt_one.trans W.gt_one).ne'
  have selectR (w : Finset ℤ) (e : laurent w W.α=packet (R j₀) W.α) : ∃ j,w=integral (R j) := by
    have value := (W.classify hm RR tSize (integral (R j₀))).mpr ⟨j₀.val,j₀.property,rfl⟩
    obtain ⟨j,hj,eq⟩ := (W.classify hm RR tSize w).mp (e.trans ((laurent_integral ..).symm.trans value)); exact ⟨⟨j,hj⟩,eq⟩
  have selectL (w : Finset ℤ) (e : laurent w W.α=packet (L i₀) W.α) : ∃ i,w=integral (L i) := by
    have back (i : S) : integral (L i)=reflectWord axis (integral (A i)) := reverse_integral axis (A i) (fun _ h=>(LL.word_cap i.property h).trans big)
    rw [←laurent_integral,back] at e
    have rev := (W.reflection_eq axis w (reflectWord axis (integral (A i₀)))).mpr e; rw [reflect_twice] at rev
    have value := (W.classify hm LL sSize (integral (A i₀))).mpr ⟨i₀.val,i₀.property,rfl⟩
    obtain ⟨i,hi,eq⟩ := (W.classify hm LL sSize _).mp (rev.trans value)
    refine ⟨⟨i,hi⟩,?_⟩; rw [back,show integral (A ⟨i,hi⟩)=_ from eq.symm,reflect_twice]
  have get (t : Fin 8) (z : t≠0) := (equal (f t)).trans (congrArg (packet · W.α) (sparse i₀ j₀ t z))
  obtain ⟨j,jv⟩ := lifted_select nz R j₀ selectR (carry d 7) (get 7 (by decide))
  obtain ⟨i,iv⟩ := lifted_select nz L i₀ selectL (carry d 6) (get 6 (by decide))
  have rigid (Z : Finset ℕ) (hZ : Z∈({pulse,omitBits}:Finset _)) (v : Finset ℕ) (c : ℕ) (value : packet v W.α=packet (slide Z c) W.α) : v=slide Z c := by
    obtain ⟨g,bd⟩ := short Z hZ; apply W.rigid_window hm bigD _ (a := c+g) _ v value; intro x m; obtain ⟨j,hj,rfl⟩ := mem_slide.mp m; have sy := bd _ hj; omega
  refine ⟨i,j,(pack_unpack b).symm.trans ((congrArg pack (funext (fun t=>?_))).trans (pack_unpack (rot i j)))⟩
  obtain ⟨t,rfl⟩ := Finite.surjective_of_injective (laneTurn_inj d) t
  by_cases z : t=0
  · subst t; have comp (v : Finset ℕ) (h : v⊆range k) : packet (range k\v) W.α+packet v W.α=packet (range k) W.α := sum_sdiff h
    have e := comp _ (subset_unpack bsub (f 0)); rw [equal] at e
    have other := comp _ (subset_unpack (rotSub i₀ j₀) (f 0)); rw [hole] at other
    have selected := rigid omitBits (by simp) _ _ (add_right_cancel (e.trans other.symm))
    have holes := selected.trans (hole i j).symm
    change unpack b (f 0)=unpack (rot i j) (f 0)
    ext n; by_cases v : n∈range k
    · have h := Finset.ext_iff.mp holes n; simpa only [mem_sdiff,v,true_and,not_iff_not] using h
    · exact iff_of_false (fun h=>v (subset_unpack bsub _ h)) (fun h=>v (subset_unpack (rotSub i j) _ h))
  rw [sparse i j t z]; by_cases r7 : t=7; · subst t; exact jv
  by_cases l6 : t=6; · subst t; exact iv
  have ep (p : S) (q : T) : s p q t=pulse := by simp only [s,eightRows,if_neg r7,if_neg l6,if_neg z]
  rw [ep]; apply rigid pulse (by simp); exact (ep i₀ j₀) ▸ get t z
end AlgebraicWord
end SynchronousBinary.Six.Word
