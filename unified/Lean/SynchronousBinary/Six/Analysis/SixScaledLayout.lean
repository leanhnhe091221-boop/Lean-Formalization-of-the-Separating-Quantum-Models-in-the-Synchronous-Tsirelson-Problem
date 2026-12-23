import SynchronousBinary.Six.Analysis.SixDiscreteComparison

/-! Choosing disjoint auxiliary windows on both sides simultaneously.
Positive distinct limiting lengths leave a common clearance for the tunable
marginals. A common tail preserves all residues and limiting phases. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
noncomputable section
namespace SynchronousBinary.Six.Word
open Finset Filter Real Set ClockIntegral Walls
open scoped Topology Real Classical
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

private lemma clearance {K : Type} [Fintype K] (a : K→ℝ) : ∃ e : ℝ,0<e ∧ ∀ i j,a i<a j → 4*e≤a j-a i := by
  let S := insert (1:ℝ) (((univ : Finset (K×K)).filter (fun t=>a t.1<a t.2)).image (fun t=>a t.2-a t.1))
  have ne : S.Nonempty := ⟨1,mem_insert_self ..⟩; let z := S.min' ne
  have pos (t) (h : t∈S) : 0<t := by
    rcases mem_insert.mp h with rfl|u
    · norm_num
    · obtain ⟨⟨i,j⟩,m,rfl⟩ := mem_image.mp u; exact sub_pos.mpr (mem_filter.mp m).2
  refine ⟨z/4,div_pos (pos z (S.min'_mem ne)) (by norm_num),?_⟩; intro i j h
  have bound := S.min'_le _ (mem_insert_of_mem (mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)); change z≤a j-a i at bound; linarith

private lemma nat_top {T : ℕ→ℝ} (tp : ∀ n,0<T n) (ht : Tendsto T atTop atTop) {p : ℕ→ℕ} {d : ℝ} (d0 : 0<d) (h : Tendsto (fun n=>(p n:ℝ)/T n) atTop (𝓝 d)) : Tendsto p atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp; simpa only [div_mul_cancel₀ _ (tp _).ne'] using h.pos_mul_atTop d0 ht

private lemma order_windows {K : Type} [Fintype K] (a : K→ℝ) (inj : Function.Injective a) (T : ℕ→ℝ) (tp : ∀ n,0<T n) {e δ : ℝ}
    (gap : ∀ i j,a i<a j → 4*e≤a j-a i) (small : δ<e) (c : ℕ→K→ℕ) (p q : K→ℕ→ℕ)
    (cs : ∀ i,Tendsto (fun n=>(c n i:ℝ)/T n) atTop (𝓝 (a i)))
    (ps : ∀ i,Tendsto (fun n=>(p i n:ℝ)/T n) atTop (𝓝 δ)) (qs : ∀ i,Tendsto (fun n=>(q i n:ℝ)/T n) atTop (𝓝 δ)) :
    ∀ᶠ n in atTop,∀ i j,i≠j → (c n i+p i n+q i n < c n j-(p j n+q j n)) ∨ (c n j+p j n+q j n < c n i-(p i n+q i n)) := by
  have sep (i j) (h : a i<a j) : ∀ᶠ n in atTop,c n i+p i n+q i n<c n j-(p j n+q j n) := by
    have left := ((cs i).add (ps i)).add (qs i); have right := (cs j).sub ((ps j).add (qs j))
    have room : a i+δ+δ<a j-(δ+δ) := by linarith only [gap i j h,small]
    filter_upwards [left.eventually_lt_const (show a i+δ+δ<(a i+δ+δ+(a j-(δ+δ)))/2 by linarith only [room]),right.eventually (lt_mem_nhds (show (a i+δ+δ+(a j-(δ+δ)))/2<a j-(δ+δ) by linarith only [room]))] with n one two
    have s : ((c n i:ℝ)+(p i n:ℝ)+(q i n:ℝ))/T n<((c n j:ℝ)-((p j n:ℝ)+(q j n:ℝ)))/T n := by rw [add_div,add_div,sub_div,add_div]; exact one.trans two
    have t := (div_lt_div_iff_of_pos_right (tp n)).mp s; have z : c n i+p i n+q i n+p j n+q j n<c n j := by exact_mod_cast (show (c n i:ℝ)+p i n+q i n+p j n+q j n<c n j by linarith only [t])
    omega
  apply eventually_all.mpr; intro i; apply eventually_all.mpr; intro j; by_cases ne : i=j
  · exact Eventually.of_forall (fun _ h=>(h ne).elim)
  · rcases lt_or_gt_of_ne (fun h=>ne (inj h)) with h|h
    · exact (sep i j h).mono (fun _ v _=>Or.inl v)
    · exact (sep j i h).mono (fun _ v _=>Or.inr v)

structure Scaled (θ : ℝ) (a α u : I→ℝ) (b β v : J→ℝ) where
  scale : ℕ→ℝ
  pos : ∀ n,0<scale n
  top : Tendsto scale atTop atTop
  l : ℕ→I→ℕ
  r : ℕ→J→ℕ
  lp : ∀ n i,0<l n i
  rp : ∀ n j,0<r n j
  codes : ∀ n,Codes (l n) (r n)
  layout : ∀ n,AuxLayout (l n) (r n)
  llen : ∀ i,Tendsto (fun n=>(l n i:ℝ)/scale n) atTop (𝓝 (a i*sin θ))
  rlen : ∀ j,Tendsto (fun n=>(r n j:ℝ)/scale n) atTop (𝓝 (b j*sin θ))
  lphase : ∀ i,Tendsto (fun n=>cis (-2*θ*l n i)) atTop (𝓝 (cis (α i)))
  rphase : ∀ j,Tendsto (fun n=>cis (-2*θ*r n j)) atTop (𝓝 (cis (β j)))
  lcoeff : ∀ i,Tendsto (fun n=>π*scale n*AuxLayout.excess θ ((layout n).lp i) ((layout n).lq i)) atTop (𝓝 (u i))
  rcoeff : ∀ j,Tendsto (fun n=>π*scale n*AuxLayout.excess θ ((layout n).rp j) ((layout n).rq j)) atTop (𝓝 (v j))

private lemma windows {θ : ℝ} (t0 : 0<θ) (tπ : θ<π/8) (D : DistanceData θ) (a α u : I→ℝ) (b β v : J→ℝ) (ap : ∀ i,0<a i) (bp : ∀ j,0<b j) (ainj : Function.Injective a) (binj : Function.Injective b) :
    Nonempty (Scaled θ a α u b β v) := by
  have sp := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith only [tπ,Real.pi_pos]); let A := fun i=>a i*sin θ; let B := fun j=>b j*sin θ
  have ai : Function.Injective A := fun _ _ h=>ainj ((mul_left_inj' sp.ne').mp h)
  have bi : Function.Injective B := fun _ _ h=>binj ((mul_left_inj' sp.ne').mp h)
  obtain ⟨e,ep,ea⟩ := clearance A; obtain ⟨f,fp,fb⟩ := clearance B
  choose l lr lt ll lx using fun i=>D.length (a i) (α i) 0 (ap i) (by decide)
  choose r rr rt rl rx using fun j=>D.length (b j) (β j) 7 (bp j) (by decide)
  obtain ⟨d,dp,de,aux⟩ := D.marginals (I⊕J) (Sum.elim u v) (lt_min ep fp)
  choose p q res ps qs coeff using fun i : I=>aux (.inl i) 2 6 (by decide) (by decide)
  choose p' q' res' ps' qs' coeff' using fun j : J=>aux (.inr j) 1 7 (by decide) (by decide)
  let L := fun n i=>l i n; let R := fun n j=>r j n
  have sepL := order_windows A ai D.scale D.positive ea (de.trans_le (min_le_left _ _)) L p q ll ps qs
  have sepR := order_windows B bi D.scale D.positive fb (de.trans_le (min_le_right _ _)) R p' q' rl ps' qs'
  have liv := eventually_all.mpr (fun i : I=>(lt i).eventually_gt_atTop 0)
  have auxL := eventually_all.mpr (fun i=>(nat_top D.positive D.diverges dp (ps i)).eventually_gt_atTop 8)
  have auxR := eventually_all.mpr (fun j=>(nat_top D.positive D.diverges dp (ps' j)).eventually_gt_atTop 8)
  obtain ⟨N,hn⟩ := eventually_atTop.mp ((((sepL.and sepR).and liv).and auxL).and auxR)
  let t (n : ℕ) := n+N; have tt : Tendsto t atTop atTop := tendsto_add_atTop_nat N
  have ready n := hn (t n) (by dsimp [t]; omega)
  have inj {K : Type} (g : K→ℕ) (a b : K→ℕ) (h : ∀ i j,i≠j → (g i+a i+b i<g j-(a j+b j)) ∨ (g j+a j+b j<g i-(a i+b i))) : Function.Injective g := by
    intro i j eq; by_contra ne; rcases h i j ne with h|h <;> omega
  have ls (n) := (ready n).1.1.1.1; have rs (n) := (ready n).1.1.1.2
  have L0 n i : 0<L (t n) i := (ready n).1.1.2 i
  have R0 n j : 0<R (t n) j := by have e := rr j (t n); dsimp [R]; omega
  let C n := Classical.choice (codes_exist (L (t n)) (R (t n)) (inj _ _ _ (ls n)) (inj _ _ _ (rs n)) (L0 n) (fun i=>lr i _) (fun j=>rr j _))
  have lq0 i n : 0<q i n := by have e := (res i n).2; omega
  have rq0 j n : 0<q' j n := by have e := (res' j n).2; omega
  let X (n : ℕ) (i : I) : SpatialWindow := ⟨-(L (t n) i:ℤ)-p i (t n),-(L (t n) i:ℤ)+q i (t n),by have h := (ready n).1.2 i; omega,by have e := (res i (t n)).1; have m := lr i (t n); dsimp [L]; omega,by have e := (res i (t n)).2; have m := lr i (t n); dsimp [L]; omega⟩
  let Y (n : ℕ) (j : J) : SpatialWindow := ⟨(R (t n) j:ℤ)-p' j (t n),(R (t n) j:ℤ)+q' j (t n),by have h := (ready n).2 j; omega,by have e := (res' j (t n)).1; have m := rr j (t n); dsimp [R]; omega,by have e := (res' j (t n)).2; have m := rr j (t n); dsimp [R]; omega⟩
  let U (n : ℕ) : AuxLayout (L (t n)) (R (t n)) := ⟨X n,Y n,fun i=>by dsimp [X]; have h := (ready n).1.2 i; have q0 := lq0 i (t n); omega,fun j=>by dsimp [Y]; have h := (ready n).2 j; have q0 := rq0 j (t n); omega,fun i j ne=>by have s := ls n i j ne; dsimp [X]; omega,fun i j ne=>by have s := rs n i j ne; dsimp [Y]; omega,fun i=>by dsimp [X]; have h := (ready n).1.2 i; omega,fun j=>by dsimp [Y]; have h := (ready n).2 j; omega⟩
  refine ⟨⟨fun n=>D.scale (t n),fun _=>D.positive _,D.diverges.comp tt,fun n=>L (t n),fun n=>R (t n),L0,R0,C,U,fun i=>(ll i).comp tt,fun j=>(rl j).comp tt,fun i=>(lx i).comp tt,fun j=>(rx j).comp tt,?_,?_⟩⟩
  · intro i; have one (n) : (U n).lp i=p i (t n) := by dsimp [AuxLayout.lp,U,X]; omega
    have two (n) : (U n).lq i=q i (t n) := by dsimp [AuxLayout.lq,U,X]; omega
    simpa only [one,two,AuxLayout.excess,Function.comp_def,Sum.elim_inl] using (coeff i).comp tt
  · intro j; have one (n) : (U n).rp j=p' j (t n) := by dsimp [AuxLayout.rp,U,Y]; omega
    have two (n) : (U n).rq j=q' j (t n) := by dsimp [AuxLayout.rq,U,Y]; omega
    simpa only [one,two,AuxLayout.excess,Function.comp_def,Sum.elim_inr] using (coeff' j).comp tt

theorem scaled_layout {θ : ℝ} (t0 : 0<θ) (tπ : θ<π/8) (irr : Irrational (θ/π)) (a α u : I→ℝ) (b β v : J→ℝ) (ap : ∀ i,0<a i) (bp : ∀ j,0<b j) (ainj : Function.Injective a) (binj : Function.Injective b) : Nonempty (Scaled θ a α u b β v) :=
  windows t0 tπ (Classical.choice (realize_distances t0 tπ irr)) a α u b β v ap bp ainj binj

end SynchronousBinary.Six.Word
