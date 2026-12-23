import SynchronousBinary.Six.Analysis.SixPreparedClock

/-! Actual six-row tests from interleaved scalar data and two arbitrary PVMs.
The two families can be noncommuting. There is no spectral-recovery or
residue-separation premise. The lower bias may be made smaller than any δ>0. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
noncomputable section
namespace SynchronousBinary.Six.Word
open Front MatrixAnalysis Filter Finset
open scoped CStarAlgebra ComplexOrder Classical

/-- Geometric comparison for the five source projections belonging to this
specific prepared path. Both occurrence projections and the dominating pencil
belong to one matrix tracial ultraproduct. -/
def MatrixReadout {N : FiniteModel} {K : ℕ} {γ r d : ℝ} (P : Prepared N K γ r d) (v u a b c : ℝ) : Prop :=
  let I := Fin (K-1); let α := (Fintype.card (Site I):ℝ)⁻¹; let J := Fin (Fintype.card (Option I))
  ∃ (A : FiniteModel) (φ : Matrix (Site I) (Site I) (Coeff N) →⋆ₐ[ℂ] Coeff A) (S : SourceClock φ P.π P.x P.bit γ r d),
    (∀ z,(A.trace (φ z)).re=ampTrace N.trace z) ∧
    ∃ (k : ℕ → ℕ) (hk : ∀ n,0<k n) (U : Ultrafilter ℕ), (U : Filter ℕ)≤atTop ∧
    ∃ G : Geometry (matrixVonNeumannAlgebra k hk U) (matrixFinitePositiveTrace k hk U) γ r d α,
      Rows.Observed S.G G ∧ Commute G.D G.S.B ∧
      (∃ (p : S.G.Phases J) (q : G.Phases J), ∀ i : J,p.q i=S.G.orbit i.val ∧ q.q i=G.orbit i.val) ∧
      S.G.trace (S.G.pathPencil (v*u) a b c)⁺≤G.trace (G.pathPencil (v*u) a b c)⁺

namespace AlgebraicWord
variable {m N : ℕ} (W : AlgebraicWord m N)

/-- The tested tuple is tied to the two specified PVMs, their reference labels,
the seam, the two word families and the bias bound. -/
def Realized {I J : Type} [Fintype I] [Fintype J] {A : FiniteModel} (F : Resolution I (Coeff A)) (E : Resolution J (Coeff A)) (i₀ : I) (j₀ : J)
    (r : J → Finset ℕ) (l : I → Finset ℕ) (mask : Finset ℕ) (c u H n : ℕ) (δ : ℝ) : Prop :=
    let k := W.rounds n; let K := 8*k; let s := fun i j=>eightRows (r j) (l i) (slide (range H) u) mask
    let y := W.start k (s i₀ j₀)
    ∃ (a : ℕ) (M d : ℝ), 0<a ∧ 8*u≤a ∧ a≤K ∧ 1<M ∧ 9/2≤(W.α-1)*M ∧ 0<d ∧ d<1 ∧ d≤δ ∧
    ∃ (g : Gluing I J W.gamma M) (P : Prepared A K W.gamma M⁻¹ d),
      g.c=8*c ∧ (∀ i j t,g.Y i j t=backwards (pack (s i j)) W.gamma y t) ∧ (∀ i j t,g.b i j t=if t∈pack (s i j) then 1 else 0) ∧
      (∀ i j,g.Y i j a=M) ∧ (∀ i j t,t≤K → 0 < g.Y i j t ∧ g.Y i j t≤M) ∧
      (∀ o,level P.x o=g.X F E i₀ j₀ ((P.index o).val+1)) ∧ (∀ o,P.bit o=g.B F E i₀ j₀ (P.index o).val) ∧ (P.index none).val+1=a ∧
      ∀ v a' b' c' : ℝ,0<v → v<1 → v≠1/2 → MatrixReadout P v (-(v*(1-v))*W.gamma⁻¹/d) a' b' c'

theorem packed_pvm_test (eq : qa (Fin 6)=qc (Fin 6)) (hm : 2≤m) {I J : Type} [Fintype I] [Fintype J]
    (A : FiniteModel) (F : Resolution I (Coeff A)) (E : Resolution J (Coeff A)) (i₀ : I) (j₀ : J)
    (r : J → Finset ℕ) (l : I → Finset ℕ) (mask : Finset ℕ) (c u H n : ℕ) (up : 0<u)
    (early : ∀ j,r j⊆range c) (cu : c≤u) (left : ∀ i,∀ a∈l i,c≤a ∧ a<u)
    (maskIn : mask⊆range (W.rounds n)) (len : 2*m^120≤H) (len' : H≤2*W.n) (gap : u+H+4*m^120≤W.rounds n)
    (rv : ∀ j,packet (r j) W.α=packet (r j₀) W.α) (lv : ∀ i,packet (l i) W.α=packet (l i₀) W.α) (δ : ℝ) (δ0 : 0<δ) :
    W.Realized F E i₀ j₀ r l mask c u H n δ := by
  let k := W.rounds n; let K := 8*k; let s := fun i j=>eightRows (r j) (l i) (slide (range H) u) mask; let z := W.gamma; let y := W.start k (s i₀ j₀)
  have kp : 0<k := mul_pos W.redOrder_pos (pow_pos (by decide) _); have Kp : 2≤K := by dsimp [K]; omega
  have zp := zero_lt_one.trans W.gamma_spec.1
  have eu : ∀ i,l i⊆range u := fun i a ha=>mem_range.mpr (left i a ha).2
  have ru : ∀ j,r j⊆range u := fun j=>(early j).trans (range_mono cu)
  have common := W.common_peak hm (J := I×J) (fun j=>r j.2) (fun i=>l i.1) (i₀,j₀) mask u H n (fun ij=>⟨ru _,eu _⟩) maskIn len len' gap (fun i j=>⟨(rv _).trans (rv _).symm,(lv _).trans (lv _).symm⟩)
  obtain ⟨a,M,la,ra,m1,scale,root,bounds,sep⟩ := common
  have ap : 0<a := by omega
  let g : Gluing I J z M := ⟨fun i j=>backwards (pack (s i j)) z y,fun i j t=>if t∈pack (s i j) then 1 else 0,8*c,
    fun i j t=>by split_ifs <;> simp,fun i j t=>backwards_step (pack (s i j)) zp.ne' y t,
    fun i j i' j'=>seam r l (slide (range H) u) mask c early (fun i a h=>(left i a h).1) (fun j j'=>by rw [show z^8=W.α from W.gamma_spec.2.1]; exact (rv j).trans (rv j').symm) i i' j j'⟩
  have sub (i j) : pack (s i j)⊆range K := by
    intro e he; obtain ⟨t,_,ht⟩ := mem_biUnion.mp he; obtain ⟨b,hb,eq⟩ := mem_image.mp ht
    have bk : b<k := by
      change b∈eightRows (r j) (l i) _ mask t at hb
      by_cases tg : t=7; · rw [eightRows,if_pos tg] at hb; have := mem_range.mp (ru j hb); change _≤k at gap; omega
      by_cases tl : t=6; · rw [eightRows,if_neg tg,if_pos tl] at hb; have := mem_range.mp (eu i hb); change _≤k at gap; omega
      by_cases tm : t=0; · rw [eightRows,if_neg tg,if_neg tl,if_pos tm] at hb; exact mem_range.mp (maskIn hb)
      rw [eightRows,if_neg tg,if_neg tl,if_neg tm] at hb; obtain ⟨d,hd,rfl⟩ := mem_slide.mp hb; have := mem_range.mp hd; change _≤k at gap; omega
    change 8*b+t.val=e at eq; rw [mem_range]; dsimp [K]; omega
  have full (i j) : (z^K-1)*y=packet (pack (s i j)) z := by
    have e : packet (pack (s i j)) z=packet (pack (s i₀ j₀)) z := by
      apply W.lane_values.mpr; intro h; by_cases e : h=7; · subst h; exact rv _
      by_cases l' : h=6; · subst h; exact lv _
      simp [s,eightRows,e,l']
    rw [e]; change (W.gamma^(8*k)-1)*W.start k _=_; rw [pow_mul,W.gamma_spec.2.1,start,mul_comm (W.α^k-1),div_mul_cancel₀ _ (sub_ne_zero.mpr (one_lt_pow₀ W.gt_one kp.ne').ne')]
  have init (i j) : g.Y i j 0=y := backwards_zero ..
  have close (i j) : g.Y i j K=g.Y i j 0 := (backwards_end _ _ _ _ zp.ne' (sub i j) (full i j)).trans (init i j).symm
  obtain ⟨d,d0,d1,δd,P,id,dig,idx⟩ := g.prepare F E i₀ j₀ (by omega : 0<K) ap ra m1 (fun i j t le=>bounds (i,j) t le) (fun i j=>root (i,j)) close y init δ δ0
  refine ⟨a,M,d,ap,la,ra,m1,scale,d0,d1,δd,g,P,rfl,fun _ _ _=>rfl,fun _ _ _=>rfl,fun i j=>root (i,j),fun i j t h=>bounds (i,j) t h,id,dig,idx,?_⟩
  intro v a b c vp v1 half
  let H := Fintype.card (Option (Fin (K-1)))
  have card : H=K := by simp only [H,Fintype.card_option,Fintype.card_fin]; omega
  let _ : Nonempty (Fin (K-1)) := ⟨⟨0,by omega⟩⟩
  apply recovered_clock_test eq A P.π P.x P.bit P.pos P.finite P.proj P.comm z M⁻¹ d v _ a b c W.gamma_spec.1 (inv_pos.mpr (zero_lt_one.trans m1)) (inv_lt_one_of_one_lt₀ m1) d0 d1 P.range P.recursion vp v1 half (div_mul_cancel₀ _ d0.ne') (valueRing z) (value_X z)
  intro i j ne t mt e; let I' : Fin K := ⟨i.val,lt_of_lt_of_eq i.isLt card⟩; let J' : Fin K := ⟨j.val,lt_of_lt_of_eq j.isLt card⟩
  exact sep I' J' (fun h=>ne (Fin.ext (congrArg (fun t : Fin K=>t.val) h))) t mt e
end AlgebraicWord
end SynchronousBinary.Six.Word
