import SynchronousBinary.Six.Clocks.SixCutGaps

/-! Use exactly the surviving scalar lane-zero bits as cuts. Between two
neighbouring cuts a segment longer than seven implies an actual omitted
mask round. The initial/remainder padding is handled by the physical cut
position, not by supposing the root is itself on the mask lane. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word.Atlas
open Finset Real Front SynchronousBinary.Six.Path BlockTrace Cuts
open scoped Real Classical CStarAlgebra ComplexOrder
variable {m N : ℕ} {W : AlgebraicWord m N} {S T : Finset ℕ} (A : Atlas W S T) (i₀ : S) (j₀ : T)

def deadMask (a : ℕ) := (univ : Finset (Fin A.K)).filter (fun n=>position A.K a n.val%8=0 ∧ position A.K a n.val/8∉A.holes)
lemma deadMask_at {a : ℕ} (ak : a≤A.K) (n : Fin A.K) (dead : n∈A.deadMask a) (i : S) (j : T) : position A.K a n.val∈A.word i j := by
  obtain ⟨lane,keep⟩ := (mem_filter.mp dead).2; let p := position A.K a n.val; let q := p/8
  have eq : 8*q+0=p := by dsimp [q,p]; omega
  have pK := position_lt ak n.isLt; change p<8*A.k at pK
  have mark : q∈A.mask := mem_sdiff.mpr ⟨mem_range.mpr (by dsimp [q]; omega),keep⟩
  have bit := (packed_bit (A.sched i j) (0:Fin 8) q).mpr mark; change 8*q+0∈A.word i j at bit; rwa [eq] at bit

lemma long_meets_hole {a : ℕ} (ak : a≤A.K) (g : Gap (closedWalls (A.deadMask a))) (long : 7<g.len) :
    ∃ n : Fin A.K,g.left.val<(n.val:ℤ) ∧ (n.val:ℤ)<g.right.val ∧ position A.K a n.val%8=0 ∧ position A.K a n.val/8∈A.holes := by
  let b := g.offset; let t := (a+7-b)%8
  -- Use the residue of the site coordinate, avoiding truncated subtraction.
  let j := (a%8+15-b%8)%8
  have tj : j<8 := Nat.mod_lt _ (by decide); have jg : j<g.len := by omega
  let n := g.site (endpoints (A.deadMask a)) ⟨j,jg⟩
  have inside := (g.range_iff (endpoints _) n).mp ⟨⟨j,jg⟩,rfl⟩
  have eq : n.val=b+j := rfl
  have nk := n.isLt; have per : A.K=8*A.k := rfl
  have r : position A.K a n.val%8=0 := by
    have mod : (b+j)%8=(a+7)%8 := by dsimp [j]; omega
    dsimp [position]; split_ifs <;> omega
  refine ⟨n,inside.1,inside.2,r,?_⟩
  by_contra h; have cut : n∈A.deadMask a := mem_filter.mpr ⟨mem_univ _,r,h⟩
  exact g.empty (n.val:ℤ) ((internal _ _).mpr cut) inside

variable {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (F : Resolution S B) (E : Resolution T B) {a : ℕ} {M : ℝ} (ak : a≤A.K) (mp : 0<M) (cap : A.Bounds i₀ j₀ M)
lemma actual_dead (n : Fin A.K) (mem : n∈A.deadMask a) : (A.actualSite i₀ j₀ F E ak mp cap n).keep=0 := by
  let z := position A.K a n.val; have digit := A.actual_digit i₀ j₀ F E ak mp cap n
  have all (i : S) (j : T) : (if z∈A.word i j then (1:ℝ) else 0)=1 := if_pos (A.deadMask_at ak n mem i j)
  change 1-_ = 0; rw [digit]; change 1-(if z<8*A.c then diagonal E (fun j=>if z∈A.word i₀ j then (1:ℝ) else 0) else diagonal F (fun i=>if z∈A.word i j₀ then (1:ℝ) else 0))=0
  simp only [all]; split_ifs <;> rw [diagonal_const,one_smul,sub_self]

/-- The original full-period positive-part score is now a sum *only over*
the long components of the actual period; every one contains a hole. -/
theorem long_only (d θ : ℝ) (h0 : 0≤θ) (hπ : θ≤π/8) (τ : B →L[ℝ] ℝ) (cyc : ∀ x y,τ (x*y)=τ (y*x)) :
    let s := A.actualSite i₀ j₀ F E ak mp cap; let dead := A.deadMask a
    arrayScore τ.toLinearMap (weighted s d θ)=∑ g∈(univ : Finset (Gap (closedWalls dead))).filter (fun g=>7<g.len),arrayScore τ.toLinearMap (weighted (fun j=>s (g.site (endpoints dead) j)) d θ) := by
  let s := A.actualSite i₀ j₀ F E ak mp cap; let dead := A.deadMask a
  have de := at_walls s dead (fun n h=>A.actual_dead i₀ j₀ F E ak mp cap n h) τ cyc d θ
  change arrayScore τ.toLinearMap (weighted s d θ)=_; rw [de]; symm
  apply sum_subset (filter_subset _ _) ; intro g _ notLong
  have short : g.len≤7 := by by_contra! gt; exact notLong (mem_filter.mpr ⟨mem_univ _,gt⟩)
  let v := g.site (endpoints dead); have shift (i j : Fin g.len) (ij : i.val+1=j.val) : (v i).val+1=(v j).val := by change g.offset+i.val+1=g.offset+j.val; omega
  have z := A.actual_short i₀ j₀ F E ak mp cap v shift short (d:=d) h0 hπ
  change (∑ i,τ ((CStarMatrix.ofMatrixStarAlgEquiv : Matrix (Fin g.len) (Fin g.len) B ≃⋆ₐ[ℂ] Block (Fin g.len) B).symm (block (weighted (fun i=>s (v i)) d θ))⁺ i i))=0
  rw [z,map_zero]; simp

end SynchronousBinary.Six.Word.Atlas
