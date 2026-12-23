import SynchronousBinary.Six.Clocks.SixWindowPartition

/-! Coordinates and scores of the named mask windows. This is equality of
the *whole-period* score with the sum over named windows, not a bound on an
a priori selected submatrix. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word.Atlas.WindowPlan
open Finset Real Front SynchronousBinary.Six.Path BlockTrace Cuts
open scoped Real CStarAlgebra ComplexOrder Classical
variable {m N : ℕ} {W : AlgebraicWord m N} {S T : Finset ℕ} {A : Atlas W S T} {a o : ℕ} (P : A.WindowPlan a o) (ak : a≤A.K)

def site (w : P.windows) := (P.gap ak w).site (endpoints (A.deadMask a))
lemma site_position (w : P.windows) (i : Fin (P.gap ak w).len) :
    coordinate o (position A.K a (P.site ak w i).val)=w.val.left+1+i.val := by
  let g := P.gap ak w; let t := P.site ak w i
  have ends := P.gap_ends ak w; have L : g.left.val=P.translate w.val.left := ends.1; have R : g.right.val=P.translate w.val.right := ends.2
  have lb := (P.translate_bounds w le_rfl w.val.proper.le).1; have rb := (P.translate_bounds w w.val.proper.le le_rfl).2
  have val : (t.val:ℤ)=P.translate w.val.left+1+i.val := by change (↑((g.left.val+1).toNat+i.val):ℤ)=_; rw [Int.natCast_add,Int.toNat_of_nonneg (by omega),L]
  have inside := (g.range_iff (endpoints _) t).mp ⟨i,rfl⟩
  change coordinate o (position A.K a t.val)=_; rw [position,if_pos (by omega : t.val<a)]; dsimp only [translate,coordinate] at *; omega

variable (i₀ : S) (j₀ : T) {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (F : Resolution S B) (E : Resolution T B) {M : ℝ} (mp : 0<M) (cap : A.Bounds i₀ j₀ M)
/-- Every term in the sum has an explicit start, length and orientation.
No outside segment contributes, even in a noncommutative tracial algebra. -/
theorem total_score (d θ : ℝ) (h0 : 0≤θ) (hπ : θ≤π/8) (τ : B →L[ℝ] ℝ) (cyc : ∀ x y,τ (x*y)=τ (y*x)) :
    let s := A.actualSite i₀ j₀ F E ak mp cap
    arrayScore τ.toLinearMap (weighted s d θ)=∑ w : P.windows,arrayScore τ.toLinearMap (weighted (fun i=>s (P.site ak w i)) d θ) := by
  let H (g : Gap (closedWalls (A.deadMask a))) := arrayScore τ.toLinearMap (weighted (fun i=>A.actualSite i₀ j₀ F E ak mp cap (g.site (endpoints _) i)) d θ)
  have eq := A.long_only i₀ j₀ F E ak mp cap d θ h0 hπ τ cyc; dsimp only; rw [eq]; change (∑ g∈P.longGaps,H g)=_
  rw [←sum_coe_sort P.longGaps H]; exact ((P.equivalence ak).sum_comp (fun g=>H g.val)).symm

end SynchronousBinary.Six.Word.Atlas.WindowPlan
