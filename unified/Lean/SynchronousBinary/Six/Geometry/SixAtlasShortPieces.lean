import SynchronousBinary.Six.Analysis.SixWeightedShortPath

/-! Short components of the atlas used in `finite_path_comparison`, rather
than of an independently chosen path. The seam and the periodic cut obey
the same level recursion as the other sites. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
noncomputable section
namespace SynchronousBinary.Six.Word.Atlas
open Front SynchronousBinary.Six.Path Flow Finset Real
open scoped Classical CStarAlgebra ComplexOrder MatrixOrder
variable {m N : ℕ} {W : AlgebraicWord m N} {S T : Finset ℕ} (A : Atlas W S T) (i₀ : S) (j₀ : T)

def scalarGluing (M : ℝ) : Gluing S T W.gamma M where
  Y := A.Y i₀ j₀
  b i j n := if n∈A.word i j then 1 else 0
  c := 8*A.c
  zeroOne i j n := by split_ifs <;> simp
  step i j n := backwards_step _ (zero_lt_one.trans W.gamma_spec.1).ne' _ _
  boundary i j i' j' := (A.seam_equal i₀ j₀ i j).trans (A.seam_equal i₀ j₀ i' j').symm

variable {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable (F : Resolution S B) (E : Resolution T B) {a : ℕ} {M : ℝ} (ak : a≤A.K) (mp : 0<M) (cap : A.Bounds i₀ j₀ M)
abbrev actualSite (n : Fin A.K) : SiteData (1:B) := (A.chart i₀ j₀ a M ak mp cap).sites (fullPVM F) (fullPVM E) i₀ j₀ n

lemma actual_bit (n : Fin A.K) : ∀ i,(A.actualSite i₀ j₀ F E ak mp cap n).bit i=0 ∨ (A.actualSite i₀ j₀ F E ak mp cap n).bit i=1 := by
  let C := A.chart i₀ j₀ a M ak mp cap; change ∀ i,(C.sites (fullPVM F) (fullPVM E) i₀ j₀ n).bit i=0 ∨ (C.sites (fullPVM F) (fullPVM E) i₀ j₀ n).bit i=1
  have bits (i : S) (j : T) : C.b i j n=0 ∨ C.b i j n=1 := (A.scalarGluing i₀ j₀ M).zeroOne i j (position A.K a n.val)
  by_cases e : C.side n
  · have site : C.sites (fullPVM F) (fullPVM E) i₀ j₀ n=⟨T,fullPVM E,fun j=>C.x i₀ j n,fun j=>C.b i₀ j n,fun j=>C.lo i₀ j n,fun j=>C.hi i₀ j n⟩ := if_pos e
    exact (congrArg (fun s : SiteData (1:B)=>∀ i,s.bit i=0 ∨ s.bit i=1) site).mpr (fun j=>bits i₀ j)
  · have site : C.sites (fullPVM F) (fullPVM E) i₀ j₀ n=⟨S,fullPVM F,fun i=>C.x i j₀ n,fun i=>C.b i j₀ n,fun i=>C.lo i j₀ n,fun i=>C.hi i j₀ n⟩ := if_neg e
    exact (congrArg (fun s : SiteData (1:B)=>∀ i,s.bit i=0 ∨ s.bit i=1) site).mpr (fun i=>bits i j₀)

lemma actual_level (n : Fin A.K) : (A.actualSite i₀ j₀ F E ak mp cap n).D=(A.scalarGluing i₀ j₀ M).X F E i₀ j₀ (position A.K a n.val+1) := by
  rw [SiteData.D,actualSite,Chart.read_level]; dsimp only [chart,scalarGluing,Gluing.X]; split_ifs <;> first | rfl | omega
lemma actual_digit (n : Fin A.K) : (A.actualSite i₀ j₀ F E ak mp cap n).pvm.field (A.actualSite i₀ j₀ F E ak mp cap n).bit=(A.scalarGluing i₀ j₀ M).B F E i₀ j₀ (position A.K a n.val) := by
  rw [actualSite,Chart.read_digit]; dsimp only [scalarGluing,chart,Gluing.B]; split_ifs <;> rfl

lemma actual_step (i j : Fin A.K) (next : i.val+1=j.val) :
    let s := A.actualSite i₀ j₀ F E ak mp cap
    (s j).D=W.gamma • (s i).D-M⁻¹ • (s i).pvm.field (s i).bit := by
  dsimp only; rw [A.actual_level i₀ j₀ F E ak mp cap,A.actual_level i₀ j₀ F E ak mp cap,A.actual_digit i₀ j₀ F E ak mp cap,←Gluing.step_field]
  let g := A.scalarGluing i₀ j₀ M
  by_cases z : position A.K a j.val+1=position A.K a i.val
  · rw [z]
  · have pair : position A.K a j.val+1=A.K ∧ position A.K a i.val=0 := by dsimp only [position] at *; split_ifs at * <;> omega
    rw [pair.1,pair.2]; have kp : 0<A.k := mul_pos W.redOrder_pos (pow_pos (by decide) _)
    have ends (u : S) (v : T) : A.Y i₀ j₀ u v A.K=A.start i₀ j₀ := backwards_end _ _ _ _ (zero_lt_one.trans W.gamma_spec.1).ne' (A.contained u v).2 (A.closing i₀ j₀ u v)
    have first (u : S) (v : T) : A.Y i₀ j₀ u v 0=A.start i₀ j₀ := backwards_zero ..
    change g.X F E i₀ j₀ A.K=g.X F E i₀ j₀ 0; rw [g.constant F E i₀ j₀ (x:=A.start i₀ j₀) ends,g.constant F E i₀ j₀ (x:=A.start i₀ j₀) first]

/-- This also handles a piece adjacent to the mass-zero root. A cyclic
edge beyond the chosen open chain is not added. -/
theorem actual_short {len : ℕ} (site : Fin len→Fin A.K) (unit : ∀ i j : Fin len,i.val+1=j.val → (site i).val+1=(site j).val)
    (short : len≤7) {d θ : ℝ} (h0 : 0≤θ) (hπ : θ≤π/8) :
    (BlockTrace.block (weighted (fun i=>A.actualSite i₀ j₀ F E ak mp cap (site i)) d θ))⁺=0 :=
  ShortPath.weighted_short _ W.gamma_spec.1.le (fun i=>A.actual_bit i₀ j₀ F E ak mp cap (site i)) (fun i j h=>A.actual_step i₀ j₀ F E ak mp cap _ _ (unit i j h)) h0 hπ short

end SynchronousBinary.Six.Word.Atlas
