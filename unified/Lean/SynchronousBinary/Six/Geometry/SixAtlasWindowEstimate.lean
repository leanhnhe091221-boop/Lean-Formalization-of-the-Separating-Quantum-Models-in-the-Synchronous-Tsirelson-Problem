import SynchronousBinary.Six.Analysis.SixIntervalTrace

/-! The interval replacement bound applied to the actual atlas sites,
with the unnormalized sum over sites. The central bound and the auxiliary
bound have different scales and are not interchanged. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Word.Atlas
open Front SynchronousBinary.Six.Path Coefficient BlockTrace Real
open scoped Real CStarAlgebra ComplexOrder MatrixOrder Classical
variable {m N : ℕ} {W : AlgebraicWord m N} {S T : Finset ℕ} (A : Atlas W S T) (i₀ : S) (j₀ : T)
variable {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (F : Resolution S B) (E : Resolution T B)
variable {a : ℕ} {M : ℝ} (ak : a≤A.K) (mp : 0<M) (cap : A.Bounds i₀ j₀ M)
lemma actual_values (n : Fin A.K) (P : ℝ→Prop) (all : ∀ i j,P (A.Y i₀ j₀ i j (position A.K a n.val+1)/M)) :
    let s := A.actualSite i₀ j₀ F E ak mp cap n; ∀ i,P (s.x i) := by
  let C := A.chart i₀ j₀ a M ak mp cap; change ∀ i,P ((C.sites (fullPVM F) (fullPVM E) i₀ j₀ n).x i)
  have h (i : S) (j : T) : P (C.x i j n) := by change P (M⁻¹*A.Y i₀ j₀ i j (position A.K a n.val+1)); rw [←div_eq_inv_mul]; exact all i j
  by_cases e : C.side n
  · have site : C.sites (fullPVM F) (fullPVM E) i₀ j₀ n=⟨T,fullPVM E,fun j=>C.x i₀ j n,fun j=>C.b i₀ j n,fun j=>C.lo i₀ j n,fun j=>C.hi i₀ j n⟩ := if_pos e
    exact (congrArg (fun s : SiteData (1:B)=>∀ i,P (s.x i)) site).mpr (fun j=>h i₀ j)
  · have site : C.sites (fullPVM F) (fullPVM E) i₀ j₀ n=⟨S,fullPVM F,fun i=>C.x i j₀ n,fun i=>C.b i j₀ n,fun i=>C.lo i j₀ n,fun i=>C.hi i j₀ n⟩ := if_neg e
    exact (congrArg (fun s : SiteData (1:B)=>∀ i,P (s.x i)) site).mpr (fun i=>h i j₀)

/-- Actual chart estimate, usable with either the input model's trace or
`matrixState d` and its exact identification with `mTrace d`. -/
theorem replace_window {len : ℕ} [NeZero len] (site : Fin len→Fin A.K) {w : ℕ} (bands : A.Bands w) {g : Fin 3}
    (inside : ∀ n,A.nearBand g w (position A.K a (site n).val+1)) (root : A.Y i₀ j₀ i₀ j₀ a=M) (sc : 9/2≤(W.α-1)*M)
    (small : levelError m w W.α≤1/2) {d : ℝ} (dp : 0≤d) (θ : ℝ) (τ : B →ₚ[ℂ] ℂ) (cyc : ∀ x y,τ (x*y)=τ (y*x)) (one : τ 1=1) :
    let c := mass (A.Y i₀ j₀ i₀ j₀ (8*A.c)/M); let s := fun n=>A.actualSite i₀ j₀ F E ak mp cap (site n)
    let err := |arrayScore (realPartTrace τ.toLinearMap) (weighted s d θ)/c-arrayScore (realPartTrace τ.toLinearMap) (constantPath s θ)|
    err≤len*(1604*levelError m w W.α+16000*d^2) ∧ ∀ δ : ℕ,(∀ n,position A.K a (site n).val+1≤8*A.c+δ ∧ 8*A.c≤position A.K a (site n).val+1+δ) → err≤len*(3208*δ*(W.α-1)+16000*d^2) := by
  let c := mass (A.Y i₀ j₀ i₀ j₀ (8*A.c)/M); let s := fun n=>A.actualSite i₀ j₀ F E ak mp cap (site n)
  have sn := A.seam_near bands
  obtain ⟨lo,hi,_,_,_⟩ := A.levels_in_bands i₀ j₀ bands ak root cap sc small (i:=i₀) (j:=j₀) sn.1 sn.2
  have cp : 0<c := zero_lt_one.trans_le (mass_range lo hi).1
  let u := levelError m w W.α; have u0 : 0≤u := by dsimp [u,levelError]; positivity [sub_nonneg.mpr W.gt_one.le]
  have atK (n) := position_lt ak (site n).isLt
  have ab (n) (i : S) (j : T) := A.chart_weight_bounds i₀ j₀ bands ak root cap sc small (i:=i) (j:=j) (inside n) (atK n) dp
  let err := |arrayScore (realPartTrace τ.toLinearMap) (weighted s d θ)/c-arrayScore (realPartTrace τ.toLinearMap) (constantPath s θ)|
  have get (μ : ℝ) (mz : 0≤μ) (hyp : ∀ n i j,let x:=A.Y i₀ j₀ i j (position A.K a (site n).val+1)/M; |mass x/c-1|≤μ ∧ |edge x d/c-1|≤μ+8000*d^2) : err≤len*(4*μ+16000*d^2) := by
    have v (n) := A.actual_values i₀ j₀ F E ak mp cap (site n) (fun x=>|mass x/c-1|≤μ ∧ |edge x d/c-1|≤μ+8000*d^2) (hyp n)
    have b := interval_trace τ cyc one s d θ c μ (μ+8000*d^2) cp mz (by positivity) (fun n=>A.actual_bit i₀ j₀ F E ak mp cap (site n)) (fun i j=>(v i j).1) (fun i j=>(v i j).2)
    exact b.trans_eq (by ring)
  dsimp only; have first := get (401*u) (by positivity) (fun n i j=>(ab n i j).1)
  refine ⟨first.trans_eq (by dsimp only [u]; ring),?_⟩; intro δ dist
  have sec := get (802*δ*(W.α-1)) (by positivity [sub_nonneg.mpr W.gt_one.le]) (fun n i j=>(ab n i j).2 δ (dist n).1 (dist n).2)
  exact sec.trans_eq (by ring)

end SynchronousBinary.Six.Word.Atlas
