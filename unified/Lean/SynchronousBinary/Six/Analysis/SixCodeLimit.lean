import SynchronousBinary.Six.Analysis.SixCofinalTesters

/-! Exact bookkeeping at a fixed distance scale. The subtraction is the
same for the original input model and for any finite competitor. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
noncomputable section
namespace SynchronousBinary.Six.Word.AuxLayout
open Real Finset Filter Front SynchronousBinary.Six.Path Path.BlockTrace Path.Sectors Path.Dispersion ClockIntegral Walls
open scoped Real Topology CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical
variable {I J : Type} [Fintype I] [Fintype J] {l : I→ℕ} {r : J→ℕ}

def lp (U : AuxLayout l r) (i : I) := (-(l i:ℤ)-(U.left i).left).toNat
def lq (U : AuxLayout l r) (i : I) := ((U.left i).right+(l i:ℤ)).toNat
def rp (U : AuxLayout l r) (j : J) := ((r j:ℤ)-(U.right j).left).toNat
def rq (U : AuxLayout l r) (j : J) := ((U.right j).right-(r j:ℤ)).toNat

def boundary (θ : ℝ) (p q : ℕ) := wall p θ+wall q θ
def excess (θ : ℝ) (p q : ℕ) := wall (p+q) θ-wall p θ-wall q θ-(1-cos θ)
def constant (U : AuxLayout l r) (θ : ℝ) := (∑ i,boundary θ (U.lp i) (U.lq i)) + ∑ j,boundary θ (U.rp j) (U.rq j)
def linear (U : AuxLayout l r) (θ : ℝ) (P : PathLaw I J) :=
  (∑ i,excess θ (U.lp i) (U.lq i)*(P.state (P.F.proj i)).re) + ∑ j,excess θ (U.rp j) (U.rq j)*(P.state (P.E.proj j)).re
def discrete (U : AuxLayout l r) (θ : ℝ) (P : PathLaw I J) := interaction θ l r (kernelTest P.test)/π+U.linear θ P

lemma sum_aux {I : Type} [Fintype I] (θ : ℝ) (p q : I→ℕ) (v : I→ℝ) (one : ∑ i,v i=1) :
    (∑ i,Realized.auxValue θ (p i) (q i) (v i))=(∑ i,boundary θ (p i) (q i))+(∑ i,excess θ (p i) (q i)*v i)+(1-cos θ) := by
  have id (i) : Realized.auxValue θ (p i) (q i) (v i)=boundary θ (p i) (q i)+excess θ (p i) (q i)*v i+(1-cos θ)*v i := by dsimp [Realized.auxValue,boundary,excess]; ring
  simp only [id,sum_add_distrib,←mul_sum,one,mul_one]

variable [Nonempty I] [Nonempty J] {C : Codes l r} {U : AuxLayout l r} {i₀ : C.S} {j₀ : C.T} {B : FiniteModel} {F : Resolution C.S (Coeff B)} {E : Resolution C.T (Coeff B)}
namespace Frame
variable (f : Frame C U i₀ j₀ B F E)
def massUnit := Coefficient.mass (f.A.Y i₀ j₀ i₀ j₀ (8*f.A.c)/f.R.M)
def base (θ : ℝ) := wall (f.len+1) θ+U.constant θ
def eps := (16*f.m:ℕ)*(3208*(20*f.m:ℕ)*(f.W.α-1)+16000*f.R.d^2)+Realized.auxSites U*(1604*Atlas.levelError f.m (2*f.m) f.W.α+16000*f.R.d^2)

variable (P : PathLaw C.S C.T)
def law : PathLaw I J := { P with F:=P.F.relabel C.left,E:=P.E.relabel C.right }
def raw (θ : ℝ) := arrayScore (realPartTrace P.state.toLinearMap) (weighted (f.A.actualSite i₀ j₀ P.F P.E f.R.ak f.R.mp f.R.bounds) f.R.d θ)
def middleScore (θ : ℝ) := f.R.constScore P.F P.E (realPartTrace P.state.toLinearMap) θ f.R.middle

lemma per_model {θ : ℝ} (h0 : 0<θ) (hπ : θ<π/8) (small : Atlas.levelError f.m (2*f.m) f.W.α≤1/2) :
    |(f.raw P θ/f.massUnit-f.base θ-U.discrete θ (law (C:=C) P))-
      (f.middleScore P θ-wall (f.len+1) θ-interaction θ l r (kernelTest (law (C:=C) P).test)/π+2*(1-cos θ))|≤f.eps := by
  let τ := realPartTrace P.state.toLinearMap; let v := f.R.constScore P.F P.E τ θ
  have e := f.R.whole_replacement P.F P.E f.fit f.bands f.cut small P.state P.normalized P.cyclic h0.le hπ.le
  change |f.raw P θ/f.massUnit-∑ w,v w|≤f.eps at e
  have left (i) : v (f.R.left i)=Realized.auxValue θ (U.lp i) (U.lq i) (P.state ((law (C:=C) P).F.proj i)).re := f.R.left_score P.F P.E f.fit f.bands f.axis f.cut P.state P.normalized θ i
  have right (j) : v (f.R.right j)=Realized.auxValue θ (U.rp j) (U.rq j) (P.state ((law (C:=C) P).E.proj j)).re := f.R.right_score P.F P.E f.fit f.bands f.axis f.cut P.state P.normalized θ j
  have mass {K : Type} [Fintype K] (G : Resolution K P.A) : ∑ i,(P.state (G.proj i)).re=1 := by rw [←Complex.re_sum,←map_sum,G.total,P.normalized,Complex.one_re]
  rw [f.R.sum_windows f.fit] at e; simp only [left,right] at e
  rw [sum_aux _ _ _ _ (mass (law (C:=C) P).F),sum_aux _ _ _ _ (mass (law (C:=C) P).E)] at e
  apply le_of_eq_of_le _ e; congr 1; dsimp only [base,discrete,linear,constant,middleScore]; change _=f.raw P θ/f.massUnit-(f.middleScore P θ+_+_); dsimp only [middleScore,law]; ring

omit [Nonempty I] [Nonempty J] in
lemma positive_mass (small : Atlas.levelError f.m (2*f.m) f.W.α≤1/2) : 0<f.massUnit := by
  have seam := f.A.seam_near f.bands
  obtain ⟨x,y,_,_,_⟩ := f.A.levels_in_bands i₀ j₀ f.bands f.R.ak (f.R.root i₀ j₀) f.R.bounds f.R.scale small (i:=i₀) (j:=j₀) seam.1 seam.2
  exact zero_lt_one.trans_le (Coefficient.mass_range x y).1

variable (seq : ℕ→Frame C U i₀ j₀ B F E) (top : Tendsto (fun n=>(seq n).m) atTop atTop)
include top
omit [Nonempty I] [Nonempty J] in
lemma eventually_small : ∀ᶠ n in atTop,Atlas.levelError (seq n).m (2*(seq n).m) (seq n).W.α≤1/2 := by
  have r := chart_rates (fun n=>(seq n).W) (fun n=>(seq n).A.hm) top (fun n=>(seq n).R.d) (fun n=>(seq n).R.d0.le) (fun n=>(seq n).R.small)
  exact (r.1.eventually_lt_const (by norm_num : (0:ℝ)<1/2)).mono (fun _ h=>h.le)

/-- First limit, allowing new matrix dimensions and both PVMs to change
at every period, while keeping the subtracted scalar fixed across models. -/
theorem code_limit (P : ℕ→PathLaw C.S C.T) (lp : ∀ i,0<l i) (rp : ∀ j,0<r j) {θ : ℝ} (h0 : 0<θ) (hπ : θ<π/8) :
    Tendsto (fun n=>(seq n).raw (P n) θ/(seq n).massUnit-(seq n).base θ-U.discrete θ (law (C:=C) (P n))) atTop (𝓝 0) := by
  let Q := fun n=>law (C:=C) (P n); let W := expanding seq top
  have mid := central_score W lp rp h0 (show θ<π/2 by linarith only [hπ,Real.pi_pos]) Q
  have same (n) : (seq n).middleScore (P n) θ =
      arrayScore (realPartTrace (Q n).state.toLinearMap) (entries (LogTrace.remove (block (delProj (twins (Q n).F (Q n).E) (locations (W.site n false) (W.site n true)))) (free (Q n).A (W.m n) θ))) := by
    have id := (seq n).R.central_matrix (P n).F (P n).E (seq n).fit (seq n).bands (seq n).axis (seq n).cut θ
    exact congrArg (fun z=>arrayScore (realPartTrace (P n).state.toLinearMap) (entries z)) id
  have center := mid.add_const (2*(1-cos θ)); rw [show -2*(1-cos θ)+2*(1-cos θ)=0 by ring] at center
  let v := fun n=>(seq n).middleScore (P n) θ-wall ((seq n).len+1) θ-interaction θ l r (kernelTest (Q n).test)/π+2*(1-cos θ)
  have cv : Tendsto v atTop (𝓝 0) := center.congr (fun n=>by change (_-_-_+_)=_; dsimp only [v]; rw [same n]; rfl)
  have er := Realized.whole_error_zero (fun n=>(seq n).W) (fun n=>(seq n).A.hm) top (fun n=>(seq n).R.d) (fun n=>(seq n).R.d0.le) (fun n=>(seq n).R.small) (Realized.auxSites U)
  let u := fun n=>(seq n).raw (P n) θ/(seq n).massUnit-(seq n).base θ-U.discrete θ (Q n)
  have diff : Tendsto (fun n=>u n-v n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr; apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) _ er
    filter_upwards [eventually_small seq top] with n hn; exact (seq n).per_model (P n) h0 hπ hn
  simpa only [sub_add_cancel,zero_add] using diff.add cv
end Frame
end SynchronousBinary.Six.Word.AuxLayout
