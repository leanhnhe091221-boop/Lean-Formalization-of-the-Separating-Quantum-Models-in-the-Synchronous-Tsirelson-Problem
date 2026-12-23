import SynchronousBinary.Six.Analysis.SixDistanceSelection
import SynchronousBinary.Six.Analysis.SixEndpointPackets
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Simultaneous realization of the auxiliary marginal terms and the physical
central phases. Positive lengths and all residues are chosen before the PVMs.
The auxiliary width can be required to lie below *any* positive clearance. -/
noncomputable section
namespace SynchronousBinary.Six.Walls
open Real Filter ClockIntegral
open scoped Real Topology

private lemma phase_cis {ι : Type*} {l : Filter ι} {p : ι→ℕ} {θ α : ℝ}
    (h : Tendsto (fun k=>phase (p k) θ) l (𝓝 ((-(α/(2*π)):ℝ):Phase))) :
    Tendsto (fun k=>cis (-2*θ*p k)) l (𝓝 (cis α)) := by
  let f : Phase→ℂ := fun x=>(AddCircle.toCircle (-x):Circle)
  have c : Continuous f := by dsimp [f]; fun_prop
  have ev (u : ℝ) : f (u:Phase)=cis (-(2*π*u)) := by
    dsimp only [f]; rw [←AddCircle.coe_neg,AddCircle.toCircle_apply_mk,Circle.coe_exp]; simp [cis]
  have a : f ((-(α/(2*π)):ℝ):Phase)=cis α := by rw [ev]; congr 1; field_simp
  have e (n : ℕ) : f (phase n θ)=cis (-2*θ*n) := by rw [phase,ev]; congr 1; dsimp [cut]; field_simp
  simpa only [Function.comp_def,a,e] using c.continuousAt.tendsto.comp h

/-- A concrete scaling family. For residue `r`, `length` gives a central
site with the physical phase `exp(-2 i θ p)`. `marginals` gives one common
width for every label, and both distances of each auxiliary interval. -/
structure DistanceData (θ : ℝ) where
  scale : ℕ→ℝ
  positive : ∀ n,0<scale n
  diverges : Tendsto scale atTop atTop
  length : ∀ (a α : ℝ) (r : ℕ),0<a → r<8 →
    ∃ p : ℕ→ℕ,(∀ n,p n%8=r) ∧ Tendsto p atTop atTop ∧
      Tendsto (fun n=>(p n:ℝ)/scale n) atTop (𝓝 (a*sin θ)) ∧ Tendsto (fun n=>cis (-2*θ*p n)) atTop (𝓝 (cis α))
  marginals : ∀ (I : Type) [Fintype I] (coeff : I→ℝ) {room : ℝ},0<room →
    ∃ δ : ℝ,0<δ ∧ δ<room ∧ ∀ (i : I) (r s : ℕ),r<8 → s<8 → ∃ p q : ℕ→ℕ,
      (∀ n,p n%8=r ∧ q n%8=s) ∧ Tendsto (fun n=>(p n:ℝ)/scale n) atTop (𝓝 δ) ∧ Tendsto (fun n=>(q n:ℝ)/scale n) atTop (𝓝 δ) ∧
      Tendsto (fun n=>π*scale n*(wall (p n+q n) θ-wall (p n) θ-wall (q n) θ-(1-cos θ))) atTop (𝓝 (coeff i))

private lemma distance_top {T : ℕ→ℝ} (tp : ∀ n,0<T n) (ht : Tendsto T atTop atTop) {p : ℕ→ℕ} {δ : ℝ} (d0 : 0<δ)
    (h : Tendsto (fun n=>(p n:ℝ)/T n) atTop (𝓝 δ)) : Tendsto p atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  simpa only [div_mul_cancel₀ _ (tp _).ne'] using h.pos_mul_atTop d0 ht

theorem realize_distances {θ : ℝ} (t0 : 0<θ) (tπ : θ<π/8) (irr : Irrational (θ/π)) : Nonempty (DistanceData θ) := by
  obtain ⟨T,tp,ht,pick⟩ := position_scale irr
  have upper : θ<π := by linarith only [Real.pi_pos,tπ]
  have sp := Real.sin_pos_of_pos_of_lt_pi t0 upper
  refine ⟨⟨T,tp,ht,?_,?_⟩⟩
  · intro a α r a0 hr; obtain ⟨p,hp,len,ph⟩ := pick (a*sin θ) ((-(α/(2*π)):ℝ):Phase) r (mul_pos a0 sp).le hr
    exact ⟨p,hp,distance_top tp ht (mul_pos a0 sp) len,len,phase_cis ph⟩
  · intro I fi coeff room room0
    let C := π^2*sin θ; have c0 : 0<C := mul_pos (sq_pos_of_pos Real.pi_pos) sp
    let b := arrayBound coeff; have b0 : 0≤b := arrayBound_nonneg _
    let δ := min (room/2) (C/(4*(b+1))); have d0 : 0<δ := lt_min (by positivity) (by positivity)
    have small : δ*(4*(b+1))≤C := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    refine ⟨δ,d0,(min_le_left _ _).trans_lt (by linarith),?_⟩
    intro i r s hr hs; let t := 1/4-δ*coeff i/C
    have bound : |δ*coeff i/C|≤1/4 := by
      rw [abs_div,abs_mul,abs_of_pos d0,abs_of_pos c0,div_le_iff₀ c0]
      linarith only [small,mul_le_mul_of_nonneg_left (le_arrayBound coeff i) d0.le,d0]
    have tlo : 0≤t := by dsimp [t]; linarith only [(abs_le.mp bound).2]
    have thi : t≤1/2 := by dsimp [t]; linarith only [(abs_le.mp bound).1]
    obtain ⟨p,rp,ls,x⟩ := pick δ (t:Phase) r d0.le hr
    obtain ⟨q,rq,rs,y⟩ := pick δ (t:Phase) s d0.le hs
    have eq := marginal_limit t0.le upper T p q (distance_top tp ht d0 ls) (distance_top tp ht d0 rs) d0 ls rs x y
    rw [diagonal_bracket tlo thi] at eq; refine ⟨p,q,fun n=>⟨rp n,rq n⟩,ls,rs,?_⟩
    convert eq using 2; change coeff i=C/δ*(1/4-t); dsimp only [t]; field_simp; ring

end SynchronousBinary.Six.Walls
