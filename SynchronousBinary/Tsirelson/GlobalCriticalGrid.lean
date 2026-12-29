import SynchronousBinary.Tsirelson.GlobalCriticalBranch
import SynchronousBinary.Tsirelson.CornerPhaseData
import SynchronousBinary.Tsirelson.ResponsePhaseMoving

/-! §12.2. Application to the curved coefficients in (11.7).
The diagonal is invisible on the symmetry slice. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower

open Response Response.Phys Filter Topology Threshold
open scoped Matrix.Norms.Frobenius
variable {n : ℕ} {L : Fin 4 → V (2*n+1) → Mat n} {β : ℝ}

def dropDiag (C : Band.Edges) : Band.Edges :=
  fun i j => if i = j then 0 else C i j

lemma dropDiag_symm {C : Band.Edges} (hc : ∀ i j, C i j = C j i) (i j : Fin 4) :
    dropDiag C i j = dropDiag C j i := by
  simp only [dropDiag,eq_comm (a:=j) (b:=i),hc j i]

lemma dropDiag_bound {C : Band.Edges} {ε : ℝ} (he : 0 ≤ ε) (h : ∀ i j, |C i j| ≤ ε)
    (i j : Fin 4) : |dropDiag C i j| ≤ ε := by
  simp only [dropDiag]
  split
  · simpa using he
  · exact h i j

lemma dropDiag_score {d : ℕ} (L : Fin 4 → V d → Band.Mat d) (C : Band.Edges) :
    score (dropDiag C) L = score C L := by
  funext x
  simp (config := {decide := true}) [score,Band.symScore,dropDiag]

lemma dropDiag_equation {d : ℕ} (L : Fin 4 → V d → Band.Mat d) (C : Band.Edges)
    (κ μ z β : ℝ) (x : V d) :
    equation L z β ((dropDiag C,κ,μ),x) = equation L z β ((C,κ,μ),x) := by
  simp only [equation,dropDiag_score]

theorem controlled_grid (h : Section n L) (hb : β ∈ Set.Ioc 0 (1/32:ℝ)) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ᶠ z : Grid × V (2*n+1) in 𝓝 ((0,0,(1/2:ℝ)),0),
        ∀ (α : ℝ) (r : Fin 4 → ℝ) (e μ κ δ U : ℝ),
        phaseGrid α r e β μ κ δ = z.1 → μ ∈ Set.Icc 0 1 →
        |κ*δ*(curve U μ β 0 - 1/2)| ≤ ε → equation L (2+2/size n) β z = 0 →
        let D := curvedData (2+2/size n) α r e κ β U μ δ
        let R := projection L z.2
        Stable n D R c ∧ Controlled n D R (2*|κ|) := by
  obtain ⟨u,c,hu,hc,H⟩ := solved_stability h
  let ε := min u (1/7)
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε/2,c,by positivity,hc,?_⟩
  let z₀ : Grid × V (2*n+1) := ((0,0,1/2),0)
  have hC : ∀ᶠ z in 𝓝 z₀, ∀ i j, |z.1.1 i j| ≤ ε := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h' : Continuous (fun z : Grid × V (2*n+1) => |z.1.1 i j|) := by fun_prop
    exact (h'.continuousAt.eventually (gt_mem_nhds (by simpa [z₀] using hε))).mono
      fun _ ht => le_of_lt ht
  have hk : ∀ᶠ z in 𝓝 z₀, 6*|z.1.2.1| ≤ ε/2 := by
    have h' : Continuous (fun z : Grid × V (2*n+1) => 6*|z.1.2.1|) := by fun_prop
    exact (h'.continuousAt.eventually (gt_mem_nhds (by simpa [z₀] using half_pos hε))).mono
      fun _ ht => le_of_lt ht
  have ht : Tendsto Prod.snd (𝓝 z₀) (𝓝 0) := continuous_snd.tendsto _
  filter_upwards [hC,hk,ht.eventually H,ht.eventually (uniform_control h)] with z hC' hk' hs hc'
  rintro α r e μ κ δ U hp hm ha he
  have he' : equation L (2+2/size n) β (z.1,z.2) = 0 := he
  rw [←hp] at hC' hk' he'
  let C := (phaseGrid α r e β μ κ δ).1
  let a := κ*δ*(curve U μ β 0 - 1/2)
  have h1 : 6*|κ| + |a| ≤ ε := by
    change 6*|κ| ≤ ε/2 at hk'
    unfold a
    linarith
  have h2 : equation L (2+2/size n) β ((dropDiag C,κ,μ),z.2) = 0 := by
    rw [dropDiag_equation]
    exact he'
  have h3 := dropDiag_symm (phaseGrid_symm α r e β μ κ δ)
  have h4 := dropDiag_bound hε.le hC'
  exact ⟨hs 0 (dropDiag C) κ μ β a h3 (fun i j => (h4 i j).trans (min_le_left _ _))
      (fun _ => by simpa using hu.le) hm hb (h1.trans (min_le_left _ _)) h2,
    hc' 0 (dropDiag C) κ μ β a h3 (fun i j => (h4 i j).trans (min_le_right _ _))
      (fun _ => by norm_num) hm hb (h1.trans (min_le_right _ _)) h2⟩

lemma grid_linear_bound {κ μ δ U : ℝ}
    (hm : μ ∈ Set.Icc (0:ℝ) 1) (hb : β ∈ Set.Ioc 0 (1/32:ℝ))
    (hk : 0 < κ) (hk' : κ ≤ 1) (hd : 0 < δ) (hd' : δ ≤ κ^2)
    (hz : 2+2/size n = κ*U + 1/2) :
    |κ*δ*(curve U μ β 0 - 1/2)| ≤ 21*κ := by
  have h0 : 0 ≤ κ*U := by
    have h := div_pos (by norm_num : (0:ℝ) < 2) (size_pos n)
    linarith
  have h4 : κ*U ≤ 4 := by linarith [(anchor_interval n).2]
  have hs : κ^2 ≤ 1 := by nlinarith
  have hx : κ*(κ*U) ≤ 4 :=
    (mul_le_of_le_one_left h0 hk').trans h4
  have hy : (κ*U)^2 ≤ 16 := by nlinarith
  have hey : β*(κ*U)^2 ≤ 16 :=
    (mul_le_of_le_one_left (sq_nonneg _) (by linarith [hb.2])).trans hy
  have he : |κ^2 * (curve U μ β 0 - 1/2)| ≤ 21 := by
    rw [show κ^2 * (curve U μ β 0 - 1/2) =
      κ^2*(μ-1/2) - κ*(κ*U) - β*(κ*U)^2 by unfold curve; ring]
    have ht : |κ^2 * (μ - 1/2)| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_right (sq_nonneg _) (abs_le.mpr
        ⟨by linarith [hm.1],by linarith [hm.2]⟩)).trans hs
    have hv := abs_le.mp ht
    apply abs_le.mpr
    constructor
    · linarith [hv.1]
    · linarith [hv.2,mul_nonneg hk.le h0,mul_nonneg hb.1.le (sq_nonneg (κ*U))]
  rw [abs_mul,abs_mul,abs_of_pos hk,abs_of_pos hd,mul_assoc,mul_comm 21]
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at he
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hd' (abs_nonneg _)).trans he) hk.le

theorem controlled_phase (h : Section n L) (hb : β ∈ Set.Ioc 0 (1/32:ℝ)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ z : Grid × V (2*n+1) in 𝓝 ((0,0,(1/2:ℝ)),0),
        ∀ (α : ℝ) (r : Fin 4 → ℝ) (e μ κ δ U : ℝ),
        phaseGrid α r e β μ κ δ = z.1 → μ ∈ Set.Icc 0 1 →
        0 < κ → 0 < δ → δ < κ^2 → 2+2/size n = κ*U + 1/2 →
        equation L (2+2/size n) β z = 0 →
        let D := curvedData (2+2/size n) α r e κ β U μ δ
        let R := projection L z.2
        Stable n D R c ∧ Controlled n D R (2*|κ|) := by
  obtain ⟨ε,c,hε,hc,H⟩ := controlled_grid h hb
  refine ⟨c,hc,?_⟩
  have ht : ∀ᶠ z : Grid × V (2*n+1) in 𝓝 ((0,0,(1/2:ℝ)),0), z.1.2.1 < min 1 (ε/21) := by
    have h' : Continuous (fun z : Grid × V (2*n+1) => z.1.2.1) := by fun_prop
    exact h'.continuousAt.eventually (gt_mem_nhds (by dsimp; positivity))
  filter_upwards [H,ht] with z h' hκ
  intro α r e μ κ δ U hp hm hk hd hd' hz
  rw [←hp] at hκ
  change κ < min 1 (ε/21) at hκ
  obtain ⟨hκ₁,hκ₂⟩ := lt_min_iff.mp hκ
  exact h' α r e μ κ δ U hp hm
    ((grid_linear_bound hm hb hk hκ₁.le hd hd'.le hz).trans (by linarith))

end SynchronousBinary.Tsirelson.GlobalCritical
