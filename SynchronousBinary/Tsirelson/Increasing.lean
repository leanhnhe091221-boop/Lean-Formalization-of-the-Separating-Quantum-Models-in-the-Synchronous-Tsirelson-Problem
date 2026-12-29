import SynchronousBinary.Tsirelson.Definitions
import SynchronousBinary.Approximation

/-! Restriction and repetition of questions for Theorem 1.1.
The quantum closure here consists of limits of unrestricted tensor tables.
Question repetition is continuous on the entire space of such tables. -/

noncomputable section
namespace SynchronousBinary.Tsirelson
open QuantumCorrelations
variable {k n : ℕ}

private theorem retraction (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ (f : Fin n → Fin k) (g : Fin k → Fin n), ∀ i, f (g i) = i := by
  refine ⟨fun j => if hj : j.val < k then ⟨j.val,hj⟩ else ⟨0,hk⟩,
    Fin.castLE hkn,?_⟩
  intro i
  simp [i.isLt]

private def relabelNormal {m : Moments (Fin k)} (r : NormalTracialRealization m)
    (f : Fin n → Fin k) : NormalTracialRealization (fun i j => m (f i) (f j)) where
  Hilbert := r.Hilbert
  algebra := r.algebra
  trace := r.trace
  normalized := r.normalized
  cyclic := r.cyclic
  faithful := r.faithful
  normal := r.normal
  finite := r.finite
  projections := r.projections ∘ f
  isProjection := fun i => r.isProjection (f i)
  moments := fun i j => r.moments (f i) (f j)

theorem D_reindex {m : Moments (Fin k)} (h : m ∈ D k) (f : Fin n → Fin k) :
    (fun i j => m (f i) (f j)) ∈ D n := by
  obtain ⟨r⟩ := h
  exact ⟨relabelNormal r f⟩

theorem Dfin_reindex {m : Moments (Fin k)} (h : m ∈ Dfin k) (f : Fin n → Fin k) :
    (fun i j => m (f i) (f j)) ∈ Dfin n := by
  obtain ⟨r,hr⟩ := h
  exact ⟨relabelNormal r f,hr⟩

theorem E_down (hk : 1 ≤ k) (hkn : k ≤ n) (h : E n) : E k := by
  obtain ⟨f,g,hfg⟩ := retraction hk hkn
  intro m hm
  exact (matrixApproximable_retract m f g hfg).mp (h _ (D_reindex hm f))

theorem exact_down (hk : 1 ≤ k) (hkn : k ≤ n) (h : Exact n) : Exact k := by
  obtain ⟨f,g,hfg⟩ := retraction hk hkn
  intro m hm
  simpa only [hfg] using Dfin_reindex (h (D_reindex hm f)) g

private theorem tensor_reindex {p : Table (Fin k)} (hp : FiniteTensorRealizable p)
    (f : Fin n → Fin k) : FiniteTensorRealizable (fun i j => p (f i) (f j)) := by
  obtain ⟨d,e,hd,he,A,B,ψ,hA,hB,hψ,rfl⟩ := hp
  exact ⟨d,e,hd,he,A ∘ f,B ∘ f,ψ,fun i => hA (f i),fun i => hB (f i),hψ,rfl⟩

theorem Cq_reindex {p : Table (Fin k)} (h : p ∈ Cq k) (f : Fin n → Fin k) :
    (fun i j => p (f i) (f j)) ∈ Cq n :=
  ⟨tensor_reindex h.1 f, fun i => h.2 (f i)⟩

theorem Cqa_reindex {p : Table (Fin k)} (h : p ∈ Cqa k) (f : Fin n → Fin k) :
    (fun i j => p (f i) (f j)) ∈ Cqa n := by
  refine ⟨?_, fun i => h.2 (f i)⟩
  let F (q : Table (Fin k)) : Table (Fin n) := fun i j => q (f i) (f j)
  have hf : Continuous F := by unfold F; fun_prop
  have ht : Set.MapsTo F {q | FiniteTensorRealizable q} {q | FiniteTensorRealizable q} :=
    fun _ hq => tensor_reindex hq f
  exact ht.closure hf h.1

theorem nonclosure_up (hk : 1 ≤ k) (hkn : k ≤ n) (h : Cq k ⊂ Cqa k) :
    Cq n ⊂ Cqa n := by
  obtain ⟨f,g,hfg⟩ := retraction hk hkn
  refine ⟨fun _ hp => ⟨subset_closure hp.1,hp.2⟩, fun h' => h.2 ?_⟩
  intro p hp
  simpa only [hfg] using Cq_reindex (h' (Cqa_reindex hp f)) g

end SynchronousBinary.Tsirelson
