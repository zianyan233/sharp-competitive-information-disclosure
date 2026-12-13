import Disclosure.Marking
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
Finite order-statistic implication, aggregation of individual certificates,
and the sharp upper inequality. The total mean operator need only be monotone:
on measurable functions valued in [0,1], ordinary expectation can, for
example, be extended monotonically by taking upper integrals after clipping.
-/
noncomputable section
namespace Disclosure

/-- A chosen member below y certifies fewer than k scores reaching y,
even after removing any (possibly different) strategic player. -/
theorem sure_event {ι : Type*} [DecidableEq ι] (scores : ι → ℝ)
    (agents chosen : Finset ι) (k : ℕ) (hk : chosen.card = k)
    (top : ∀ i ∈ chosen, ∀ j ∈ agents, j ∉ chosen → scores j ≤ scores i)
    {i : ι} (hi : i ∈ chosen) {y : ℝ} (hiy : scores i < y) (owner : ι) :
    ((agents.erase owner).filter (fun j => y ≤ scores j)).card < k := by
  rw [← hk]
  apply Finset.card_lt_card
  constructor
  · intro j hj
    obtain ⟨hj0,hj1⟩ := Finset.mem_filter.mp hj
    have hj2 := (Finset.mem_erase.mp hj0).2
    by_contra hnot
    exact (not_le_of_gt hiy) (hj1.trans (top i hi j hj2 hnot))
  · intro hsub
    exact (not_le_of_gt hiy) (Finset.mem_filter.mp (hsub hi)).2

/-- Lift the pathwise implication to strict and weak CDF comparisons.
P can be the outer probability of a joint realization of the scores,
lottery and uniform winner index. The sure-selection inequality must
use the correct (unconditional) law of the opponents for this owner. -/
theorem event_bridge {ι Ω : Type*} [DecidableEq ι] (K : Quantiles)
    (agents : Finset ι) (owner : ι) (k : ℕ) (scores : Ω → ι → ℝ)
    (chosen : Ω → Finset ι) (idx : Ω → ι)
    (picked : ∀ ω, idx ω ∈ chosen ω) (size : ∀ ω, (chosen ω).card = k)
    (top : ∀ ω, ∀ i ∈ chosen ω, ∀ j ∈ agents, j ∉ chosen ω → scores ω j ≤ scores ω i)
    (P : Set Ω → ℝ) (hP : Monotone P) (win : ℝ → ℝ)
    (left : ∀ z, 0 ≤ z → z ≤ 1 → K.left z = P {ω | scores ω (idx ω) < z})
    (cdf : ∀ t, 0 ≤ t → t ≤ 1 → K.H t = P {ω | scores ω (idx ω) ≤ t})
    (certain : ∀ z, 0 ≤ z → z ≤ 1 →
      P {ω | ((agents.erase owner).filter (fun j => z ≤ scores ω j)).card < k} ≤ win z) :
    (∀ z, 0 ≤ z → z ≤ 1 → K.left z ≤ win z) ∧
    (∀ t z, 0 ≤ t → t < z → z ≤ 1 → K.H t ≤ win z) := by
  have h : ∀ z, 0 ≤ z → z ≤ 1 → K.left z ≤ win z := by
    intro z hz hz1
    rw [left z hz hz1]
    apply le_trans _ (certain z hz hz1)
    apply hP
    intro ω hω
    exact sure_event (scores ω) agents (chosen ω) k (size ω) (top ω)
      (picked ω) (show scores ω (idx ω) < z from hω) owner
  refine ⟨h,?_⟩
  intro t z ht htz hz
  have hz0 := ht.trans htz.le
  apply le_trans _ (h z hz0 hz)
  rw [cdf t ht (htz.le.trans hz),left z hz0 hz]
  apply hP
  intro ω hω
  exact (show scores ω (idx ω) ≤ t from hω).trans_lt htz

theorem mean_mono_finite {Ω : Type*} (points : Finset Ω) (mass : Ω → ℝ)
    (hm : ∀ x ∈ points, 0 ≤ mass x) :
    Monotone (fun f : Ω → ℝ => ∑ x ∈ points, mass x * f x) := by
  intro f g h
  exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x) (hm x hx)

/-- The elementary top-k certificate, for any realized scores and selection. -/
theorem realized_excess {ι : Type*} (s t : Finset ι) (hs : t ⊆ s)
    (v : ι → ℝ) (a : ℝ) :
    ∑ i ∈ t, v i ≤ (t.card:ℝ)*a + ∑ i ∈ s, max (v i-a) 0 := by
  calc
    _ ≤ ∑ i ∈ t, (a+max (v i-a) 0) := by
      exact Finset.sum_le_sum fun i _ => by linarith only [le_max_left (v i-a) 0]
    _ = (t.card:ℝ)*a + ∑ i ∈ t, max (v i-a) 0 := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := add_le_add le_rfl
      (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => le_max_right _ _)

/-- Aggregate (8) over senders and use quantile geometry. The first-best
positive-part estimate, the random winner fee identity, and its score mean
are the three expectation-level input identities from the paper. -/
theorem sharp_upper {ι Ω : Type*} (K : Quantiles) (agents : Finset ι)
    (avg : ι → (Ω → ℝ) → ℝ) (havg : ∀ i ∈ agents, Monotone (avg i))
    (gain cost : ι → Ω → ℝ)
    (cells : ∀ i ∈ agents, ∀ ω, Charged K (gain i ω) (cost i ω))
    {F G : ℝ → ℝ} (hf : Area K.Q F) (hg : Area K.m G)
    {k B W : ℝ} (hk : 0 ≤ k)
    (best : B ≤ k*K.cut + ∑ i ∈ agents, avg i (gain i))
    (fees : (∑ i ∈ agents, avg i (cost i)) = k*(G 1-G 0))
    (winner : W = k*(F 1-F 0)) :
    B ≤ (1+Real.sqrt 2)*W := by
  have h : (∑ i ∈ agents, avg i (gain i)) ≤ ∑ i ∈ agents, avg i (cost i) := by
    apply Finset.sum_le_sum
    intro i hi
    apply havg i hi
    intro ω
    exact charged_le (cells i hi ω)
  rw [winner]
  linarith only [best,h,fees,mul_le_mul_of_nonneg_left (K.area_bound hf hg) hk]

theorem canonical_area (K : Quantiles) :
    K.cut + (prim K.m 1-prim K.m 0) ≤
      (1+Real.sqrt 2)*(prim K.Q 1-prim K.Q 0) :=
  K.area_bound (prim_area K.qInc) (prim_area K.shape.incM)

end Disclosure
