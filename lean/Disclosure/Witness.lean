import Disclosure.Sharpness

/-!
Concrete, unbounded market sizes without a real-power limit:
start with r, take repeated square roots and double the exponent.
The final result is an unconditional *scalar* witness, not a Lean
construction of the underlying probability spaces or a Nash equilibrium.
-/
noncomputable section
namespace Disclosure

theorem interior_optimum :
    0 < Real.sqrt 2-1 ∧ Real.sqrt 2-1 < 1 := by
  have h0 := Real.sqrt_nonneg 2
  have h2 : Real.sqrt 2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  constructor
  · by_contra hn
    have h : Real.sqrt 2 ≤ 1 := by linarith
    linarith only [h2,mul_self_le_mul_self h0 h]
  · by_contra hn
    have h : 2 ≤ Real.sqrt 2 := by linarith
    linarith only [h2,mul_self_le_mul_self (show (0:ℝ) ≤ 2 by norm_num) h]

theorem large_root {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    ∃ j : ℕ, m ≤ j ∧ 1 ≤ j ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ r = t^j := by
  induction m with
  | zero => exact ⟨1,Nat.zero_le _,le_rfl,r,hr0,hr1,(pow_one _).symm⟩
  | succ m ih =>
    obtain ⟨j,hm,hj,t,ht0,ht1,he⟩ := ih
    refine ⟨j+j,Nat.add_le_add hm hj,hj.trans (Nat.le_add_right _ _),
      Real.sqrt t,Real.sqrt_pos.mpr ht0,?_,?_⟩
    · by_contra hn
      have h : 1 ≤ Real.sqrt t := le_of_not_gt hn
      linarith only [mul_self_le_mul_self zero_le_one h,Real.mul_self_sqrt ht0.le,ht1]
    · rw [pow_add,← mul_pow,Real.mul_self_sqrt ht0.le]
      exact he

/-- Explicitly construct the scalar record; its equations are mutually
consistent for every prescribed root and every positive exponent. -/
theorem build_family {j : ℕ} {t r : ℝ} (hj : 1 ≤ j)
    (ht : 0 < t) (ht1 : t < 1) (hr0 : 0 < r) (hr1 : r < 1) (hr : r = t^j) :
    Nonempty (Family (j+1) r) := by
  let N := ((j+1:ℕ):ℝ)
  have hn : 1 < N := by
    have hj' : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
    dsimp [N]
    rw [Nat.cast_succ]
    linarith
  have hn0 := zero_lt_one.trans hn
  let A := t^(j+1)
  have ha0 : 0 ≤ A := pow_nonneg ht.le _
  have har : A ≤ r := by
    have he : A = r*t := by dsimp [A]; rw [pow_succ,hr]
    linarith only [he,mul_le_mul_of_nonneg_left ht1.le hr0.le]
  have ha1 := har.trans_lt hr1
  have haa := sub_pos.mpr ha1
  let L := 1/N
  have hl0 : 0 < L := div_pos zero_lt_one hn0
  have hl1 : L < 1 := (div_lt_iff₀ hn0).2 (by simpa using hn)
  have hunit : N*L = 1 := mul_div_cancel₀ _ hn0.ne'
  let e := L*(r-A)/(1-A)
  have he0 : 0 ≤ e := div_nonneg (mul_nonneg hl0.le (sub_nonneg.mpr har)) haa.le
  have heq : (1-A)*e = L*(r-A) := mul_div_cancel₀ _ haa.ne'
  have hec : e ≤ L*r := by
    apply (div_le_iff₀ haa).2
    linarith only [mul_nonneg (mul_nonneg hl0.le ha0) (sub_nonneg.mpr hr1.le)]
  have hc : L*r < 1 := by
    linarith only [mul_le_mul_of_nonneg_left hr1.le hl0.le,hl1]
  have he1 := sub_pos.mpr (hec.trans_lt hc)
  let b := (L*r-e)/(1-e)
  have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr hec) he1.le
  have hb1 : b ≤ 1 := (div_le_iff₀ he1).2 (by linarith only [hc])
  have hbe : b*(1-e) = L*r-e := div_mul_cancel₀ _ he1.ne'
  let p := L*(1-A)/N
  have hp0 : 0 ≤ p := div_nonneg (mul_nonneg hl0.le haa.le) hn0.le
  have hp1 : p ≤ 1 := by
    apply (div_le_iff₀ hn0).2
    linarith only [mul_nonneg hl0.le ha0,hl1,hn]
  have hpe : N*p = L*(1-A) := mul_div_cancel₀ _ hn0.ne'
  let f := L*r-L*(L*r-e)/2
  have hf0 : 0 ≤ f := by
    dsimp [f]
    linarith only [mul_le_mul_of_nonneg_right hl1.le (sub_nonneg.mpr hec),hec,he0]
  have hf1 : f ≤ 1 := by
    dsimp [f]
    linarith only [hc,mul_nonneg hl0.le (sub_nonneg.mpr hec)]
  have hd : 0 < 2*N-1 := by linarith
  let W := L*(N+(N-1)*r*A)/(2*N-1)
  have hw : (2*N-1)*W = L*(N+(N-1)*r*A) := mul_div_cancel₀ _ hd.ne'
  exact ⟨{ t := t, A := A, L := L, ell := e, b := b, p := p, f := f, W := W,
           root := ⟨j,rfl,hr,rfl⟩, t0 := ht.le, t1 := ht1.le, A1 := ha1, L0 := hl0,
           unitL := hunit, ell0 := he0, shift := heq, b0 := hb0, b1 := hb1, base := hbe,
           p0 := hp0, p1 := hp1, regular := hpe, f0 := hf0, f1 := hf1,
           floorMean := (by dsimp [f]; ring), welfare := hw }⟩

/-- Every strictly smaller nonnegative factor fails on explicit scalar
market records with 1 < n and r = sqrt(2)-1. -/
theorem gap_witness {C : ℝ} (hC : 0 ≤ C) (hlt : C < 1+Real.sqrt 2) :
    ∃ n : ℕ, 1 < (n:ℝ) ∧
      ∃ X : Family n (Real.sqrt 2-1), C*X.W < X.best := by
  by_contra hn
  apply not_le_of_gt hlt
  apply necessary_sharp hC
  intro z
  obtain ⟨m,hm⟩ := exists_nat_gt z
  obtain ⟨j,hmj,hj,t,ht0,ht1,hr⟩ := large_root interior_optimum.1 interior_optimum.2 m
  obtain ⟨X⟩ := build_family hj ht0 ht1 interior_optimum.1 interior_optimum.2 hr
  have hmj' : (m:ℝ) ≤ (j:ℝ) := by exact_mod_cast hmj
  have hj' : (1:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  have h1 : 1 < ((j+1:ℕ):ℝ) := by rw [Nat.cast_succ]; linarith
  have h2 : z < ((j+1:ℕ):ℝ) := by rw [Nat.cast_succ]; linarith
  exact ⟨j+1,h1,h2,X,le_of_not_gt fun h => hn ⟨j+1,h1,X,h⟩⟩

end Disclosure
