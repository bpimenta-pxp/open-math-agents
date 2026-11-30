import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

open Real MeasureTheory Set
namespace Mellin389
noncomputable def A := Real.sqrt 389 / (2 * Real.pi)
lemma scale : 2 ≤ A ∧ A ≤ 4 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 389)
  have hp := Real.pi_gt_three
  have hq := Real.pi_lt_four
  have hr := Real.sqrt_nonneg 389
  unfold A
  constructor
  · apply (le_div_iff₀ (by positivity)).2
    nlinarith
  · apply (div_le_iff₀ (by positivity)).2
    nlinarith

private lemma envelope (k : ℕ) :
    ((101+k : ℕ):ℝ)^2 * (5/6:ℝ)^(101+k) ≤
      (101^2*(5/6:ℝ)^101) * (6/7:ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at *
    have h : (101+(k:ℝ)+1)^2 * (5/6) ≤ (101+k)^2 * (6/7) := by
      nlinarith [sq_nonneg (k:ℝ), (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    rw [Nat.add_succ, pow_succ (5/6:ℝ) (101+k), pow_succ (6/7:ℝ)]
    calc
      _ = ((101+(k:ℝ)+1)^2 * (5/6)) * (5/6:ℝ)^(101+k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (5/6:ℝ)^(101+k))
      _ = ((101+(k:ℝ))^2 * (5/6:ℝ)^(101+k)) * (6/7) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = _ := mul_assoc ..


noncomputable def tail (a : ℕ → ℝ) (t : ℝ) :=
  ∑' k : ℕ, a (101+k) * exp (-((101+k:ℕ):ℝ)*t/A)

lemma tail_bound (a : ℕ → ℝ) (ha : ∀ n ≥ 101, |a n| ≤ (n:ℝ)^2)
    {t : ℝ} (ht : 1 ≤ t) : |tail a t| ≤ (1/1000:ℝ)*exp (-2*t) := by
  let B := (101^2*(5/6:ℝ)^101) * exp (-2*t)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 6/7)
    (by norm_num : (6/7:ℝ) < 1)).mul_left B
  have bound (k : ℕ) : ‖a (101+k) * exp (-((101+k:ℕ):ℝ)*t/A)‖ ≤ B * (6/7)^k := by
    let n := 101+k
    have hn : (101:ℝ) ≤ n := by exact_mod_cast (show 101 ≤ n by dsimp [n]; omega)
    have hA := scale
    have hex : -(n:ℝ)*t/A ≤ (n:ℝ)*(-1/5) + (-2*t) := by
      apply (div_le_iff₀ (by linarith : 0 < A)).2
      have hh : (n:ℝ)*(-1/5) + (-2*t) ≤ 0 := by linarith
      nlinarith [mul_le_mul_of_nonpos_left hA.2 hh,
        mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr ht)]
    have he : exp (-(1/5:ℝ)) ≤ 5/6 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (1/5:ℝ)]
    have he2 : exp (-1/5:ℝ) ≤ (5/6:ℝ) := by rwa [neg_div]
    have hx := Real.exp_le_exp.mpr hex
    rw [Real.exp_add, Real.exp_nat_mul] at hx
    have hsmall : exp (-((n:ℝ))*t/A) ≤ (5/6:ℝ)^n * exp (-2*t) :=
      hx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le he2 n) (Real.exp_pos _).le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    calc
      _ ≤ (n:ℝ)^2 * ((5/6:ℝ)^n * exp (-2*t)) :=
        mul_le_mul (ha n (by dsimp [n]; omega)) hsmall (exp_pos _).le (sq_nonneg _)
      _ ≤ _ := by
        dsimp [B,n]
        calc
          _ = (_ * _) * exp (-2*t) := (mul_assoc ..).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (envelope k) (exp_pos _).le
          _ = _ := by ring
  have H := tsum_of_norm_bounded hg bound
  change |∑' k : ℕ, _| ≤ _
  apply H.trans
  dsimp [B]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le

/-- Error contributed by all Fourier indices above 100, integrated over
the entire half-line. C is the constant from differentiating the gamma factor. -/
theorem omitted_integral (a : ℕ → ℝ) (ha : ∀ n ≥ 101, |a n| ≤ (n:ℝ)^2)
    (C : ℝ) (hC : |C| ≤ 4) :
    |(2/A) * ∫ t in Ioi (1:ℝ), tail a t * (log t ^ 2 + C)| ≤ 6/1000 := by
  have maj (t : ℝ) (ht : 1 < t) :
      ‖tail a t * (log t ^ 2 + C)‖ ≤ (6/1000:ℝ) * exp (-t) := by
    have ht0 : 0 ≤ t := by linarith
    have ht2 := Real.pow_div_factorial_le_exp t ht0 2
    norm_num at ht2
    have hlog := Real.log_nonneg ht.le
    have hlog' := Real.log_le_sub_one_of_pos (by linarith : 0 < t)
    have he1 : 1 ≤ exp t := by simpa using (Real.exp_le_exp.mpr ht0)
    have hweight : |log t ^ 2 + C| ≤ 6 * exp t := by
      apply (abs_add_le ..).trans
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_le_sq' (by linarith : -t ≤ log t) (by linarith : log t ≤ t)]
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ _ := mul_le_mul (tail_bound a ha ht.le) hweight (abs_nonneg _) (by positivity)
      _ = _ := by
        rw [mul_mul_mul_comm, ← Real.exp_add, show -2*t+t = -t by ring]
        ring
  have h := norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 1).const_mul (6/1000:ℝ))
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall maj))
  rw [integral_const_mul, integral_exp_neg_Ioi, Real.norm_eq_abs] at h
  have hs := scale
  rw [abs_mul, abs_of_nonneg (div_nonneg (by norm_num) (by linarith) : 0 ≤ 2/A)]
  calc
    _ ≤ 1 * ((6/1000:ℝ)* exp (-1)) := mul_le_mul ((div_le_one (by linarith)).2 hs.1) h (abs_nonneg _) (by norm_num)
    _ ≤ _ := by
      have : exp (-1) ≤ 1 := by simpa using (Real.exp_le_exp.mpr (by norm_num : (-1:ℝ) ≤ 0))
      linarith

#print axioms omitted_integral
end Mellin389
