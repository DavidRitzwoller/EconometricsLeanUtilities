import ELU.Asymptotics.Rates.LogarithmicOrder

open ELU Real Filter Topology

-- The same integer order suffices for fourth-order exceptional events
-- and for summing geometric tails over s independent replacements.
example : Tendsto (fun s : ℕ ↦
    16 * (logOrder (4 / log 2) s : ℝ) ^ 4 / s +
      s * (1 / 2 : ℝ) ^ logOrder (4 / log 2) s) atTop (𝓝 0) := by
  have h : 0 < log 2 := log_pos (by norm_num)
  have hC : 2 / log 2 < 4 / log 2 := by gcongr; norm_num
  simpa only [← mul_div_assoc, mul_zero, add_zero] using
    ((tendsto_logOrder_pow_div (by positivity : 0 < 4 / log 2) 4).const_mul 16).add
      (tendsto_logOrder_tail hC)
