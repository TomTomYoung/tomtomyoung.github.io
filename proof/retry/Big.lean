import Evidence
namespace AutoSum
open Evidence
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
theorem bigCheck : ¬ Factors 705429635566498619547944801 := by
  apply sufficient 705429635566498619547944801 52027332288800 499221839553317349456785673 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  intro d t u hu dvd hprod per
  have h2 := avoid 499221839553317349456785673 705429635566498619547944801 52027332288800 d t u 2 (by decide) hu dvd hprod per (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  have h5 := avoid 499221839553317349456785673 705429635566498619547944801 52027332288800 d t u 5 (by decide) hu dvd hprod per (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  have h11 := avoid 499221839553317349456785673 705429635566498619547944801 52027332288800 d t u 11 (by decide) hu dvd hprod per (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  have h23 := avoid 499221839553317349456785673 705429635566498619547944801 52027332288800 d t u 23 (by decide) hu dvd hprod per (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  have h97 := avoid 499221839553317349456785673 705429635566498619547944801 52027332288800 d t u 97 (by decide) hu dvd hprod per (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  have h181 := avoid 499221839553317349456785673 705429635566498619547944801 52027332288800 d t u 181 (by decide) hu dvd hprod per (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  change t.Coprime (2^5 * 5^2 * 11^5 * 23^1 * 97^1 * 181^1)
  exact (((((h2.pow_right 5).mul_right (h5.pow_right 2)).mul_right (h11.pow_right 5)).mul_right (h23.pow_right 1)).mul_right (h97.pow_right 1)).mul_right (h181.pow_right 1)
#print axioms bigCheck
end AutoSum
