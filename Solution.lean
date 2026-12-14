module

public import Defs
public import CubicMain
public import HighDegreeHeight

@[expose] public section

namespace Faye261207466

def answer : Bool := true

theorem main_target :
    if answer then ThueHundredPercentConjecture else ¬ ThueHundredPercentConjecture := by
  dsimp only [answer, ThueHundredPercentConjecture]
  simp only [↓reduceIte]
  intro K _ _ ι hK n hn h hh
  by_cases h3 : n = 3
  · subst h3
    exact thue_conj_degree_three hK ι hh
  · exact thue_conj_degree_ge_four hK ι (by omega) hh

end Faye261207466
