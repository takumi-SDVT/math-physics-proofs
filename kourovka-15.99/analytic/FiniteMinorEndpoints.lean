import G31.Spec

namespace G31

theorem endpoints_cover {k : ℕ} (hlo : 2*10^24≤k) (hhi : k≤3*10^35) :
    ∃ idx : Fin 18,
      kEndpoints ⟨idx.val,by omega⟩ ≤ k ∧ k ≤ kEndpoints ⟨idx.val+1,by omega⟩ := by
  have h0 : kEndpoints 0 ≤ k := by simpa [kEndpoints] using hlo
  by_cases h1 : k≤kEndpoints 1
  · exact ⟨0, h0,h1⟩
  have h1 : kEndpoints 1<k := lt_of_not_ge h1
  by_cases h2 : k≤kEndpoints 2
  · exact ⟨1, h1.le,h2⟩
  have h2 : kEndpoints 2<k := lt_of_not_ge h2
  by_cases h3 : k≤kEndpoints 3
  · exact ⟨2, h2.le,h3⟩
  have h3 : kEndpoints 3<k := lt_of_not_ge h3
  by_cases h4 : k≤kEndpoints 4
  · exact ⟨3, h3.le,h4⟩
  have h4 : kEndpoints 4<k := lt_of_not_ge h4
  by_cases h5 : k≤kEndpoints 5
  · exact ⟨4, h4.le,h5⟩
  have h5 : kEndpoints 5<k := lt_of_not_ge h5
  by_cases h6 : k≤kEndpoints 6
  · exact ⟨5, h5.le,h6⟩
  have h6 : kEndpoints 6<k := lt_of_not_ge h6
  by_cases h7 : k≤kEndpoints 7
  · exact ⟨6, h6.le,h7⟩
  have h7 : kEndpoints 7<k := lt_of_not_ge h7
  by_cases h8 : k≤kEndpoints 8
  · exact ⟨7, h7.le,h8⟩
  have h8 : kEndpoints 8<k := lt_of_not_ge h8
  by_cases h9 : k≤kEndpoints 9
  · exact ⟨8, h8.le,h9⟩
  have h9 : kEndpoints 9<k := lt_of_not_ge h9
  by_cases h10 : k≤kEndpoints 10
  · exact ⟨9, h9.le,h10⟩
  have h10 : kEndpoints 10<k := lt_of_not_ge h10
  by_cases h11 : k≤kEndpoints 11
  · exact ⟨10, h10.le,h11⟩
  have h11 : kEndpoints 11<k := lt_of_not_ge h11
  by_cases h12 : k≤kEndpoints 12
  · exact ⟨11, h11.le,h12⟩
  have h12 : kEndpoints 12<k := lt_of_not_ge h12
  by_cases h13 : k≤kEndpoints 13
  · exact ⟨12, h12.le,h13⟩
  have h13 : kEndpoints 13<k := lt_of_not_ge h13
  by_cases h14 : k≤kEndpoints 14
  · exact ⟨13, h13.le,h14⟩
  have h14 : kEndpoints 14<k := lt_of_not_ge h14
  by_cases h15 : k≤kEndpoints 15
  · exact ⟨14, h14.le,h15⟩
  have h15 : kEndpoints 15<k := lt_of_not_ge h15
  by_cases h16 : k≤kEndpoints 16
  · exact ⟨15, h15.le,h16⟩
  have h16 : kEndpoints 16<k := lt_of_not_ge h16
  by_cases h17 : k≤kEndpoints 17
  · exact ⟨16, h16.le,h17⟩
  have h17 : kEndpoints 17<k := lt_of_not_ge h17
  exact ⟨17,h17.le,by simpa [kEndpoints] using hhi⟩

#print axioms endpoints_cover
end G31
